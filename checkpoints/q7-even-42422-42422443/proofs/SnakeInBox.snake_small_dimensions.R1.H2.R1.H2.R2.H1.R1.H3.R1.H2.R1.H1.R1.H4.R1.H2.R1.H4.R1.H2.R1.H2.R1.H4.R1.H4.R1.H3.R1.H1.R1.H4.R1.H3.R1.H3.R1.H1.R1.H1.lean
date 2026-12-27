import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s27518 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 9298023787849274884120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 8191147080333092323342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507057873125)) (node (node (lf 3288604685) (lf 3416479) (lf 3288604685) (lf 3288604685)) (node (lf 15906218149) (lf 9298023790048298139676) (lf 15906218149) (lf 15906218149)) (node (lf 51132995625029) (lf 8707655924293503942688) (lf 51132995625029) (lf 51132995625029)) (lf 8389566549)) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 134152768102548) (lf 8264952087519248678956) (lf 134152768102548) (lf 134152768102548)) (node (lf 14698569883) (lf 1818718) (lf 14698569883) (lf 14698569883)) (lf 141304358985919)) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 11658630516849915559964) (lf 9150611997831264501844) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 141302345474209) (lf 3326221))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 8412426952121298173980) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 8117261028144852451348) (lf 876623) (lf 876623)) (lf 61030076833839)) (node (node (lf 46732801187861) (lf 878304192119652376) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524477583) (lf 9298185919634883772444) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206549) (lf 129753110380576) (lf 134705007206549) (lf 134705007206549)) (lf 2039929)) (node (node (lf 981886983952621714) (lf 878304193461829676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 8855392014166615818286) (lf 1515577) (lf 1515577)) (lf 139103053766869) (lf 70927023808577)) (node (node (lf 8191210140627843104910) (lf 1080973874818842696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 5682263784414951669772) (lf 12953575611) (lf 12953575611)) (lf 130307497681093) (lf 3195163))) (node (node (node (lf 13490266265) (lf 3375461) (lf 13490266265) (lf 13490266265)) (node (lf 1333096279248805924) (lf 6862963500321660567580) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 6241755205) (lf 1212436) (lf 6241755205) (lf 6241755205)) (lf 62129856946225)) (node (node (lf 954862087519248530) (lf 878300893853155356) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695688745) (lf 8855220868584682405918) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101255881) (lf 8707746005082144538672) (lf 15101255881) (lf 15101255881)) (lf 16980598971)) (node (node (lf 6241394717) (lf 900827139535339566) (lf 6241394717) (lf 6241394717)) (node (lf 12953526425) (lf 9372026952319524274228) (lf 12953526425) (lf 12953526425)) (lf 69825498701855) (lf 141304359002353)) (node (node (lf 87046201075363972919820312) (lf 1117010368419266646) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691323553) (lf 6493992581253686394892) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526599) (lf 3457327))) (node (node (node (lf 112161730035853) (lf 3482023) (lf 112161730035853) (lf 112161730035853)) (node (lf 128655344107682) (lf 6862999529118679597084) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 107762474844186) (lf 7449862223) (lf 7449862223)) (lf 958563)) (node (node (lf 31338296188949) (lf 878300893987373086) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751766697) (lf 9372026940224896368670) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867253227720) (lf 1605700) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304224653533)) (node (node (lf 990879889489084564) (lf 1026927929504596020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3959857197) (lf 9298194946625347829824) (lf 3959857197) (lf 3959857197)) (lf 53332690051105) (lf 141303956119745)) (node (node (lf 1008911880453062808) (lf 1135033563021803622) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 129751768203276) (lf 1614019) (lf 1614019)) (lf 16040943843) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 8855464059666025971736) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 107761669537806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507057627309)) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 8191246169420499304480) (lf 64327135043605) (lf 64327135043605)) (lf 7852433461)) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 466967) (lf 9371810775139363586092) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 1933420) (lf 51133398294557) (lf 51133398294557)) (lf 1153061709118554334)) (node (node (lf 122606352326807) (lf 1008913531800387648) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126092673052) (lf 9150612004428334268512) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 15504023779) (lf 3457297))) (node (node (node (lf 4764852231) (lf 3277149) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 9371657643955939688476) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 87970862596116) (lf 1695949) (lf 1695949)) (lf 132507192058031)) (node (node (lf 83418980840616371454885892) (lf 963877532842246168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745419407) (lf 9372026939125384740892) (lf 11745419407) (lf 11745419407)) (node (lf 1540282755446358038) (lf 107763145932836) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 206716307144760)) (node (node (lf 2214830107) (lf 963877534184423468) (lf 2214830107) (lf 2214830107)) (node (lf 8120639541) (lf 8855464071760653877294) (lf 8120639541) (lf 8120639541)) (lf 139103053717661) (lf 70926889590897)) (node (node (lf 53328528793629) (lf 963886881576763476) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 81373255860236) (lf 12819325103) (lf 12819325103)) (lf 130307497435301) (lf 3326235))) (node (node (node (lf 109962438312070) (lf 3424615) (lf 109962438312070) (lf 109962438312070)) (node (lf 101716705222821) (lf 8855211860285916020764) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241755149) (lf 8191345242015231868948) (lf 6241755149) (lf 6241755149)) (lf 1657395039200722992)) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 7583703085) (lf 9371783745845017919518) (lf 7583703085) (lf 7583703085)) (node (lf 14430052505) (lf 1441840) (lf 14430052505) (lf 14430052505)) (lf 9372081034554964132026)) (node (node (lf 6241361933) (lf 1026927929101942830) (lf 6241361933) (lf 6241361933)) (node (lf 1531963) (lf 9298122885732774887482) (lf 1531963) (lf 1531963)) (lf 140202833862871) (lf 141304358969537)) (node (node (lf 106113677910169) (lf 1035951072684589152) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 96766418878476) (lf 141300197695665) (lf 141300197695665)) (lf 127008761233574) (lf 3391797))) (node (node (node (lf 5301985295) (lf 3539315) (lf 5301985295) (lf 5301985295)) (node (lf 59926672416805) (lf 9371756723147742019612) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 1261594) (lf 16040714439) (lf 16040714439)) (lf 2056437)) (node (node (lf 1261038683667218452) (lf 954870333990141982) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 864788446912544936) (lf 7895990182247599030312) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253129368) (lf 140750642741316) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1153060609606910172)) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 8389091373) (lf 9298276011418640646208) (lf 8389091373) (lf 8389091373)) (lf 1585320401457348640) (lf 9482770506747171569856)) (node (node (lf 11208532131) (lf 1144046259834699888) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 120955675049996) (lf 1613893) (lf 1613893)) (lf 2056427) (lf 3309885)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 6198817663272125448220) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1163278) (lf 1646665) (lf 1646665)) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 3211649) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 8265105201110486532124) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 122056528871456) (lf 14832804051) (lf 14832804051)) (lf 16712114357)) (node (node (lf 87421711769747) (lf 1035935127954047016) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103722518) (lf 9298167914032467279916) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725987057693) (lf 140753327095916) (lf 68725987057693) (lf 68725987057693)) (lf 1148555359906676926)) (node (node (lf 87421577519247) (lf 1116999922857476160) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9372081019704308629600) (lf 4362592287) (lf 4362592287)) (lf 8634112179769926238370) (lf 3326229))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (node (lf 11745419399) (lf 7379454319987958022172) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 90169885884436) (lf 1695939) (lf 1695939)) (lf 9372026984762366017742)) (node (node (lf 117108525670547) (lf 1080971123154092056) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 6420223629252828135454) (lf 16040452239) (lf 16040452239)) (node (lf 14967038151) (lf 1343524) (lf 14967038151) (lf 14967038151)) (lf 17249018041)) (node (node (lf 1946378253) (lf 1080971124496269356) (lf 1946378253) (lf 1946378253)) (node (lf 3825541145) (lf 8264979113515059462196) (lf 3825541145) (lf 3825541145)) (lf 9298167940976811278492) (lf 70926889525313)) (node (node (lf 6509830175) (lf 1080980471888609364) (lf 6509830175) (lf 6509830175)) (node (lf 17114325167) (lf 8117261023746805940236) (lf 17114325167) (lf 17114325167)) (lf 1062975421309026468) (lf 3227941))) (node (node (node (lf 221195) (lf 3195245) (lf 221195) (lf 221195)) (node (lf 828759099802173604) (lf 6862972507520915324956) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758931085) (lf 130851816718356) (lf 13758931085) (lf 13758931085)) (lf 141303419363505)) (node (node (lf 10671546515) (lf 1035935127148740636) (lf 10671546515) (lf 10671546515)) (node (lf 7583834161) (lf 9371900839435329765406) (lf 7583834161) (lf 7583834161)) (node (lf 15101239449) (lf 8781650074967428808752) (lf 15101239449) (lf 15101239449)) (lf 8658067549)) (node (node (lf 86322065875085) (lf 1135014320159031342) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325083) (lf 9371846814931498893376) (lf 12819325083) (lf 12819325083)) (lf 9371954918371161194702) (lf 141304224751857)) (node (node (lf 123705863938201) (lf 1144037463741677664) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119024) (lf 107761535320076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7449976939) (lf 3359031))) (node (node (node (lf 95668115988614) (lf 3424633) (lf 95668115988614) (lf 95668115988614)) (node (lf 3020201997) (lf 8412553052910864777244) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 8191345245313766752282) (lf 16040714383) (lf 16040714383)) (lf 2056403)) (node (node (lf 10268893333) (lf 1035935127282958366) (lf 10268893333) (lf 10268893333)) (node (lf 1080969475564863656) (lf 8855337967672552390696) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376087579) (lf 129755660517446) (lf 6376087579) (lf 6376087579)) (lf 70927023824991)) (node (node (lf 52229017165847) (lf 954870335869190202) (lf 52229017165847) (lf 52229017165847)) (node (lf 8389140533) (lf 9371909869724328706120) (lf 8389140533) (lf 8389140533)) (lf 15101321437) (lf 3162371)) (node (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 84671925010446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930605) (lf 3408193)))) (node (node (node (node (lf 106663500726406) (lf 3539285) (lf 106663500726406) (lf 106663500726406)) (node (lf 1026919682362613922) (lf 7379409283991684235292) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1646789) (lf 8707863079980758712334) (lf 1646789) (lf 1646789)) (lf 1957999)) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 9298167905236374257692) (lf 11879702695) (lf 11879702695)) (node (lf 16443482325) (lf 140748226822176) (lf 16443482325) (lf 16443482325)) (lf 16443547861)) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 9372026947921477763116) (lf 1564839) (lf 1564839)) (lf 105181121531399715726917660) (lf 70927023841377)) (node (node (lf 122608365592719) (lf 963880284506996808) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 9372081028500401651824) (lf 8523341883) (lf 8523341883)) (lf 64328208785445) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 9150341751067296202780) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 9372026984762097385646)) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 6641602572536254922782) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255893) (lf 122056797306916) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 2214830101) (lf 1144021519279570988) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 9371810779537410097204) (lf 12416622761) (lf 12416622761)) (lf 69825498701915) (lf 70926620958785)) (node (node (lf 4362346521) (lf 1008923977362178134) (lf 4362346521) (lf 4362346521)) (node (lf 8657575985) (lf 7305631306099873546252) (lf 8657575985) (lf 8657575985)) (lf 1892455) (lf 3457321))) (node (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774947) (lf 8412499009715336232988) (lf 12550774947) (lf 12550774947)) (node (lf 1695823) (lf 87971265249306) (lf 1695823) (lf 1695823)) (lf 132507124990128)) (node (node (lf 14429642887) (lf 1144021518205829148) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849709) (lf 9371972897029367824414) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 8781713125362212110384) (lf 16711950537) (lf 16711950537)) (lf 141304224768221)) (node (node (lf 121506840682645) (lf 900827139937992756) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362559541) (lf 9298167925027583557696) (lf 4362559541) (lf 4362559541)) (lf 9371954918370892693662) (lf 141304224686273)) (node (node (lf 1008894837821505688) (lf 1135032463510175844) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027619828400288) (lf 8781541968785162420236) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16040960235) (lf 3506487))) (node (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686309) (lf 9371783744745506291740) (lf 11879686309) (lf 11879686309)) (node (lf 14295916691) (lf 7231916398394055458848) (lf 14295916691) (lf 14295916691)) (lf 8121131109)) (node (node (lf 10805780629) (lf 1135014319085289502) (lf 10805780629) (lf 10805780629)) (node (lf 11363716797751741415444) (lf 8855464068462118993960) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14832853147) (lf 1802332) (lf 14832853147) (lf 14832853147)) (lf 14093889002893577273406)) (node (node (lf 52228882915343) (lf 1035935129162006586) (lf 52228882915343) (lf 52228882915343)) (node (lf 3557138461) (lf 9372026963314640552008) (lf 3557138461) (lf 3557138461)) (lf 15101321377) (lf 3178765)) (node (node (lf 55528894341157) (lf 7084360455804573614104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 90169483231246) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 110016382146554406048989228) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 9371810764144247308312) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 8781442890692871716878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104396091621)) (node (node (lf 149536802717708) (lf 3359103) (lf 149536802717708) (lf 149536802717708)) (node (lf 15906218125) (lf 9371810766343270563868) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 107762877497376) (lf 46734814781461) (lf 46734814781461)) (lf 8389566517)) (node (node (lf 1319065) (lf 878304193193394216) (lf 1319065) (lf 1319065)) (node (lf 1098979476296204436) (lf 8265006130714777223212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16846119067) (lf 129757271130206) (lf 16846119067) (lf 16846119067)) (lf 141304358887647)) (node (node (lf 105014166282395) (lf 900827140743299136) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658900736126495391772) (lf 9150593984532266614870) (lf 11658900736126495391772) (lf 11658900736126495391772)) (lf 17248821409) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 8855148809891132719132) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 6493974571253223391252) (lf 647179) (lf 647179)) (lf 69826438324271)) (node (node (lf 83417800140907063963435012) (lf 878307490654584856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 9371972895929856196636) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002017000365523092) (lf 8781713116566119088160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 206716776947828)) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 8855401021365870575662) (lf 4362543157) (lf 4362543157)) (lf 139103322218709) (lf 70927023743073)) (node (node (lf 8191210140627843072142) (lf 1117002671837872200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 7305577262904345001996) (lf 12953575599) (lf 12953575599)) (lf 125909316706469) (lf 3244315))) (node (node (node (lf 11275534470) (lf 3457381) (lf 11275534470) (lf 11275534470)) (node (lf 97318121824421) (lf 7822194192156302082076) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315497029) (lf 129752305074196) (lf 7315497029) (lf 7315497029)) (lf 70926084202545)) (node (node (lf 954862087519273109) (lf 878304192388087836) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362477615) (lf 9297942726354516951070) (lf 4362477615) (lf 4362477615)) (node (lf 16711950551) (lf 108863462883376) (lf 16711950551) (lf 16711950551)) (lf 17114816747)) (node (node (lf 1946329101) (lf 954870335063883822) (lf 1946329101) (lf 1946329101)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (lf 69825364418591) (lf 141304359002337)) (node (node (lf 88521357631641) (lf 1135024766928781398) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 90169349013516) (lf 141300197744817) (lf 141300197744817)) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 128655344124066) (lf 7084360458003596869660) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 108861986488346) (lf 6375989263) (lf 6375989263)) (lf 958547)) (node (node (lf 10330428900450345598996) (lf 878304192522305566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 9372080983420424912926) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008923978503880856) (lf 129755526299716) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104664527069)) (node (node (lf 990879889489084556) (lf 1035935128759353396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3959857181) (lf 9150666030031676768320) (lf 3959857181) (lf 3959857181)) (lf 70925010329633) (lf 141303419248833)) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 130851279847436) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 9150620972045170425880) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 108861181181966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127590573)) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 8707755003485306273824) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980582645)) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516135) (lf 9371846803936382615596) (lf 516135) (lf 516135)) (node (lf 53332555767885) (lf 1949806) (lf 53332555767885) (lf 53332555767885)) (lf 1153061709118554302)) (node (node (lf 105014166282383) (lf 1026927930309902400) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 9371981940512506298464) (lf 1564735) (lf 1564735)) (lf 15772459235) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3293533) (lf 4764917767) (lf 4764917767)) (node (lf 11342766215) (lf 6346436651858344083484) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 8117288049742616723476) (lf 1679555) (lf 1679555)) (lf 140203907735727)) (node (node (lf 83418980840616371656237060) (lf 1008913529116033048) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 9298275991627431346204) (lf 16040452263) (lf 16040452263)) (node (lf 1540278906820018198) (lf 108862657576996) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 206716776947768)) (node (node (lf 15944730714125) (lf 1008913530458210348) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543145) (lf 9150666020136072118318) (lf 4362543145) (lf 4362543145)) (lf 9298167940976811344076) (lf 70926889590881)) (node (node (lf 2214846489) (lf 1008922877850550356) (lf 2214846489) (lf 2214846489)) (node (lf 12819325087) (lf 5903651734897633214476) (lf 12819325087) (lf 12819325087)) (lf 134705543946405) (lf 3473695))) (node (node (node (lf 13423149208) (lf 3457383) (lf 13423149208) (lf 13423149208)) (node (lf 11879653541) (lf 9150359765465805717532) (lf 11879653541) (lf 11879653541)) (node (lf 7315496973) (lf 120956211920916) (lf 7315496973) (lf 7315496973)) (lf 1657395039200706608)) (node (node (lf 5838725143) (lf 963877533110681628) (lf 5838725143) (lf 5838725143)) (node (lf 4362477609) (lf 8855301933377975222302) (lf 4362477609) (lf 4362477609)) (node (lf 16711868569) (lf 129754184122416) (lf 16711868569) (lf 16711868569)) (lf 2072701)) (node (node (lf 88521223397525) (lf 1035935128356700206) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341787) (lf 9298167921729048674362) (lf 4228341787) (lf 4228341787)) (lf 140202833862815) (lf 141304358904033)) (node (node (lf 123705863954585) (lf 1080987068958376032) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 8707655913298387664908) (lf 141300197695649) (lf 141300197695649)) (lf 130857387475110) (lf 3424565))) (node (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288702989) (lf 7084387479601361141788) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 129752707727386) (lf 13893165199) (lf 13893165199)) (lf 2007267)) (node (node (lf 1261038684137005078) (lf 963877533244899358) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1080961229026328744) (lf 8412499016312405999656) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867118911640) (lf 120959567364166) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1139548161054703836)) (node (node (lf 18144022454295) (lf 1144021519816441908) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389091357) (lf 9372062987713613070400) (lf 8389091357) (lf 8389091357)) (lf 12987084341976450695200) (lf 9482770506746634698944)) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 129751768203276) (lf 55531042054213) (lf 55531042054213)) (lf 1941613) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 129751902421006) (lf 13490512069) (lf 13490512069)) (lf 9298240007368015970476)) (node (node (lf 14161240211) (lf 107214463729675) (lf 14161240211) (lf 14161240211)) (node (lf 11142112670088899641358) (lf 9371909845535072895004) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14295916741) (lf 1310752) (lf 14295916741) (lf 14295916741)) (lf 16980549861)) (node (node (lf 102815008792731) (lf 1080971124227833896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 9371954890327439704108) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 140753461313646) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9298240002412830916708) (lf 8523358271) (lf 8523358271)) (lf 1876069) (lf 3375385))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 7822176177757792567324) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 90169885884436) (lf 1794255) (lf 1794255)) (lf 9372026984762366017710)) (node (node (lf 99516339658901) (lf 1116999920173121560) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 8855193846986918133790) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038103) (lf 129753378816036) (lf 14967038103) (lf 14967038103)) (lf 140754200461496)) (node (node (lf 51129237069837) (lf 1116999921515298860) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 7822284277342989189172) (lf 8120639529) (lf 8120639529)) (lf 9298154428528259072156) (lf 70926889394241)) (node (node (lf 53330676293663) (lf 1117009268907638868) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 8191048000041778364428) (lf 17114325151) (lf 17114325151)) (lf 1099004218327990436) (lf 3309861))) (node (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 11745468579) (lf 7822203199355556839452) (lf 11745468579) (lf 11745468579)) (node (lf 15906611405) (lf 7305631313796454940698) (lf 15906611405) (lf 15906611405)) (lf 141303419347121)) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 14429642899) (lf 14429642899)) (node (lf 91882494649641645491191848) (lf 9371909846634584522782) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 16711852233) (lf 129754184122416) (lf 16711852233) (lf 16711852233)) (lf 8389501021)) (node (node (lf 121506572230805) (lf 1144021519413788718) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845889723) (lf 9371900858127027437632) (lf 16845889723) (lf 16845889723)) (lf 8265145767599913156766) (lf 141304224751841)) (node (node (lf 123708011454621) (lf 1035953271707844708) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119008) (lf 108861046964236) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8255283307) (lf 3408183))) (node (node (node (lf 113260302033030) (lf 3449251) (lf 113260302033030) (lf 113260302033030)) (node (lf 7315234853) (lf 8855274910680699322396) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 6493992592248802672672) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 137455329886418)) (node (node (lf 10805780631) (lf 1080971123556745246) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 130855172161606) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 52229017165839) (lf 963877535123947578) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362444829) (lf 9371954905720602493000) (lf 4362444829) (lf 4362444829)) (lf 141302345490653) (lf 3514795)) (node (node (lf 29140078370853) (lf 6641539518842936737816) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965122) (lf 87970459942926) (lf 954875284611965122) (lf 954875284611965122)) (lf 68726792429613) (lf 3440961)))) (node (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 7822131141761518780444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 647245) (lf 129751902421006) (lf 647245) (lf 647245)) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 878296495538143256) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 9371954881531346681884) (lf 12819243183) (lf 12819243183)) (node (lf 14832803989) (lf 8191345248612301635616) (lf 14832803989) (lf 14832803989)) (lf 16443547829)) (node (node (lf 981871590655615122) (lf 878297596391964716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564823) (lf 8855301942174068244526) (lf 1564823) (lf 1564823)) (lf 105181121517887267174711324) (lf 70927023841345)) (node (node (lf 7010483411371519295630) (lf 1008916280780783688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 9372081032898448162936) (lf 4228243487) (lf 4228243487)) (lf 13134604257418382426148) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 1333091880732508196) (lf 9371702679952213475356) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1925339) (lf 108861583835156) (lf 1925339) (lf 1925339)) (lf 9372022478413690945710)) (node (node (lf 810733705035423890) (lf 878294296783290396) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719405) (lf 7895981169550786134046) (lf 3288719405) (lf 3288719405)) (node (lf 14430150857) (lf 129753378816036) (lf 14430150857) (lf 14430150857)) (lf 8523833403)) (node (node (lf 51129505521685) (lf 878300895061114926) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (lf 69825498701911) (lf 70926084087873)) (node (node (lf 6509830169) (lf 1026938375871692886) (lf 6509830169) (lf 6509830169)) (node (lf 8657575969) (lf 87970325725196) (lf 8657575969) (lf 8657575969)) (lf 61029808136231) (lf 3506473))) (node (node (node (lf 11544002701) (lf 3285391) (lf 11544002701) (lf 11544002701)) (node (lf 102266259734690) (lf 9150368772665060474908) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 90170288537626) (lf 6375989319) (lf 6375989319)) (lf 140753663541424)) (node (node (lf 7895918115861830975622) (lf 878294296917508126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9150620975343705309214) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 108864805060676) (lf 15101141145) (lf 15101141145)) (lf 139105067180253)) (node (node (lf 121506840682637) (lf 954870335466537012) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362559533) (lf 9371954901322555981888) (lf 4362559533) (lf 4362559533)) (lf 9371950412022486253726) (lf 141304224555201)) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1597507) (lf 120955675049996) (lf 1597507) (lf 1597507)) (lf 15906726115) (lf 3522871))) (node (node (node (lf 2214715405) (lf 3187075) (lf 2214715405) (lf 2214715405)) (node (lf 11879686285) (lf 7822284264148849655836) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 96767761055776) (lf 14430134419) (lf 14430134419)) (lf 8121131093)) (node (node (lf 10805780629) (lf 1144021518340046878) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 7084333445201925619756) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 129757136912476) (lf 14967070931) (lf 14967070931)) (lf 14093889002892771967038)) (node (node (lf 52231030431759) (lf 1080971125435793466) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389042221) (lf 9372062992111659581512) (lf 8389042221) (lf 8389042221)) (lf 141302345490593) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 9150395792063801491480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8191093037137563779086) (lf 1630279) (lf 1630279)) (lf 110016824881924623630434348) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 9371846792941266337816) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 107761669537806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507057823917)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 9371846795140289593372) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327672045637) (lf 108862389141536) (lf 64327672045637) (lf 64327672045637)) (lf 7852564565)) (node (node (lf 12416458905) (lf 878307491728326696) (lf 12416458905) (lf 12416458905)) (node (lf 134152566636692) (lf 8855301941074556616748) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810525) (lf 130856782774366) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 122606352326811) (lf 954870336271843392) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658900736126495326236) (lf 9150611998930776129622) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 1153045214564941984) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 9150296715071022415900) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 7231844334202947633172) (lf 876635) (lf 876635)) (lf 69826438291503)) (node (node (lf 83418980732527781374738436) (lf 900827138058944536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 9150666010240467468316) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 96768029491236) (lf 1761367) (lf 1761367)) (lf 1693423836756607032)) (node (node (lf 18143888236565) (lf 900827139401121836) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639465) (lf 9298167915131978907694) (lf 3825639465) (lf 3825639465)) (lf 123709890928797) (lf 70927023743041)) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 81373255860236) (lf 12953575583) (lf 12953575583)) (lf 134706081079493) (lf 3277083))) (node (node (node (lf 13423018118) (lf 3359079) (lf 13423018118) (lf 13423018118)) (node (lf 11342766245) (lf 8264916049926136627228) (lf 11342766245) (lf 11342766245)) (node (lf 5167947789) (lf 130851816718356) (lf 5167947789) (lf 5167947789)) (lf 70926084186161)) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 7583703087) (lf 8855247890182446678046) (lf 7583703087) (lf 7583703087)) (node (lf 15101255833) (lf 120958090969136) (lf 15101255833) (lf 15101255833)) (lf 17114816699)) (node (node (lf 51129237020685) (lf 963877534318641198) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 8855301948771138011194) (lf 12416524441) (lf 12416524441)) (lf 105784551419033653416149022) (lf 141304359002305)) (node (node (lf 106113677910173) (lf 1144031966183538774) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 90169349013516) (lf 141300197744801) (lf 141300197744801)) (lf 130857387704518) (lf 3211569))) (node (node (node (lf 3154370575) (lf 3391859) (lf 3154370575) (lf 3154370575)) (node (lf 1417261) (lf 8264952078723155656732) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 120956614574106) (lf 7449731087) (lf 7449731087)) (lf 811091)) (node (node (lf 1261025489527685140) (lf 878307491057238046) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 132504104607917) (lf 7379481348182792060968) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227672) (lf 130855037943876) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1153060609606975724)) (node (node (lf 990878240020267148) (lf 1080971125033140276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389091381) (lf 9298239982621621616704) (lf 8389091381) (lf 8389091381)) (lf 70925010313249) (lf 9482770506747171700960)) (node (node (lf 2617548835) (lf 1117024662070427760) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 140746884644876) (lf 1728707) (lf 1728707)) (lf 1958123) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 9371981900930087698456) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 120955809267726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298240007368016167116)) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 9298113862040845713436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879316) (lf 8781541979780278698016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114405)) (node (node (lf 85232590957989897477251082) (lf 1008913530189774888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516119) (lf 8265105209906579554348) (lf 516119) (lf 516119)) (node (lf 68725987057749) (lf 2097280) (lf 68725987057749) (lf 68725987057749)) (lf 1153061709118423230)) (node (node (lf 122606352326799) (lf 1035935129564659776) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 9372026976508780085344) (lf 4362592315) (lf 4362592315)) (lf 15369789603) (lf 3227925))) (node (node (node (lf 1171591) (lf 3342685) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 6420223628153316507676) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 87970862596116) (lf 1794253) (lf 1794253)) (lf 140203773485231)) (node (node (lf 99516071190675) (lf 1026927927625547800) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226767) (lf 9372062967922403770396) (lf 12819226767) (lf 12819226767)) (node (lf 1540282755446259734) (lf 120957285662756) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 17249018101)) (node (node (lf 1946378261) (lf 1026927928967725100) (lf 1946378261) (lf 1946378261)) (node (lf 4362543129) (lf 9298239972726016966702) (lf 4362543129) (lf 4362543129)) (lf 8265136760400524181660) (lf 70926889590849)) (node (node (lf 53328528793625) (lf 1026937276360065108) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 7305604284502109274124) (lf 17114325179) (lf 17114325179)) (lf 1099008066820260036) (lf 3326241))) (node (node (node (lf 106507) (lf 3539303) (lf 106507) (lf 106507)) (node (lf 12416524453) (lf 9297933718055750565916) (lf 12416524453) (lf 12416524453)) (node (lf 14832738501) (lf 122055723565076) (lf 14832738501) (lf 14832738501)) (lf 141303419363565)) (node (node (lf 10671562903) (lf 1008913529384468508) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 9298023791147809767454) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239497) (lf 130853695766576) (lf 15101239497) (lf 15101239497)) (lf 70926889492573)) (node (node (lf 88521223397517) (lf 1080971124630487086) (lf 88521223397517) (lf 88521223397517)) (node (lf 8254873627) (lf 8855464078357723643962) (lf 8254873627) (lf 8254873627)) (lf 140202699612375) (lf 141304358904001)) (node (node (lf 123708011454623) (lf 1117015865977405536) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 107761535320076) (lf 141300197630113) (lf 141300197630113)) (lf 1071983720075411622) (lf 3473717))) (node (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315267629) (lf 7822257242551085383708) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 130852219371546) (lf 16040845519) (lf 16040845519)) (lf 2007251)) (node (node (lf 1261038684137005076) (lf 1008913529518686238) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1080969475564880044) (lf 8486285992607378423848) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376104027) (lf 122059079008326) (lf 6376104027) (lf 6376104027)) (lf 1153060609204256988)) (node (node (lf 18144022454287) (lf 878307492936286266) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362510381) (lf 9372081002112122585152) (lf 4362510381) (lf 4362510381)) (lf 1585337444088922144) (lf 9482770504547611443392)) (node (node (lf 1368227) (lf 1144050657881211000) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 130851279847436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727060930661) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 810742502202319010) (lf 6420178592157042720796) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13490512069) (lf 130851414065166) (lf 13490512069) (lf 13490512069)) (lf 9298226494919463764140)) (node (node (lf 945840594210685075) (lf 107215269134347) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11142328850567662002214) (lf 8412724189696705167388) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 121510330785941) (lf 129753110380576) (lf 121510330785941) (lf 121510330785941)) (lf 16980549845)) (node (node (lf 102815008776339) (lf 1116999921246863400) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 8855464070661142249516) (lf 1515687) (lf 1515687)) (node (lf 105181121531399715726983244) (lf 130856782774366) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70927023841401)) (node (node (lf 122606218076303) (lf 1144021520621748288) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9298276037806919712880) (lf 4228341807) (lf 4228341807)) (lf 55531981545509) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 96766955749396) (lf 1925327) (lf 1925327)) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 1135014318682636312) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 9150341752166807830558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 130852890460196) (lf 14430036119) (lf 14430036119)) (lf 2056315)) (node (node (lf 6241361947) (lf 1135001672419401772) (lf 6241361947) (lf 6241361947)) (node (lf 8120639513) (lf 8265006135112823734324) (lf 8120639513) (lf 8120639513)) (lf 9298167940976408625308) (lf 70926621089889)) (node (node (lf 4362346525) (lf 1135023667417153620) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 84671790792716) (lf 1581121) (lf 1581121)) (lf 9003074083391570215076) (lf 3375401))) (node (node (node (lf 3020136461) (lf 3260781) (lf 3020136461) (lf 3020136461)) (node (lf 12550791341) (lf 7895990175650529263644) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 87971265249306) (lf 14832738445) (lf 14832738445)) (lf 140753663541484)) (node (node (lf 10671546503) (lf 1116999920441557020) (lf 10671546503) (lf 10671546503)) (node (lf 97318524526761) (lf 9298167906335885885470) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295834777) (lf 130853695766576) (lf 14295834777) (lf 14295834777)) (lf 114852675792889672658419804)) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 9298122889031309770816) (lf 16845856923) (lf 16845856923)) (lf 9371954918371161194654) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 1080989267981631588) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231053472) (lf 8191246158425383026700) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7449960547) (lf 3424567))) (node (node (node (lf 113261375774854) (lf 3473785) (lf 113261375774854) (lf 113261375774854)) (node (lf 59926403915789) (lf 9150422815860589019164) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 90170691190816) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 10805780631) (lf 1116999920575774750) (lf 10805780631) (lf 10805780631)) (node (lf 3825639445) (lf 8855392010868080934952) (lf 3825639445) (lf 3825639445)) (node (lf 14832853203) (lf 140750776959046) (lf 14832853203) (lf 14832853203)) (lf 14093889002893577404510)) (node (node (lf 52231030448159) (lf 1008913531397734458) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389140525) (lf 9371972920119112007752) (lf 8389140525) (lf 8389140525)) (lf 123710025212065) (lf 3547567)) (node (node (lf 55528357437477) (lf 9297870665461944008728) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878649893058) (lf 87970459942926) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 110016824881924623630630988) (lf 3506497)))) (node (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631073957) (lf 7895918118056491204636) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 876621) (lf 8781713106670514438158) (lf 876621) (lf 876621)) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 878297595049787416) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702671) (lf 8855464061865049227292) (lf 11879702671) (lf 11879702671)) (node (lf 16443416773) (lf 120957017227296) (lf 16443416773) (lf 16443416773)) (lf 16443416757)) (node (node (lf 981886983952629915) (lf 810742495423397932) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 9298023799943902789678) (lf 1368215) (lf 1368215)) (lf 105181121531399715324264476) (lf 70927023808625)) (node (node (lf 8191075032088930599054) (lf 1026930679290298440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 78074720927756) (lf 8523341871) (lf 8523341871)) (lf 13134604253569890156580) (lf 3522841))) (node (node (node (lf 11342651527) (lf 3514795) (lf 11342651527) (lf 11342651527)) (node (lf 1333096278779019300) (lf 6420241642551826022428) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1053962173398220994) (lf 120956211920916) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1974385)) (node (node (lf 954848893111279762) (lf 878296495806578716) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35737416622121) (lf 8264916051025648255006) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711868629) (lf 107763951239216) (lf 16711868629) (lf 16711868629)) (lf 17114833147)) (node (node (lf 2214830093) (lf 878304193596047406) (lf 2214830093) (lf 2214830093)) (node (lf 16711622837) (lf 9298167918430513791028) (lf 16711622837) (lf 16711622837)) (lf 53332690001951) (lf 116061638510497148122693696)) (node (node (lf 53330676293657) (lf 1035945575126450262) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 8117288045344570212364) (lf 70922862469153) (lf 70922862469153)) (lf 1612349146651181094) (lf 3522857))) (node (node (node (lf 13691486349) (lf 3441009) (lf 13691486349) (lf 13691486349)) (node (lf 128654538801314) (lf 9297942725255005323292) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731143) (lf 90170288537626) (lf 7449731143) (lf 7449731143)) (lf 140753663525040)) (node (node (lf 1253401) (lf 878296495940796446) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 9371981904228622581790) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950489) (lf 120959433146436) (lf 16711950489) (lf 16711950489)) (lf 141304224719085)) (node (node (lf 121506572181645) (lf 963877534721294388) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362559517) (lf 8855464081656258527296) (lf 4362559517) (lf 4362559517)) (lf 1843297) (lf 141303956250849)) (node (node (lf 1008911880453079196) (lf 1080990367493259366) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 565315) (lf 122055186694156) (lf 565315) (lf 565315)) (lf 16846266603) (lf 3359035))) (node (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 15906250925) (lf 8265006121918684200988) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 8117360113933724549152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061)) (node (node (lf 12416393365) (lf 878296496611885096) (lf 12416393365) (lf 12416393365)) (node (lf 101167217803412) (lf 8855220876281263800364) (lf 101167217803412) (lf 101167217803412)) (node (lf 16846151899) (lf 130856648556636) (lf 16846151899) (lf 16846151899)) (lf 141304358985967)) (node (node (lf 86441664369572614550798358) (lf 1116999922454822970) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389042205) (lf 9372081006510169096264) (lf 8389042205) (lf 8389042205)) (lf 17248821469) (lf 3260685)) (node (node (lf 88255274414894044227608610) (lf 7822284261949826400280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687899719) (lf 90169483231246) (lf 56630687899719) (lf 56630687899719)) (lf 110016824868412175078228012) (lf 3195205))))) (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 9298167903037351002136) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 8191237152325639897102) (lf 127008023044231) (lf 127008023044231)) (lf 139104396091565)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995510293) (lf 8117459193125526880288) (lf 51132995510293) (lf 51132995510293)) (lf 7852564533)) (node (node (lf 1515673) (lf 900827139132686376) (lf 1515673) (lf 1515673)) (node (lf 466983) (lf 9298023798844391161900) (lf 466983) (lf 466983)) (node (lf 53332555817045) (lf 140752387571806) (lf 53332555817045) (lf 53332555817045)) (lf 141304358756543)) (node (node (lf 88521357582479) (lf 963877535526600768) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900732827557789724) (lf 9372081014206750490710) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 6913040483) (lf 3326223))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 9297870667660967264284) (lf 11342766243) (lf 11342766243)) (node (lf 99740291233317385855844362) (lf 7305631310497920057364) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 140203907735783)) (node (node (lf 83418980840616371656237074) (lf 954870333587488792) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 9298239962830412316700) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540282755446358086) (lf 8707655926492527198244) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 1693423836756607032)) (node (node (lf 18143888236557) (lf 954870334929666092) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 9371954891426951331886) (lf 3825639449) (lf 3825639449)) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 1318945) (lf 1144024269602144328) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 8117234002149041668108) (lf 17114341567) (lf 17114341567)) (lf 134706081079461) (lf 3293467))) (node (node (node (lf 13423149190) (lf 3408231) (lf 13423149190) (lf 13423149190)) (node (lf 11879653543) (lf 8412490002516081475612) (lf 11879653543) (lf 11879653543)) (node (lf 7315628109) (lf 140747421515796) (lf 7315628109) (lf 7315628109)) (lf 13577380161132323242032)) (node (node (lf 2080579607) (lf 900827138327379996) (lf 2080579607) (lf 2080579607)) (node (lf 4362477613) (lf 9297996769550045495326) (lf 4362477613) (lf 4362477613)) (node (lf 16711868617) (lf 122057602613296) (lf 16711868617) (lf 16711868617)) (lf 16846119099)) (node (node (lf 6241361941) (lf 1008913530592428078) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 9371846811632964010042) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424664121374) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 1026943873429831776) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 8707601870102859120652) (lf 106115288670369) (lf 106115288670369)) (lf 130857387704486) (lf 3309873))) (node (node (node (lf 5301854223) (lf 3506547) (lf 5301854223) (lf 5301854223)) (node (lf 3288703013) (lf 9297969746852769595420) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 122056126218266) (lf 14966972615) (lf 14966972615)) (lf 1666398940121808978)) (node (node (lf 10330428900450345598996) (lf 900827138461597726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607913) (lf 7822203205952626606120) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117010369560772760) (lf 129755526299716) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1153060609606975708)) (node (node (lf 990879889489035404) (lf 1116999922052169780) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959791645) (lf 9372026958916594040896) (lf 3959791645) (lf 3959791645)) (lf 1585337444088922204) (lf 9482770506747171700928)) (node (node (lf 6644080675) (lf 1135039060579942512) (lf 6644080675) (lf 6644080675)) (node (lf 1859779) (lf 8191345237617185357836) (lf 1859779) (lf 1859779)) (lf 1925347) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 9372026936926361485336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 122055320911886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007368016167084)) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 120957017227296) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16712114389)) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 319511) (lf 9371909854331165917228) (lf 319511) (lf 319511)) (node (lf 53332555767837) (lf 130857722298476) (lf 53332555767837) (lf 53332555767837)) (lf 1153061708313116862)) (node (node (lf 122608365609119) (lf 1080971125838446656) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 9372063005305799114848) (lf 4362592303) (lf 4362592303)) (lf 15504007331) (lf 3277077))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 6862945485923151052828) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 8707583860102396117012) (lf 1925325) (lf 1925325)) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 1035935126880305176) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 9372080982320913285148) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 122056797306916) (lf 14967038163) (lf 14967038163)) (lf 16712114361)) (node (node (lf 51129237069845) (lf 1080958476085649452) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120705081) (lf 9372026949020989390894) (lf 8120705081) (lf 8120705081)) (lf 9298167940976811344028) (lf 70926889525345)) (node (node (lf 4362346527) (lf 1035944475614822484) (lf 4362346527) (lf 4362346527)) (node (lf 12819226783) (lf 84671790792716) (lf 12819226783) (lf 12819226783)) (lf 1099008066820260004) (lf 3195173))) (node (node (node (lf 122891) (lf 3178861) (lf 122891) (lf 122891)) (node (lf 12416589993) (lf 9371720694350722990108) (lf 12416589993) (lf 12416589993)) (node (lf 15906480325) (lf 129752305074196) (lf 15906480325) (lf 15906480325)) (lf 132507192107185)) (node (node (lf 14429659287) (lf 1026927927893983260) (lf 14429659287) (lf 14429659287)) (node (lf 7583703081) (lf 9371846796239801221150) (lf 7583703081) (lf 7583703081)) (node (lf 16711950549) (lf 8707854091473201627184) (lf 16711950549) (lf 16711950549)) (lf 8658067565)) (node (node (lf 121506840682651) (lf 1116999921649516590) (lf 121506840682651) (lf 121506840682651)) (node (lf 1414197357364863002) (lf 9298185936127558189114) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 140202699579551) (lf 141304358772929)) (node (node (lf 106113677893785) (lf 1135030264486920288) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194036617376) (lf 8117450174931155845132) (lf 869299194036617376) (lf 869299194036617376)) (lf 1925227) (lf 3506485))) (node (node (node (lf 113811198828687) (lf 3408249) (lf 113811198828687) (lf 113811198828687)) (node (lf 59926672416781) (lf 8264979100320919928860) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972559) (lf 140747824168986) (lf 14966972559) (lf 14966972559)) (lf 2056419)) (node (node (lf 10268893333) (lf 1026927928028200990) (lf 10268893333) (lf 10268893333)) (node (lf 1080969475564880040) (lf 8855220874082240544808) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869851) (lf 1622086) (lf 6241869851) (lf 6241869851)) (lf 2089087)) (node (node (lf 52229017165851) (lf 900827140340645946) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362510365) (lf 9371900862525073948744) (lf 4362510365) (lf 4362510365)) (lf 1585337444088905760) (lf 9482761497348356702400)) (node (node (lf 1859747) (lf 1144052856904466556) (lf 1859747) (lf 1859747)) (node (lf 97926681079912863791333380) (lf 81373390077966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722662957) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102818) (lf 6641539521041959993372) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646791) (lf 140747018862606) (lf 1646791) (lf 1646791)) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 9150593952646429409308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 130852622024736) (lf 14832804037) (lf 14832804037)) (lf 16980549813)) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 9298239971626505338924) (lf 1515671) (lf 1515671)) (node (lf 105180088500219139439820828) (lf 130857722298476) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70927023841393)) (node (node (lf 122606218043535) (lf 954873085252239432) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 9372063014101892137072) (lf 4228341791) (lf 4228341791)) (lf 59930162274341) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 8117360107336654782484) (lf 1794243) (lf 1794243)) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 9371702681051725103134) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 140748495257636) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849851)) (node (node (lf 18143888187405) (lf 1135014320024813612) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 70926621089857)) (node (node (lf 6509830173) (lf 1144030866671910996) (lf 6509830173) (lf 6509830173)) (node (lf 4362477601) (lf 6493974566855176880140) (lf 4362477601) (lf 4362477601)) (lf 1099008066820014244) (lf 3424553))) (node (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15772016813) (lf 8264925057125391384604) (lf 15772016813) (lf 15772016813)) (node (lf 15906480269) (lf 8117288053041151606810) (lf 15906480269) (lf 15906480269)) (lf 1153054011731837104)) (node (node (lf 14429708439) (lf 1135014318951071772) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 9150611968144450551838) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852185) (lf 140749300564016) (lf 16711852185) (lf 16711852185)) (lf 141304224768237)) (node (node (lf 88521223348365) (lf 878307492533633076) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451705688218) (lf 8855446067257749012544) (lf 137451705688218) (lf 137451705688218)) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 864779649745649816) (lf 1117018065000661092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933327044768) (lf 8707754992490189996044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8255299691) (lf 3473719))) (node (node (node (lf 113261375897743) (lf 3506553) (lf 113261375897743) (lf 113261375897743)) (node (lf 7315234829) (lf 9297996768450533867548) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 90170691190816) (lf 14430150867) (lf 14430150867)) (lf 8389599349)) (node (node (lf 1253527) (lf 1134993975838007326) (lf 1253527) (lf 1253527)) (node (lf 3557072917) (lf 9371954888128416448552) (lf 3557072917) (lf 3557072917)) (node (lf 16846135515) (lf 122060555403356) (lf 16846135515) (lf 16846135515)) (lf 14093889002893577404478)) (node (node (lf 52228882915351) (lf 1026927929907249210) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389140509) (lf 9371981927318366765128) (lf 8389140509) (lf 8389140509)) (lf 17248821471) (lf 3383707)) (node (node (lf 55528894308389) (lf 6641602569237720039448) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276696404162) (lf 6493992582353198022670) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 110016824881924623630630956) (lf 3522881)))) (node (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 84672327663636) (lf 745551) (lf 745551)) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 878300893584719896) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 14295802005) (lf 122056528871456) (lf 14295802005) (lf 14295802005)) (lf 9298276040562678857908)) (node (node (lf 981886983818403986) (lf 878300894926897196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954029718) (lf 9371846805035894243374) (lf 104465954029718) (lf 104465954029718)) (lf 123709890978005) (lf 70927023808609)) (node (node (lf 8191210140627843104918) (lf 1035937878545055816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 78074720927756) (lf 8523341855) (lf 8523341855)) (lf 13134604257418382180388) (lf 3162395))) (node (node (node (lf 13490135175) (lf 3539297) (lf 13490135175) (lf 13490135175)) (node (lf 1333096279248805926) (lf 6641602571436743295004) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1679437) (lf 122055723565076) (lf 1679437) (lf 1679437)) (lf 70926084202605)) (node (node (lf 954862087250813074) (lf 878297595318222876) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288719401) (lf 9371720695450234617886) (lf 3288719401) (lf 3288719401)) (node (lf 14430150809) (lf 107763951239216) (lf 14430150809) (lf 14430150809)) (lf 16980599019)) (node (node (lf 51129505521677) (lf 878307492130979886) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 8855464075059188760628) (lf 12953526441) (lf 12953526441)) (lf 69825498701903) (lf 141304359002361)) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268019740704) (lf 87970325725196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1612349146650951718) (lf 3440943))) (node (node (node (lf 13691617421) (lf 3457393) (lf 13691617421) (lf 13691617421)) (node (lf 128655344124076) (lf 9371729701549977747484) (lf 128655344124076) (lf 128655344124076)) (node (lf 5302181903) (lf 96767358402586) (lf 5302181903) (lf 5302181903)) (lf 1007733)) (node (node (lf 18143619768341) (lf 878297595452440606) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 9298239963929923944478) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711753881) (lf 122058944790596) (lf 16711753881) (lf 16711753881)) (lf 141304224719069)) (node (node (lf 720662262378037388) (lf 1008913530995081268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389140539) (lf 9298185939426093072448) (lf 8389140539) (lf 8389140539)) (lf 70925010329693) (lf 141303956250817)) (node (node (lf 1008911880453079192) (lf 1117019164512288870) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 1146892) (lf 581699) (lf 581699)) (lf 1941739) (lf 3391803))) (node (node (node (lf 3288604687) (lf 3391869) (lf 3288604687) (lf 3288604687)) (node (lf 11611185293) (lf 8855301932278463594524) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 96767761055776) (lf 1744981) (lf 1744981)) (lf 8389566565)) (node (node (lf 1253525) (lf 878297596123529256) (lf 1253525) (lf 1253525)) (node (lf 134152768102564) (lf 7379508371979579588652) (lf 134152768102564) (lf 134152768102564)) (node (lf 14967070875) (lf 140752253354076) (lf 14967070875) (lf 14967070875)) (lf 141304358985951)) (node (node (lf 88521357615255) (lf 1135014320964337722) (lf 88521357615255) (lf 88521357615255)) (node (lf 8388976669) (lf 9150593983432754987092) (lf 8388976669) (lf 8388976669)) (lf 15101304993) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 8486367048604578218008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 96766553096206) (lf 56630687948871) (lf 56630687948871)) (lf 110016824881924623227781164) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p27518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x314a644c341079d314e22c802d00ea0ebc147810902d2108420d8cf11c8217ec0cb884f10a221ec43e879f0f8a376c1698c3b046e0aa46444c2786b207ea5ecc55f0a312f5e179820297472e8c5eb8e2303022f4c0988c6297af2e8c71e8e2317ab05a40c681811c812ee60078e1e90af108c20f841b109e215c43d88330f3e1dfc085800100ad2eb670481de974738f422c8bd710a221f43e2802d00e601d414783af1772309c5ea846118a62eb40c88c8b076e020409c82d317b22e8c11b82b3191332340214c538252322a5dcc459005a01cc71e8bd710ae20cc3bf885110fa1f14427887b0f3e2ee470b8bd508c21164016807518a60ac45ec4c538102322a5eacc8901022f525d6cbad18a5385e0ca8e17175b02045d64bb988b200b40398075075e0a3c0b48423083e106c6ed810b0002015c5dc82b117460edc5ec82a905a6118411b8bd50086065c646c0fd063d322e1588c8c97af108420d85fb191602045eb4e49990a02045e94e459c8a06046318135025a391e67587d5187539160918d7300e633ac006813500ba318c721c42d0235376e211841f1bb5390622c84230842107c20d8cf119da318c2fd8461109e33cc43d879f1c6f38dc0864e2f81f20112714c1eb1c51321e1368cf0984f309c0ca8e2f18a604c45dc4c278246309c5dc8e2f027213fc6ba8ba2984f048c09e81490262050c6438c531c42309a71fc85b0fcd38f6136826b17ad1e063f687809c7703e405e4e39892e14b271bc34905621794131800f00e938d60168e33856201d2718c4f308aa05742b9849b0a5938be09e81291759209e43e88269c5b17941318017087938ae6a885189c5309fc10a4e2789e61c0c2b985569c4b0ac42f28b949c47116470e4e21811a1bb270fc5e504c5387601680729c37023427f811a9ae711546b94c8b8842106c645826d0bf5386621782a903da0972153c2a700e9385e0c6819518a51e9642d87a49c2b07ac1314e138e06155a708c033082a102a707c1eb042d383624f80bc9c1715644154e09878a0f2c18f4d359a6a17ea703c237009138163b7862b0ed11f1e41987c69c070f2c3b74e0188a6177c21e4dff830e062c18f4dfd844634626fdc44b0036015c69a85f88ab320cc42b45558ab210cc2aa4df9875a362a6fbc6c10dc937d620c83f69be71adc38b861f0ded37c60598def86760c026f6cbb7026631f26f5c3170626069240ac815084d37a61d383d09bcf13740224db7867e010a441cdb7110537961d3874d07ad378e3f78885910a220a6f0c3470d65377e2788179021537760e983d49bb7021c08547fd90fa1ff26ecc10b1baf34e43bc4dd58f021fb44024dd381fe01123e5c8730f951f7644287dc9ba308b42e44dcf819611d42554dcd8a921c3418d84b69b9719143218d0e9b93040c022485f868e217a6e3c3b10c69366e3498d9a9b8b0cfc1d382e707a1370e33d8d310d52206e6db881a9a7f0c4469f87b49b83051c5d84dbf8d7a1c2240bc881102d36f66d380e89b770cdc6dcc69706011f4618886a90fa236de442886c9b470ccc6d14db59b3e08fa3dcc8610f7136ce19b83d09b63181c3744daf8fe621c643988709b5b1a4c3734dab80ca0a5a6d4c0eb1b4f1dcc43b4da58d7a1b926d1c23f1b431aa46cfc7b910c221d26cec3370601366e30186e483431f24437419d833a0c6c0d04d998d2e1b9a3fbc6bd0dcd1dd63ba87f69b2f040c021479790e61e5a6cac09701cd212e430884a9b271a346c683150d65218e348833d0d651dde3bb88630ccd36466bf87929b1f1f243ca4d8d8b1217223e4c8810f91362e362870c9b131ddc3e883108f6f1fcc43987b6908b22144224d87862234fc3c94d858f2e21cc3f9485f8d161aca3ccc86110bd0cc6198823f01d61ee443087988f37036c18f47738ee61e6a6c1c6c50ce5360607f80489aff221440d4d7d8d7a1c2a6bdc5df172935e62bf8d7781f605640f04b9583d609723c7c85b0f1d1bb627c811a8dd31bb433486e88b6f1a4c375866f0b5d16c634a86ea8b1f0e3c1df83111a7e1fba117c22f0b1e171a1ecc5b10cd616da1eac3d906260f525b1cb63172a1c6c5cb4d75811a046a6b9c15b00b935c634c85ac9adf1d3c1d3870c9adb055c02e4d6b816a01726b4c3c907860c7a258c4b108110a2e1458d6788ae017a6b2c8530fff21ac3ff4d6386320f423eac45502ba017214bc2970f7f0c443df88730fa9102e1f1840a9ac3114402f4d5f850a017a3e0c8610f8135760688d2a8b9708b42e54d5b846616242e34d5980e601d4023804501ae0ebc1a28d2a9aaf0a7c31a4d55866e0f4a6a9c77d1aa3216c4144d4f87ba110c2cb802507dd353640187b390661eca6a5c4ff0879352636985fc9a8f0d141284d4586820f5a6a1c88110c9201e43d88069a8319042fc4d3f910a1f4269ec24b008d34b61d986bd1a591e0e43d87829a7703cc18f4d3990f61e7a69bc7a110fa1e1269ac85710661dfa699c77b0f6321ac3d8483b907a20ea698c475095134be28781b70ad534b62a587430e1934ae116831e9a370eb4362835690831a142f78d1a840f081c00c459f88ea1a141f584ab0b3e206c44288409a5311441fa4d27872206cc1df4d258c5e348e11985cc9a43187411282949a3f08b42e34d1d896e033c2754d1b8b0e166a68cc5870b7927ee191832d13f5) (q (ReplayFast.packedGroup 6 0x215443d885b0f3e1f9c4148389070a146c28c82f3069211fc2ae8565182e1c0c2ab8555087613fc2598bf119da0aac157831f0362042c0428ddb020e02fc5f74ced8c76098c675c1ef03da1722566c123025204e40a08c651c3630f23e1c26d00d2019c22e845f08b2108c210841f0836323c5f98c970da617ec427887b0f3e1f0c0b4819518aa04d471b4857801a01ca3e1c06708b2117c5f9845d0f86325a0ccc06708b633b4034806708be066442b80811739215e033806908be066422e8e4b1c911f0e158807683331164210841b192a323c5f9826d0da617ec016807302d2065442b406980ce117c22d84590842106c6758455033201a46838d03181e3244367826d0bf6213c43d879f1c3a05a43e18123025204e46338c3f09f2023424d811f0a660304500c6971bed1f0e22a845b1ca501a62b880688f172b340d58a00833315f4034415d82522eba034c06708ba117c22d82b708b2108420d819907aa33ac22a878b181e30546098bf3182e13cc13683b70d9e17ec427885510f6216c3cf87e700d205a40ae8123025204e4298852d17e22fbc34a808d0dca1b0408f415d88b6117c60784f308ba305422a8459070a0d240ae8e3b17e1057622d845f181e13cc22e8c1508aa11646ed8bef0bca0574462843c80d313cc22a85570f860e1409185310a5a1a5403447c388aa0d242f28e2d087a18ac4c7478b99d6115415b83d508b61164210841b0f16341c6818c910d9e0ee413685fb109e215443d885b0f3e1f9c70e81691c9e048c09481390f86319c61f84f9011a14b408f86951bed393e22d845d1a0a1164211841f070a0e241798e4f09f2319c6ed810b187e02140ae80c10a422a02727c34908aa395a71dc1551502231408f852d087a024c34a8e3a8f171e2c7134e3184ca099c7128cb28fcb0e140868d390fc9389e22e8e4b1a1d1e2e2798ceb08b2108420d826d0f16318c2fd884f10aa21ec42d879f0fce38740b481951c4e1f5472a4e27876e115422c838506921f5472b8c8788ba31b46ed8c4498c7117422c86cf1c6a344a3c5c26d19d6117422c84210836326464b86cf0bf6213c43d879f0f1605a40ca8c550faa393a3c5c4f308aa155c03b80730c5a321a0ccc06708ba117c22d82b708b21e2c6818c131a1e32542798e27033206540408be108aa318c36c83571cad1e2e033845d08be116c22c8421083609b43c585fb109e215443d885b0f3e1f9c67584551ca2303c60a8bf309e6389c1db81691c622fbc09c8ddb070a2fc41a48155023e14c400a80930dbe391a728c4550836108413685fb109e21ec3cf845b08b239446488e5d0dbe1b6472d8123025204e46338c3f09f214b4605c495181619ca72dc45508b2396a729c7d51ca630fa72ec45b1922115422c87c31cb71f5461f8e1d02d2394e02e8ddb02aa319a728c4550836108413685fb10aa216c3f3884f10f61e7c22e845909e639441db8e531c4e06547188e55070a39661a48e57856238b272ac1290272307a729c4590faa311470e813902d206546ed8c6c9ca3117422c8c971c4e05a40ca8c551c62393e614812d1bb5392e22c8e3490af2eec62a813110ad39260408be28f17019c22e845f08b611643658ceb08aa1e2c6078c1509e6392a3c5cceb0d96019c22e845b08b21e2c71a8d048f87048c094853109f2319a3c5c45504da117415b84590842106c2798c630a6214ac64b812302ba055423f83b7188a31b4043802d1c3a21440b4805f051e376c3cf887b109e1f0c3c585f905a608dc021827f01ba32d40fb80a6995732ac5f14e45973a02045f94ced97ba02046484ceb97be02046494cab8102325a643c0110879318e71381991c8921ae18d83ce8f1b21ac3c646a78d4e21c441c4c3b8f3e21ec3fd481f90e6207a605c3e70bce10f22b9c5e90bce19ca033c0670d9611646438cf119d609b43678ced19ea115422c84f30ae614ac298847f0246056c0ae8155190a30ec63183b7010e302c0168e1d10a205a402f828f1bb61e7c43d87c30f160b4c11b804304fe037465582f7014d302e2b984f308b2302c2328cf31c4e1c0c72485509c9b00b402347ad8fda1eb2725ce270e0614c4295855102aa392606b819b074a12f43b44e479c7610f2722c4f30ae61c0c295855108ee12f424c8769079e0c5471d843d07ce1724158863a9c77178c2f0867299d733c43698cea990f11646438ced8f8a33b42318e351815321e7248bd318a71164561c18d1c391f16679846119d901a62798e271b4a155a033ce4518a6321c3e28421083633c460585fb00ce11940348463109e21546798ced10f6216c3cf88291ae633ac71d8c63029a016c27f814d030a1164709811d0dd209545614e3b8846107c20d81351bb6042c28d8c3b010a11fc0ab8e3a9c8b1f145e9cbd300fa302a721c4ff023939060f782629c2715ec7094e3d820209340254e178d161baa030c27f00c132361f3867298a71f14642807f18152f5613f8b94974707ac10a47c5974611643e28e45190a04e40a08e468f8b2e8c64387c518a62f5422c8073001a318c645c14d1c860172629c7c5190e04247118169031a39023e2c4590f8a214601680748f8b388c6298c85076e321c1d7806d051e108420d8cf118c617ec0ca819110a233b443e84610f8a33cc16982b3046e0c7c083804298a7388c6438c85076e) (ReplayFast.packedGroup 6 0x38c60c08e309d53115c753c28300bd3a662208e989d4b11ac03a4e3388e238ca751c41900893a860c38e9f90d2010a74ec4530dc2183274dc1031ce93a6624383ec9d2f0ce418043f98b520fe274ac76f0eda3a4e35e87109d230eb436287109d1f1cfc3734e8d885210d43084e8b80e600d418f4e898bb2193c3084e87853a350a742c493093a19ca741c4ed0a2d34ee0808d3a9d030ea41ab4e7f889e169430a869507f1398624f8e609cfb1a543734e7b85b6097273cc28500b539de23c80949ceb105401980449c6b11c471a4e73810e04bc08546c78d8e2eaa738c0d101aa0062737c31904a139b634c84a29cd7111c36686450bfd39a600680449ccf09ec3164d4b88da352a732c3f507e6398e34c85ae9cc310641f94e5f8042080c054859308fe0fe272ec73b0a31396e214805c9cb3040c0254e578ee603aa72ac8570085394e13f805a9ca309ec02d4e4f88a20172725c27b1ac1390614f82ee9c730f340ef4e31829635d2713c4ef0219384e20c804a9bf7051400d805690f7052c43d47f989fe1fe26fac48707e137ce34685890b5d03ce07988689bbf09e410b4ddb8066105402340099a7213bc08580090fad043e2778087021d356612582f099eb092c0214b0787822c1a629c10103c12206278883290ff11a4204487d88e2387243dc08d017921a6123824f063d219e235803900e5218601983e318a5210e0168d58907b01346fd4833803633d23fcc46d1c2512c60288dde88cf119c25843ed87ba0fb21f8c3dd07e10fbe1ee83ee880b0f7c202410f80a2043a086c0510219100e1ef840282170144085406b809e01aa200c3df0801015e02680568fdb052c718419988e206623f1c7f90fc51ef63fc87bc8f3b1fe43ce47eb8fda1faa3d4c7ed0f511e463f687908f0f1fb43c3480b90fa202a3d7c87d0f5d208641e8820905f2184421478990c21e221c2c8810709204e440887e8fbf22043ef47e990661fa23ebc87b0fad002e43d800a902321ec417466790d2199a407c8670ccd109e4088426901b203c213480b901a109a3ecc813084d1f5e405842686231f6418847d38fae0c423b8c7d30621002e3b8800a9bb30f846fa4dc5873a37ca6bdc74d1b89103e1f1840e93f70cbc4fd447d87ca11f21f9c3e107e510361f1840c88130f8c204459187ce16421fcc3e107f10fde1f083f6856711c4159485f8ea2217a6a1c2811af534a61f08d289a270a7403a4cf5809a04ac0438dd900ad09660098259023d33ce13c8b9499e300cc07c8c63882e011262ac2150d363672226c57f089904a627b812898a707ac00c4b61849e091c0c1817f063d11362268e3896ab0a8418f42a788e20a9a58ec10303c1125e22683e1092e376a3e2c0f90f892c1e1e38857805e00c418f47c5817a0034021462f9aca17e2316c5e5053e09722a6c6d30a3113d618886671a861f4a159c037056601d222cc6930dd5108619b834101750ffe19c80ba8337064418f405980b2392c033412989ea19ca033c7c508b61174682405998a6019c22c8c5519ea0164091813d025204e40a088571c9e307c3ea8e4080b3019c62a8cf108ba344c31e845918c6066422e8d13084233d41db82b707aa11640cd86e9160e2a044c982c501022c74727862f0c5a01645b0843d07fe15345aa419b99ea0edc22c84f31c3a05a40ca819b08aa33ca631c06718aa318c6784cf38102393a631cc631c4d315622c80670c7a39440338cf308ba342a0aecc55027a057262acbbb026231523edc3110ff21f6a728c7030331385e3b58e170ed9390667d864519fd1e8643e87a083330ac40cc4e2584fe38926e5c5e71c81066e21084591b9619140cd8c6a9b9711640cd8c6e9a27372c6894e4f97c219145f24cf5992a191464c4cf199e2191467a4cf399e21904679485789fe065442b4e3b87ca10f21fac3e107e9216e4c489950e3e2642414c82910b62002638c33f03c1215e42b811a976731c45f38135176531c6098814918e138c60c08e2099cf1b4c2fd4c4f989e121c6734c87855a0c7a605c0bf02c92ef60168042976314c429686c10d2a302a5d5c3ab06ad2b36566813d025205045d84acd959a052409a8baa959b2ef40988c56958713f4263855090e719bc2f185c90c7521962b28518833739640cd40698bd219ca033c06700d2117c60848498206077a3f3c15701f607623f2c27f0f8707ac130441f90e62122034c06900ce116471a841e8f3f07740ec842386820f42210c26d1c61107e22e845b08b22b0c682441b88ee19ca1c2c8650ccd01a6033806908b6117c607845d1c9634120cdc423083e1f92034c06700d2117c7138c128333179431b4069833201a4033845d08be108420f841b04da1f0c1db8acd190e303460a86d3028217ec427885510f6216c3cf87e710520e241c2851b0a320bcc23f8565182e1c0c0cd8ced17de121c6028e3787c211446edc41907e533b60a8808d0181066e1a4845d08be30540b484590846107c5f8810b1bb602145f785e5017e33b406683af0335321e5668195190e38b6094814118c9321e566819502d2116471a83b704da11742118421083e106c67e8c6d0da617ec427885510f6216c3cf87e71052321c08583890a3602141798e2388fe386e07f80be959b0edc136845d08be11642118421083e106c5668e23181a305436985fb109e))) (q (q (ReplayFast.packedGroup 6 0x154e25985529e6f0a7c79b50018a7a123a7ffc0a10a1e2cca05bc69d016e37ba7fec2250c3a34627fdc6791ff30ccc3524ff7866a3e327fac3330d553fce24d83009fa70e647e94ff18192039a77bc67d1ded3fbe33b86a49fdb0cdc7f5c69705fd3fa6059815e9fcf1ce47b74fe58496085a7f1c3b10e1d3f8638d8fdf8d6e1be277bcdaf1ded3f763b98f3a9fb70cb44478775077d36166c280e49fb33d7c0214d339a6608027ebc6bb0df13f5619c869b04220c0a7e9c6bb0a821be27e8c3a507a51ede19587b704713f3e19e83009f9b0cf434882fe9f971a7405c8d9c9f93112c02b480d8ffe20326f4c3430e9237a2645c181029a322c02e800d085201ca7e3c707031e155a69bc179096234dc7ba473d87721b4439e4fc5887218ea5d8cbb1023d3f0e13f805e9f830cec17e425b86a2096a7dfc43900313ef6138805696ab09ec5aa4fbb8d2237c27dcc03308153ede06e855d03bd3ed60c181d69f6713340254fb1812205fc08d4faf86720bf27d6c08b01de02fa7d5c32905f13ea636985d11a691f6e1cb87da8f870a043e14b5580be10a45aa4fa78282158427684470a993e960168fa390a23d8e7808f629f4307ac12d45f5900615642fa4f9f89e63802791c3271e45123e0658d3081db1434340848e81cb03b418480e49f3b11441f94f9b90f21aa27ccc0ff09d53e5e00980be9de3368411c49f9877627e2599c475091929ee1d38f9293fb3bc417c49f9877232024f8ca7b13e2027404d8b3293e327c44fc80a113f913d62c384f49f2b00e423584089f270d041e9425784ae10f20d0c1a105f13e46170857f03c1100622f840094f727c4531809f14f53e3e04384b09f1b19ec3524c1b8a960ecc3874bfd97fa30242cb8c1a9baf375c02b4bcb994e2f2a7c5c53d1dad17fe0658dc28bef346c31d441d8bee10742ff42af90ae0062155c2ab055e0c7a7c4c5ad050216ca7c3c6ad0edd3c9e79380ea9f0b01f46084f8381a600627c0cf211e66077a7bfcbe1199601f46094ca784d609c46534f7d84ce2f1a7bdc1ed04a12fae0688018978b2f142cb8bea9ef30ebc1d58e1e9eef14ec6984f758052117c0354f7380fa30127b8ccdf02f230127b7c67d1ded3db6438885c9ed7215c0244f69826613bc0854b1d879a2c7229ac029080514be297842d0a69035606a80cd00893d9e3608f209ecb011402382291a8d3d8e022804704523b927b0c4551ddd34d62258d3500ad3d7e0c7818910d13d760a786ec880300a42004f5b85ba0972421c4151085043e08780a906ca146a7acc6d30a3539ce2778e729eaf20a428d47eb8fd620b27aac7a910593d4e3bc80569ea30a740384f4f81f20f041e38ebd10ae022c74f4f4d830238727a5c045008e03344344e5b9cb6214279ec32b1e793d261e6858316390a2622b82889e8f00b41534f45844608f27a1c8630429185e33c86a28c1f183c21786169adf1af42a48d6e9e8308a41284f3f81d615b43ce883e9e7b08fc3dbc7b7077d3cee06381ad01d53ce61ce86f69e6f17946794f358cfa1aa2799c3a106ad3cc60e983d29d4b00e47524f2f8d6e1bda796c033081213140224f2b8e820ec43158d7c9e5319ec0738f279b4e1a92792c6970d820d5c18983a91a860bfa791c09f01cd3c860898baa9e3f1af43864bd989da2f6278ec6c104c13c6e1d987109e2b053478a45fb8fae213c2fd4ef18f721f326bacef11ae93c660a784f90a593c5e21d852c8923124424c85dc9e2b06140ec4ebf829606146ba46bf8c2e184435f8ebe9e2706140ee4e4787c6391a782c69b1e093c4622b805c9dd309a47744f0f81fe2ef2774c5d10fb23ba26a6cd4d03fd02be00c80af04352d5613d8f0e832f2d540cb80729e1f0a7402f8075085e003c12e47d98ab21f62786c0250b2e0fc2785c4111e13003c0224f0782a20172782c21305fd3c0e0a88e4e9e0338741d788509c8f11a47234eff82c2017277ec417108711ac019884288cf00cc1f1841708cd3bee22a815500b93be622084871d3220a43f14ef786521a9277ac44307d93b6e0438eda9de71b141d6870a9de30eac08f4e9980463a622d2c46f032a3872144c28900bd16862d085a50ce5109e6a884269ddf09ec02f4eed88260fca775c4511abd3ba62cb8d408ae315c42954d418ba23502773c02d1a253b9608380f7063d3b8e32986129dc311843eb48438812210c2054b5580e62d5403a4ec19d82015a3c8c79110593b7e0f58281042d3b760168cf4990f0aa46434b55875e2d52741c02d1a791f8e2b08e828417082c00c46678fc6199a76dc16f09e2042a76cc57d0a55066e0c9819a9daf11d4254848d102e207276ac44f093e0fca3dacd890f6a08fa769c087014912be046849b01fe02f223ec4af08f93b462e8861d0bf1377e0f58dde8943114c37184a10a653b3e12e826104520ea415a483382f220ca766c33f04a13b2e05d869d01793b263608baa9d8f06342378e1c9d8b11c41598dff1c393b0e24d80c29d8337541f745dd8bba3afe2ed86729d67114c7594ebd817602f434e82fe9d77021c09584b09d7307bc2d94eb7842a085c2d383009d6b194c3734bd788fe0fac5eb80c29d67184430a86e10cb53ac62818355023d3abe22785a907e93ab627b84f906ad3aae2ef827d04b938ee36d86728a03140433941298dc61b6c0948e3b0ce5) (ReplayFast.packedGroup 6 0x38666208c69110234026b2c561201521ce01690351d8900d601a8cc883b7053c8284091890e13b47ac40858afe126c297406d81f615fc0ac852f03b63fb40614051829e13e4823403590e60214684887300a238d401a8d091c6a21f432c805104de014c1f483d9101a01b201acec700ce09bc081802d088a007c1ee9035008609146ff8e1d00e210c40f58c87055a006401a80911a02342c2e88c4118d240f40958f5290fb1904685487399260204028480d8b2e32c22f4c4b709c10bee27c812085671a4c2da425381fe126c275424d8bd209720c6c337063d021620b8dc880db0a3458a40519c32428c028405988c240f2028c05100da34242218e1917be322c6b98c5f18ca02146368d65183e35b407d81570fce10a484e81d70b06425403b405180a238645ef806d10ce342422183dd1ae602140c6824d09de094c02c81350da609b42fd8cb51a9e20046a8851b0a32121c2ae87e71889094e22183dd194a33346618d4f21161fea126ccad19fa0bec662418d849a2f7a042c87d00db342470c8bdf030201b462f8181088635cc632808518da1744320907718b635948508c1e810b06046b98c65030e062c23882b31a76389462d8d4f0b2e09a440185591cd631bc15885e51c66160c7048ea5001e07841318f211a3621ca036ce19031a05a4684844317be0f746b98e35214e30ec855806d198e32946668461101901b62778169187601440c6844307ba3ba46b68157085210ac02d8265026a1b4c428806d04a60064042810b0f461ffc6a78caf215232d2774c443187e30c462284611dd142ae2778051031a110c1ee86d3214230d461f8c4504da42a623085faa14f014422183dd198a33dc67e84f10ba219042309077102a32b43d490a7214230f2853c087025a042a852c02d00e1359632085d11d3235946734f55a1363d547394e0b9c161072851c4111b91203602884f10ba22032850c1571ca5427e0ab81e0a13b01cc00680bb066e075a84dc4ef090e04bc28b4bad8b062eb284cc26d0da61072406c80d1a9d35f63a28d7ca12f02dc18086970a5d40d60809034a12b0e8c1e850939fd6030a848c44307de423e6b285fca11b0ee464c508b8ba211743eb480b8ba2117440550898ec60f52843c57d0a61421613686d30bf5420e1d3870e8fd71fac1c4507d82a2016a809c16f09e2151a707c27f1c1d3c064258874908f0e144238dfc9c3333248098d0917be38d483e824d805a09fc0f5805f1c3210a42158f011c3a214400c80d1049941f66858cb105f717443209076849b0c7c126907d008503f607e82faa10307a410c507f9006156420e4c778b2e31da126c229049a0c7a83ec33b1c5141ee0488018a0f3367c3525077804a165c134862ea0eb136c26a852aa0e738d432c5071841a3eba837cee5008541b6077808b017941ae1268245063d41a6066831e85f70bec05d50678032022c643506583d6045603a8431086a11bc00c826300e2034408a50638ba218ba830c54f0ed1416e126905a99cf09b467345fb8ba219042fd505f800e02a2774c3dd1dd1417622a8fc2a0b70bec10a50598ab217f282ac13b20a9415e04681510179415624387e2a0a313e408e503d80a240f2809c41120a210a4218846f17be3934809802d008a017c1a2827f1eca0944038831d063207b40cf81110031414e1d283cea0a310447d24115875604540cf504f827a050c614504d827a0524647502f82ce40bc0b1504b9aa6015a824c42d0876184a823c1810239375602b8dd507d90a8e151818b00e130ee74c8c3b1ce52ef607c8bbca08b3a646ea8dfaa087177c13e8610985b152c2a784e497d7022c07880da881f32740a28c2c8543093c75282a30542219c23583e31e8e00b4814840f045e2faa820c13f0fc540fe229860d087614aa81ec4f10fad40ee27784ed18cd065e237802d032d40e6278816f021940de2ef829d04bd40d612680428a03140c2805033805a38ba740c2611d020972818c017042940be0468120806b0c7c7458035011610c400c502d8d360bfa815c6690cde16ca745cdff1d1540a606b831e9d73177c13087c31d712fae0168beb10d1409e34985b29a9b00946a64fa984ee3ea2004c05100113ffe3448ffe906713c44194f29866a3ca2796c4171e593f1e2bd8fc6a04b19e43544f31866e3cc27f0c3471e8137d60118df48c730e9431c4fd787263f8229ac45f0a693eae1cc8fd69e6b19f47d54f0d88863c3227dc3291e6911f627d847c9bf711246fd47f9830a1fe2317c4430c5e0fba3e1c5df0f85408e34b8df0a0431a346f0501f960e0782257c153095d407627c814f0a61406e1d182b48a8b13b42a250198296060c80283a103b5405e34d85ac9f6b38bc07c814b01e62c1c7da487b81f221ea6e3cdc70c61347e0c183c103b916262c48d1e8aeb15d42964d81882e3602710c1531c41405620a83f48ae313cc2b84ef982763be2079d015008a03cc0235015806200bc69d8869009537260168dc8a02700b402e8e5b08523d8a808c1611c9d403e2198072a01b02b400c500b89da1462646c3e519193b6e0928edaa013179412f4ed3824a3b4a803c54b0e193afe27f8ebe889b13e40a7844c8d8f177c12e43f9889e0fe208bc1170d8d35366a683ee9dc313b4770463983923e4a319c639086a18ca802c08d0231400e2d9844f0b5d)) (q (ReplayFast.packedGroup 6 0x12c06e80ab01460fac242c007040110062e8883c87df159467b4383827e30f2124c4111cb2091c127802d0491096e0908164849337fc7a841e3892a023c05e413380663602080c24b03d631547d440a5853602661248243063d022e14d825a804f022c0d2400b8266002c68f8c111e9e3d6404c8133004d026600581331a3e04cc0058f590ca630442228f4f00aa33e46208d0d1d32121c4008d51090a180413886d117b232c428e851b1a0233cc2ae84ef05be0a6c14c8c691a7606140ef40299d3220046a8878f090e30ec043909b02d23edc052400b9eb204cc0058099088a007c014901e8133007c2228f590016407c2c983ef10061fa402a826508a609c4658824b1ab20ed41c1402784ca09c42008cb10202092c0f58eb6801730447ac8133088a007c013800b0053164c768400b98823d3c2298445003e0f7402685df04fa3ea430a8cb11d8a1b8c36d82f700ae0c1457f87790ef628fc3ff8103082e053c1f689f719de3a0404c802903c6002a013cf59182204cc222801f090a164c30083ef0ff61e0c132864f1a1611947a782711962092c67981eb051e0b7c14c829b1d6e34ec81a802700d605a42bf81de890b3ea465d440184ca09c4658824b0b150abe03d8c28826730447a7801f088a0abc7ac8c110266164c1f788050f02015c09180f907de200c3d987c5046e092c65882031a9a0bcc0f1827d01761b1c045829b10d104ce7a78445003e03e47da8cf9090a33c46778fb519f2203c222801f08fe100443d8d0b18d204cc02b8779100e14d42dc90430852355a78ecf1d1d013ed680f880f8c9e203c7a7c07b1925203e222801f1a1603e48408cf919e233bc200848587da20143c08057024604cc7a78c6903c221ec2668fb488031194222801f07ba013423f8481090a21ec63484ef0266015c3bc8783100e1f5c29a84010baa175c310880f1eea20840bc848ea10305647a78d78a0ff1af483bc68b0dcd15d627981590ae9418e222801f209705248258bd8a08f1e740734bd98da22f6280fc45320853ece0b78bf09eb3402c6844f4f81f23d647a74f5383da098a1c1c7c30bbe07ac1a48613042a1b2c1798382855f099465d82af1a8607ac14c829b20b60c7c0778f52997709c465842af84e2402c1f482af19751f1607c8043203e03e47d987c4a07b03bc72a458b80862c1c17842af84f2092c7d481eb042a416c34d85ad07ce19bc2c58e8104ba023414d82aea01707fc222801f04ee324c09e80570ef61ffc1f785931f5220327e3c07b18213e467e680be9aaf17946ab4ef1910a1be2720c6cf07760e220ffc1ff005a39040388187054621a40168d969cbb05240988c649c830a740ff4b5d84462cfe1998ef08c5f165c84845f98b2e17e220ec4630fad07fe59f8f3703fd1016431821883ff10146868e41046e20342f583e907b22cfc13b862f0822101400f8445020632c420e885310b21ec43ff878103fe080c786805703c60bdc091814917ae30f47c8862c883b1b3c11b85eb083a17f42128e5d00ae1dfc3be87b31aa207fc10181e305ee18b462082e11af22d7272ec1311d8a3ed46344e418c5e2d7e2088e5896bb343467c86e91cba2d7a59fc62f185a342c72084050c5e09dc20885eb003e11141f485d1101a040c32a83d91f8e012c2fc82e1049e21645ae878100ae0dbc1bb8b3f1fd62e4a720c277080a17ac1f4865507b220347208b149f8f18fc6864def8d3637ba206c03308193906686863f1a1518be720840504ee3cdc31785931f5307ac13c8fe49eb32c1c67a4f53849607ac82d829b1ca93ba60ac80849c8339047744ef58292312a774c277101a007c2228ed187de20143c080571d8b050c6204e41880a007c2228277101a0fbc402878100ae048c72081491e9e35e467f4e41803e111413b880d07de20143c080571c82048c7a74e41880a3b4400f844504ee20341f788050f02015c65881230d9e04c407c8ec518ba31a40eb8f790c7a05fc7204ed184ee2034317cd0d003e18bc6854ec5801e004c07c8043049e3af26bbc0fb02b2126c84980849a6b09e41304c338c7e17446194cb982b21f1262ec59720fe353a619c6cf028634d2317c63f20c5138e0a18056880b18bc20282750822040c025824b196110163178c1102060f342088c2d003e11140258237048e093c2c181e11c72048c02b877f0ef21dec2ac87b30f06201c3ff8c3302d2104400f8445101a0fc423f84e3094a32c467781ff2052117c0148f75080a078c7bc8ed11a1530ce11b801f088a119c6788c330b2e080c17b8c40986730cc65c883316c23172616c411163b092c72c462f963a18f43288c2d04ee0f3400f8445101a0fbc3178803100a17442ac8781083a015c369814319fa3d4c6224c2d963a194431e8c1104ee30b46854d1f99f241146204c2d803e17443178593088a092c1e68ec519f216046bb8d1f188231a40a1883300ae34d4680877b0d9613cc3ff812b1dea10a423f8fc70206395471c86b1185a1da258ecee9163a09d46584b1d8b06007c222880d07de20143c0805702462c72720c8691c813d4e2c08d769dd30f3413c8d589a3f092c6bb814f03c2347c0808d3b212e4202280c50102413b160a48fa89cd70a9438286329c4b165c2fe48658d9a2192095c01f0a5614c423f81231ba901a61318dcb00d1016609580591ea5) (ReplayFast.packedGroup 6 0x57a0c8c1911b822e8409a8ba69b8304b46e041918286064204ac3010cda0252860ca6f14ea1c7c53c4a47954229c41b48a46a17f10e485ec01704c542ee2898511135500de0f68037022918be0a082730da618ba50fca1f1fcb03fc7e04a91907a19dc5484d9f907a2a466cf86a2943f0e84081833b079e07ac13c80ff1fc9287650e8a1f1522150c54d4a1f8a8214f45494a1d943e287429d8a28a1731b0479950b7997a3dcc5e650b5997a190467250b3806e01c25e7c44708962f3a858c4c9081612da7f2c33b06021a6c7f250ad845642b2709c1031c2540de1a3825087ff012c73483ff206d318e081803318c515d624d8574805311040145009853e4022792c6c11e4a1b92857c20d1dcd42b61138018a15719e435250a984fe1f94217805e8d871b0c3844f99893e3e62242c4850151429e00f81491d811efe11482b485271a7410d412f8f7e0a4a014c12f00513d7e370852e9e2f39647af810303be2c1c0224a07885e3c5a101c5270dd107f62ef825e8007080c00181fc93eb27d40d881ab140d27d656a81bb13e9328659e835916b131de63b8ca09c570cd47f8462f8886353c3178801084a38aa317c0250c5d2cb6334866f0b692b7e596806515bd1e2e3c581af037227d27b6cf6d0d49426e30d909aa13f187c7b68f6ea13b187c84dc6f70c9221763cc888a8cc31874324885d083e21c42de86610d49389e0fb8cb0984f389c0038c26a12f08cc2e4509390c613aa836ce41093605642bf906d03c612dc43184e4a1230e941e8508b88e23e92843c04b008e00c47725067883e21727b6cf6d0c913f8616a8fe09fe7088415f823e9dcf0ce47f54e9384523b9a5ccc33d1fe52c4e1d88e92961f08347e64b0d8e8e3d4255fc7f30f2e2af6072809706012aee55d8b0d157a150c5894abb961e2aec29d8abe961f14f42a08b0e96c72da45b18b9916cd162601984151cea011c25f85890819419620a803300913d562208f5498a7160c6294b698dde2da21f8c44507e116e61f085b8a0ab110484d406d893601b2821c1c520a5410622490409aeb02346ba45db8d12176a69ac1eb1a692fae0178bea9beb11046fa4bd7804a2f5a807c4c50ab538c60168181201e38c281fc0fb213d40e620b8dd2a06f012c7348ebd041a02ea629c3cb18a5407e1ef908a9f7b055c7284fb782ae39e27cdc4711f353ed62e887d91a8132ee1fa859307e617f423f8cba9f3f10d430645a38b463a127cdce330bca0ac40078011087a01dc08b8e1e9ebb07ac78e4029804600a27acc149100d04060808d589ea318ac1d8870a801b00340234ca784ee329a7a5c3a3075e077a7a0cb9916c62e6e5cc8b9a96d32da45b18b991e812da638e87250e2e2da27a3c3af05692e6e3988b9a97331cdc3908b989e831c7438a8b6497331cb45cc4ee7875e40a276ec2db067e4252674c3eb19d10fc600f83f100ad3b4616e8f409d8b110482a4ec389f2054c2964d798dc2421a042cd7902b239047f680848b5f0fd41f986990b5d3ade236863b0c6a1c0c32e4ea1a05618322f3c5df0b5f179c2d74ce78ba2111c3208ce69d0706147ae4e63a02a398c7764e7783d6419a5d4c0590015211e06387db1f35176e193809f05f116462c388468223176c2c840b181a204440588e76881f01d41d78072827f04fc2078bbe827f04fc5f48137189504fe09d813f1751034e23d80d3012900e601c846b081539060ac80fb1d85375e2288d6c9b03115c6b64d4d80b200d2699c4511a0f053402e4cf18c1616d265dc4250a35315624f8f9c840300841004a818242046427c816694d72a041b28a6a98773aa401a4c21817a0cec0604b558892111466e4aff8d3619ca43dccff0ac2341a402c4431009185e36086e68a6b111429a447d8676425a1f8c3f10ef5024e049847c892315f43708453207e1244306458b90e2185a278c16f1db613c42c548698226058a41ec33304711e8617b8e40853b1a5c182405980b23b740818059005a0a7483242a388323722093c41907e9016602c802d024e0a8c150424988de3e7a093c059005a0a7408a81ef0832092202ccf47024e016467242499dce10a414e83f507e60924731405980b200b43d0880f8832374a403c01d1f7920162258bcc8f8b05a444042a1883203ca02ccb5500b2049c6708d09053a1064124419b8832065a02cc7a100b209940168ee7053a10d4038825f0756066a02cc0591961066e20c8f4a832f3b9402240598f421f1412781970542091c2e8802d17be33bc6208d01003a112c1ef805918d2066c7a847c5805a106402347a1824e338236dc91f03ee24b2051c02102720bdc051420185ee0802300c14305ee34cc02b412796aa049a2dcc3e7085610e430990270c21162e3d088310a8d0fc63ff83f0824f049c5ef453588822f6a28ecfc10095049e0938103005a0a8c14e8ea100e1125608185831c71064609881491841049e14e8ee7086a049c6798cba824f3b9c14e802d00e211bc0c88495049e091c8058445003e34246498d0104fa40dc0cd8c690692049c6eb9038892b0a7401680710322402c684827d206e3aac1d581ed20dd0926016807104fa40dc1d58f4a83230a7401684111ba631041248c93026e00b403a846f1a0210447418cb100e2111400f827105ee015c3bf87790ef61ecc69c878d1db631a40c9819110d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc08c800d007e0184509809501db19e43428a8a812b02dc50f8fa9218a06341c583a50232003401f8061007a13fc86c833b1e0a162c5098a2b012a217405b80ed02d605dc0b88a2482ef02dc0bb8a6d14462a320bbc17114ea2aac7e9850d111a20ec0d8856a82e31a8c2b8886d14ee22147ef416b955a2a3c53c8aaf145228ec35183330a1a1ae4110886d10ee1f746c4883b0ad605ac1a740ed816e14bc5138a1d0992082411080ed0a822ab454786a3066614344368d8902e205dc62b40ed816e286c5128a190a1a1a8c1f5887510de20bc40b80ed0916025c3328fc103e21672104ca3b0a82284204ac0b7143e3ea4862818d07160e9408c800d007e018401e84ff21b20cec782858b142628ac04a83c501f6335c7e08301041208343368407145a0fe416282bf146d101e15f8a2e87f3287420384c9057e0fe45188ce9146528b615f8a3b0ae228e2203c537143a12dc1f18407003128ae19d8a87152e1a1435188750f72217451a83331fe5288e5458a2b146528565578a27153215c45554a1386761a44563458b94a628545288a5f14ba296452b86850a821c647ef85711112296c40f90010996295227fc33b007a3c14006803f00c204640c683a5071643648628fa9143e02dc0ea908907aa1c4c3b084ff0b16294c50a8a5f14b629643428a13145a3fe443688851fbe150c2628a548b170cec05b838b1e0a13fc2c58aa315122a7454f8dc50bd211f22c5c33b07163c1427f867f0b162a945398a23155228ac42e8a3694571ae411083331ff221b43ee88851b123f7c0bb834e8b170cec1c58f0509fe19fc1c5858b155a28a45098a3b04420ccc7fc886d1b12032c2628a9294270cec42ec20d04a1162e2f6861f1b8a222c3cc82c50c8d13fe53b8aaf14ba2a845538aab0d76187c37b858b111100f6006803f00c204640c683a521b243147d48a1f148e164c55b803d09fe075484483d50c1e1c4c42e8a4d154e17bc509485d90ba17cc509cfa1179521765278a490c3e37142f6885d0c8d13fe05b8a430d0a14bc27f8a2b0a1a28f45098a4f148215042b88ac9149528f62f981fd199d28ae53b8aaf144e15c45648aaa807b287c86c8119001a00fc0308ab7057600f22b8c71f21a500f652380b7143e0464006803f00c23ea486290d914861a1455b818d074a0e2c509803d158215c45229089058a29222b8ca4d149e1c542a08570807b3f3419d8691060222f451e82bf1456081401e900c95933e847e64a47801a00fc0308119143e291c19d869b158f03fc1804ac194ea2aac1b48a4a956f294452e8369147917a633d8681155515c65268a4f14963f7c23ec8830d4501860e78fe8807f003404a8fa9016e11f422a8061039e408c6f880b307aa19b43488fc10afa15c476c8437007e0064104805e85730ae4867403f806600fc2f4406188fa11543ea8060956b0ccc7c6447d9f5211f408183d494df1cac38c8aac944f2a645138541155d19ae01a8ab089ff29bc86b8a9888fb0034704847d21b23ea472d8ab080c301847e0447d81660582006c18d074a0e2c86c90c51f52287c05b847d085e10ec08e8121039e408c05983d51f823b64861866b001a136c27f447d831a0e9486c8a1f08fa10b4559d0e102412ac66648a919822167e03f8c9288fb06341d2838b21b243147d48a1f0b3e11f2335c20d00bd167e0598fc103e237c434d80b71bb21a4433581cf07aa13fc262876309b615f4861805f041a00340238e4d024200cc21985c90c6e3324548859f057e0b3c5958b21164638b4597459f95622ba45778aeb15ca2b9c57680cb10fa0ff42cf4ab1858a019457c8af115ea0fac6044a9195222acc1628ab095230afc1678ac089ff02cc7e081f10e2637c434d86910cd619d43369023016e1d9486f90c30516017c10684ff082e132432c85c90aaa186455a8a91158e2b4c5718ab715a22b7456c8ac908ea1ae42c84a91971e2c9c5c88af71716089415f8a90958f06c46478c910a7a2e1c3698c94956b2b1c444881f10e2107c56b86a3156a2d245c1848f16fd2ad655a8dfd15b52d260d88541193d2b1e79786f70df61aec5638b4b0a7a2d2256bcad711123cbc37b86bb169d2b5e438881f0d462e145c08b8920022b5a27fc4e1001a011c090803309fe347286fc4f90a5542260ea9088a1a71a8c4418faa88fb436450f818d074a401470a8fc0823306341d28a1f024604640ea847d200a047421684f900ba04fa23ecfa9023207541ea857d023207545d0411981fe048c0c683a521b2287c23e90df0246434c08c811d087643860098262a1bf0174216811d18cb437461e812d18c943760a38135183d436e214842d0aad43661d1818c815b07241d2819e812b0cec0568094a1af0da45224a9b8e2a2a6a7dfc29903da3efc1314fa981fe3ea286ac41f0b793ea619d83010d363ea47e04be99e9e2f7a5cfc059173e2ea46044bbf97ea3d3c5df4bb5976a04d45f450d3824611f40c841e983d2085a868c42b086e14b2867c221167d4336110883d0666368633d8da09487290c53683691519123e2a1848e881b09e47d0422f881a1024234822e9c5b0ccc06585431b852e867168c59026a32721fcc3f917420fca865c6c90ce543261f090c78c0616b2862c3a70319430e05981669b8330145d3c07b19052e8632a8429085e18ea17dc16705f6) (ReplayFast.packedGroup 6 0x28d20d4c8190f3a039207ac6e706c61982078c1a7019e281435787130eaa160c5be8b730ade20e43cb80f1150a0df459d80f51b3903c638981a70b062dcc3af8b790ade20e43cb875516fa0f340678a05038a2b3c0d48a2516760dec1b28a2116162d1c5b780f1097a2dc42aa853d198d06a60d380f5812e0392078c2c5153d033e06781c9159e073c54284dd16e6132c26b80f516e22dbc00690011676207440b8ffe819f13745b98ad116763eec0068a85019a033c567855516e214f40d484d701e22dbc6dd850f0a5e326a56ec6af14692b463578ad115b71d5451a4ad195a22df256cc75f1bc12b461b28ad1168e0e848434ad783622b4e0328bf295a30dec1b2837d16162d1c54282e115930e845604a2381923c8a357c68d16ea1a4459d868f16de1a2c5be86690d5a1abc5118a0515a62d441bd836506fa2c2c5a38a8507423c841e98a39159e069c5798ad103ee28c2511c69116761a2c5be8a2306e22d42511c68f16de1a4459d8ad7159e1a2c5be86ad09ba2dcc28684cb16e219d45688f8b01422a1480088211592073c58f839b05ea0dec1888b0b0442288c5794ad78d5a2b4c31c8b5095a71a2c5be869106e22cea568c0c7019628142658b709593218c59d83a3068628d4347868d16de2b2457982db04520f5c18f82511a76069c06281f114622812564cb75167608dc0fb8cb1043a0b5c84a4ac78a4e1d5c6d844598c16116255ec1b901c92aae29485b08cc31b045a3437985860e3c1df40d596e61c4c0d38a05064e03545bd8f6f10ee1dcc79d80e5159e026c5688a8481ab0de47a5804b04520d1c33081df01aa0c7a330c75516fa0d941bd8aaa86f31c4c0d38a0500962c7c563837916a2078419682c3071e0efc3f988710f2e198459d8f6f16f603ac07280c9013e2dc425e8b6e8cc31c4c5a8832d05860e3c1df87f30f2e198419c87690d222af2330d0af1ece2c2c1ad8b4686f3012c19f83c5038a2a143308b0b06f20dfc42b8b3b16fa38bc6dd4ac7963e1c4c0d38a05159e07640ef8e3915924294063806516762b1c7e5875f16de2dec7fb83351b512b460e28b5106b20dc45a38f6716f92b2658f8713034e28141938acf03be429471c80c700ca2b1c3af8b7b1b523dba563cb79058a2ffa330c04b07fe2a148388b3b06c60dbc1be8b4716a22df41d0825514722adc330875b03b128e619f82e107a11986542836306de0df41bc8b4716a22df458583a10cc22dec1a187550d160f4413e8df68cc32a141b78b5106c62d1c1be8b7d0d823ccc08b83a106f22c2c58f8329158e2bcc19f82e1156e0f440d381c91f621c4c3ac8a051a562de41628a3916ee0c3c3304ac7963e0afc110867d1b450b061ea83430ebe0f3c5bc83a305822c7a560c1cf19112ade19f82e1079d2abe7fd88750f720902556c3a305ae0f3a555cb4704aa2c2a552c30706160efc6d78ffa95470cbc1df8daf21552a7e12a8b1e953b18747fe90670c912a6e19a871f01923fc43c9879d1afe21e425486630d492a66188882109592a5e19a8a959b521aa2549c0a1013a227a509c225142516f678085bc951f031c3ed4a8d89f6369c07342338c6208cc31b4a8b889e0fca544cceb0b920f9c00c4a87871e088419587b4815b03340564a7980ca2ff253ac26504b91466277813504e6382c28c4a7384520eba538c4170b823ee2537c0cd076634aa536c345068e13a22e1c27f03d6170c7074a5f879e32246db4a5d8872005c52dc3a10746098a400c011008d1fee36b86dd19191e3e26c89828d8f0e846aa41ed83da0aa4363410f810e13bc2438e990ff6200469c878f1aa2043a52cc2250c4a346252bc6791b4502ce0598fc094ab033c8584a53972a3dec12e4a51874a068a2fbcceb0bed293e16c807494971064523c5791e2d291614d8eaa94873c74309435586aa1f922e1ce970435168e69485a31f39067e207819e88170c4c15a403b8076170c2054a418b263a7251ec033207128ee01984171a791076027841c9473026c0738a379b4e3dba40dc67b091e206c3524a3586861aca08ec3d31fa20e8408e4a338cf611d41c243af875e41a2518c5db1b1e3c8a517c1bb1e7d28b62928584945703240754a298a860e7c2478fdf144f20844464a258d223f3a06cc0d91f05288e17083d49443031c0d68f2281d3032423a809f0956364407449fd8d0e07dc4fe823c943f1b0c6df8612902b1744232881489e31bcc2784a1d96d23d045b64a1b839a01ca2a2c5610a8928663de88791ff128561258e128ce3153c1d980d70e1a19c425b4a138736031c6c44a118062011a2f3cc9b02ee2f9a157cba5055e2fba12fc5e704bd19b63648c8c8ccb0b9c73783d68bd30f8421586130b69167626d80468b170e8c16f83d68ae316cc80183f289ff0e941d190a489170724039440783ea32c21fcc00b1b810e0e12281e8852b05e47aa4209870630a20bbc081198905c621584390c2905ae0ea876307ad003619d8fa9001a0c6408cc103079d03b62a0839f1fbd02de4678018812b231c00c406188623f1201fc7c10529003600680ff1b7500f630f8f38801b003401f8061023206341d290c5143e02dc19d803d1e0a13fc509809514e228845518a89153e2a542a085e90ae1025650984ff001a00fc0308119031a0e948628a1f016e03b404a90c1142a29bc54d8a96812b)) (q (ReplayFast.packedGroup 6 0x1e61bb803f1706005c008801509b201e445e88c711ce02dc1f584cf119101e601f84d902fa01e2473c6051e0101e6008872d008e004421880791706408426787ab15a625241f589428f5723bc1f588e88e5b0044218807912822b4c473417d807e136400881d1008900fe686872d076a00442188b2b1936361470588f507220d7c4be86c51bf20eb47a885370a921c2c29780791382186431380cb16ea08941ab810915a6069c0be87ab058600fa705cd0d1b0a326c3968e0b20cf0d7c4be50078766401a82ac9d507d626c281cc69d09452a4e549895b0136229a80bc9b101422592807cd8f132a264c38c8988a01b3ec44ca8723131d400e3458b8a9fff3ffc4f3873b139d3ffe398873313953ee634b8b8a90b73ee442d4ff1886e005408f8e0b023536166c2872d0e4227ba7f4c9b7014225aa7e7c3e707c2405a202c4051e030f9c1f08f009f633ec439d872513a13f161b889649b4b343429386971b4a3ee2593cfc1164e272a7e0c73b0e7227927ddc3ad04c53ee67dc89d10e4227327dcc7390e4e27b27d8c9e90e4e272a7d4c72713013e8611b88009f171364769c4dd163d0ace1f383e10a4e3b4c15989c70e72275a769ced3138e1c9c35789da9f070ec431587be9ef70b8c32e4f6b983623e20fac3e707c207cc0fa896913b23d5634d85b49e8310e400b8f510d8a098279fc011086201cc03a862b18353c5e00880429da70f9c1f08ed29e031a342d64ed38d1a16d274ec0bd14492b4e0d78ad29d3327944f4871513cd2a3604f8a8c9d2f1c7c4f24af7802e1a4c57b4e7d802e18b2739c5ed125939be1d1825c9cb724dc721c9330e5224c21fcc3e10022011c20883f9179938e621580f500bd38b60638a309c17152c6fc4dfd8872005c1304df789ba13640224df185ca0b7c12e4c1787ce0f8c60b4dc7922e276471389689b8b27542f989e69b83073c0214dbd9b7a37044e88715139d370638f872b13dd36f64f589ed0e32273250dc0110862286a6d3c71d13ad18a64b289670e3a25aa183c9b313621c744db424187ce0f8c3148d2284770904183823a8db71b6c0f981f512c136664c98d0d07c62cac4c78d930e5e26344c483fd0986261a6c8c4111001363e6c789ef0e4e273a6c7c7330e36274264dcc9b13d61ce44e74d8593da1c6c4f54d63887210ac1f384310d8204a483b4d3d9a1a264c4c887150e56265460d89889a5724fc168894c99d315e478f4ccf92260cfc4c74b85a0422e1264dc72d0e66273263fc6c11b31297652e83d098af0e841314c178c4e1712604c3151ac52ff61f383e313c6374448c4be787ce0f8c4c68dd112092e461f383e313a637444874b8f8022365a502c43907ce10c41f18a0497171af46464b899dba35ec0304b879346269438a89a68a5f14bc49f4b7796ee245a5c2c3e707c2005c7a1868d0b652e0e1f08ce09703137c0214b7f802e218c810821496fb277c38e89e296f725344a7872912a12de621c842b0c260b5c59546bf88560f9c1f083e5206216cc35f4b7596ea27825bbc9050e5a24525bac9df0e5a26325b9c98313461cb44d24b2b9656279c4f2872d131d2dc6008843105ae01d25a7cb4f139a273c39489ca96df09f43094b5191ae234c39488d484b710dc00a81c304b52d3e5a789e70e6a27aa5a7c72f0e5627925a3c95f0e4e25aa597cb2f0e4a1cdc4f64b3b96761c9439889ee967727a438d89e6965f265438e899096572cac4c9872913212cae39b873113d52c9e39b89cc9647306c0394b21867e03c20d6d0551da606b47394b1f80220112585c4370862403c2ab4af9845a173257bc6970431293e0088431149d2bd614483d495e71a741824af192ae2bbe1b2896c86d30da41ad835f126d0da6491836913252bb6575892306c2255a575c35b06b2247a574c8a306b6226a0fdc1fb12420dec4bf41fb86c20d9449b4007800e07ea573c537096d2b967fb8335019236a2571c07d182d2b7633d86a2821f04b42208023021d04ae222812a95a323144b6836b132529de06483351b7a1a92535ca6b06b20dc453b45af885e16ba567c143100d2a7e0c28e42950b14ac05c853094e708cc6c68630944311047ab8df4940b0c642e48dc693fb0cb46c283be903b16cc14385ac8e0b0b8402545c786321c142e3451ba1c2047a127c4471f3a34a423f85931c16146a123c81d049e091c42b819a9073177c306481d8832421a3e7c6070ea21ba2372c34514e51abe35e868b0e7e1b92343c53b110a35fc7ef830d1eed0e761ce82c5213919862948e7c8adf0ca48554555867e0b9c6f2453d8d821baa297c9510e5a253a187d07904810be6017907a81c70c9c34381f705f227f43e7830f0ee6038a25ec67b0d510e0e0dd80ea858319dc39586a481eb0b941ea40f187460b6c1eb40d58be6166a067c0f101aa033c5028343037606ac5b98acf0ec23f42078c0d5019e2b743aa8b7d01e22cec1b2837b168e2c2c1d08ab7009503c656e875516fa03541a18fcd01e20f3c1d08b4706d22c2c1068af3058231fa078cfcd15ba1d7c5bc875516fa03541e180f1156e0844585860f0be23252078cadd0786033c1a18f6a81ab03541c18b3b01e2141435784cf03a61d845b78a850a2603d45be40d5819e0e0c59d86af01aa28d21c1cfcd019e012c067820d042201141c1802f1c12218a078c6af01e2) (ReplayFast.packedGroup 6 0x264437782bd1d3236f421c8017066e13d42c586c704c513d619b8d0d0e2a10e400b81d311aa0dac4be83a11be20f420b5cd0d00f21bbc6de803f086e10ac00a899309ea159426d816b039a074c02e811b0a66235c05e819082d7343403c86ef057a3a646de803f132605ac21c80170ab63cc46ee83a105ca09822adcd0d00f21bbc01f899302d60cdc6de856509ea10dc21584310a6616142608fd10ab516fe1738e548acb13d44da803f132605ac19b8d0d00f21bbc6de8b83170e0fac4ec869b09723cc42b281d507a515960088015017a3f5402444f58dde343403c84ad1b7912e621c8437074219b20b5c0791a1a1bbc6de816b136a12b6266831980221344022417d8f723fca0b5c4b912d200fc4c98d0d00f21bbc15e8e991b7a05f40b5831882fb12e44f0896900f227ac68686ef057a3a646de83e1122e05f411184ad03e207cc1ec8605126d12b64b483290cfa1aa443787c9122e2cfc79a82b709590c6601f89931a1a01e437782bd1d3236f419f82e704a207c41ea81a7039a075447c8e2d116905ae21c843102d60b9c114863b0cb505ae18c8315002e004411a82df02d6010a25cc07913d625a433e8d0d0dde0af474c83e707c63744120891712a2088415f8da2895b00fc4c980a1013e235c45a81d107a90af638e871713d501e63778d0d057a01e425684cf09ea12e42b2896917060f8c26184d909ba270c4d288b507d60c9c4ec8d930b7e278225cc4cf09711596686871700f212b426784f517060f8c4b284c309b213744df89a1116241541938d930b7e277227ac9b50e2e26c2256c4ad0e2e1c644e544ad93ce1c8c4e740798dde343421b842b08620054256807909be136426988b5098e273c43189b50a56270c2a88969017e14ec064809f064e34c462488230aca411a03cc8e7095a01e44d244ad91ce0af43778d0d0e3212b44e384cf09721374473896109b2133c4d688ad064e267426189bb09ea2e442dfc3fd01d112b66868719057a0d0c377843708560f842188015095a137c26c84d31156131c43189ab0a5626e42a8895f017e027c6268c4b0de6150c85d86cd189e314447688cd0c9e410a256cd0d0e320af400884ad1da626ac26b868f0b232b6402444f58022381a256cd0d0e320af45c183eb095a266a25cc439086e005426e8691191a1b241d08f311d3912b65c183eb0cfe343426e8863098622944ac8999013e12b440c86d1166512b65c183eb0f3a0dec5118925034e03d215ec6ef007e2e0c6868993201e1c5c267898f130a06f647384d913160fac4c1403f970634341da803f0dde1c6c8078d851676136426788e7134a26d41f589d8807f00fc4f78d0d037a0ed44f5832f057a276433c84ad059a211443686a8895b00fc4f78d0d037a326c1da89eb065e0af44ec84ad16e613044e18679183623e41c880cb0fa2343459583e707c6087c1bb85cd16ee2dd4112865b05ba14ba256c9eb170634341f589b5204a21b443c88451afe0b3460d88f91de625fc25684b9138512b606587db1a1a0f9c1f1821f0b9a2dd411283fd0a5e12b429b8fe2859b2cac30c862b0c4e14bc5ba82251a310af668683b5037a00fc4f78c9b13d60cbc15e82cd10010dde595822304422dd4120852e859b343459583e707c637445ba82cd044a14bc3158f4105ba181432b42cd93d634345b98b2b07ce0f8c6e88b7506ee13d416689b489eb19ec354886d108a35fc26289c307fa16fc6e786191ed50dde4f58d0d165622d416689b5097a21e427383e30a9219c46fc88f9151e25fa166c3e707c20f9434c8d711b0618141b4897e857b00fc0de89eb065e343464d84db0982133445a89c3136a032433d81b9152906f601f89ef1a1a0f9c1f283e3037a40843468d9311ce245c6c189e11ffe279c19582cd044625fc26184dd071a270c45a80c90f6906f601f8b831a1a27640de82bd1ffd06f601f89d9170606f44e782bd89b226941f584cf136906f601f89ef182e27844318969064601e44d284d3136a05f46f084c709be19a44e188b5161a03240de89511e460e3c1128d8682fb25a44ec8017122e0864713407990c627645c1801707d626d43478de10432371a01fcd0d0e6600fc03c817d1b1e3ffc7a886691bc225020bec079007e2e0c267817d057a13641208b8509860ec43158f5118361c3c33486b50d8a14dc26e8de106ee1eac1c88591121226bc45384f5135116461f5890f13a622b44dd84f58656088c06483fd15310dde4838997133a22944cc896f133e0cac1118681019211d41c684f4857b05f46868731170602de82a80b682fb343439883e707ca1a344738377167501e601f8d0d170601e40be84cf1c160af459d84d911ce2e1215ecd0d0e622e0c21c843107c6130c60d90070d6a137426c82bd1b26239c31a42bd8c320af44d08907132e26744cc86270d0211d42c8899e857b2a1c1f58949121e22b415e89ba950f250c48488a713520af615e80c9150d382e5c1902109b22e1480386691bc12e164d389db07d626da03cc03f00f205f24a0c941138e239e4738b849283164c486801710c60864463ce2712bd05f6686873310c60dc44af4079807e05f403c8265170a05c443188c70be63422463c37112c105f601f8d0d0e620f9c1f28b3b099e26c40be89d50d1a0dde6c1835f12f505f6686873117060fac05bc4d91341))) (q (q (ReplayFast.packedGroup 6 0x5c410b805f00ea218c0058bc512c10ae603c82b8859b155415cc86312d506a60718055002210440d482b90aaa011a15cc8e701c6015403c8b83087210dc5c2896b0d1e1b1c33641a98822038c1a1805511ce01e45c181a908fe0ae20d4c41101c60d0c02a88e700f22e0c0d484d705732e140e5c3a707a506a6071805500f206a4179841111ce0d0c5c180170d1e2e146f2855505ca086448486db196106a620880e300221642074c2210446252a071c079007e2e0c68683e707ca26540d48957039603a44c4872f131e239c4c580e307d626143478d8315dd038e01f81cb1a1a03a44c4872f131e0a5c45181a9086e10ac4c184d30a5606ec07140e9839600fc0d489570f1e00fc0de84c3130e133c4c28b8307d6262c8108d99120a137419280e9114506f62678985037a2e0a0e5c03f0352255c03c8995039637e4577423d82f231620e5c03f1a1a264439589890352255c1948079132a14dc2a4854b130e239457780cb007e34345958079132a0f9c1f286c51b063bcc7a886190c4e14bc5ba839b044a1f4c188884b10423464698898b0d3226120d4c079007e265468683e707ca218c4c886770e5626240d481cb1b062b420e5c03f00aa218c4c886771a1a1cac4c481a9118a01e44ca8b83086e10ac334869d0d36401c4c285331316239428983eb16e613042c289870a6e136c0658ed7013a228a0d4c03f1322343403c899501b626140d48b730982261c0e586690d36401c4c588e50196136c4518335097a370c4368537108a0b3438441cb96e6323435a84c1130e2cac4c88c1716ea136c45183350396262c2c384bd146621ba0e5c33507c240ac0f8821116ee0ddc6d0823c835300fc06d8985132234345958079132a2e0c1f3841107d6262c34d857103e2084c108892316ee0ae41bb893f167e18ac15b865a81b70f841f280b90a4a40e202ac03f1a1a10dc21581a700aa036c0d489890e5e263c14b81cb0a62218c07141cb80aa218c01f805501b634340d489890e5e263c14b81a712ae072c071429791ce262c5c184d7130a0fac26f898281c7255c686872f131e005445180e3130a02fc286809f1895038e473898b07c20f9434784a31bc2025c0718904839700fc06d8079132a053c68d8aee835300fc06d80550986261c0e584cf130a074445184750d02069c686886312ae027c36881a88397036c01f8055099e261434084c3130e069c462851309ba23144c28475114602740d4c1a90919036e02a8079086e10ac0e584cf03a614cc0e9801503aa02f4215805d086e073408d8011032223641d38de90986036c74f41cb80aa01e40e583a7074212e44c0869106ca25aa0e5c1cb00aa0d0c1e841cb8396343403c855b02d60f0402a83430022005414b870f06d63efc18f436b886e10c41b4c1890aa50a5e21c8e7d05ae42f40e5cd0d00f2156c0b58437002e004400a8d1b1bf23bcc0c2862d02360b846e0416b93d21cbc4e840eb832222f202ac16b01d634343948055169e3a640e98ff11a362d441b5897a80ab01542ad80ea825f0b9c02140eb80aa34340b5872b00f200fc1f383e100222cac4ca8989025e228c19a81cb12da03ac69e81c70766152c80386190c56189c32782a71fe20694334852f16ea16b40628395044a262c3e9884b1a3103ae01f816b1a1a1cac4c4812f1146072c4b68b2b00aa069c47280eb06ee2414171836881d70e5c063833506221dcc07541cb80f200fc14b8994825f34340b5872b007e262403c899503a23fc468d812e80ab34340b5872b00f200fc02a89951312072c14bc5791bf1072e686816b0e5600fc02a898900f2265459581a707c625b414b8d3d0ce2072c3158627130e228c2978b7501920cd41ca82251cae0c4214bc03f00aa25b4686816b0e5626240d388e5072e04bc0e888a3066a031c1b2836912ae03ac3c98d89043e0ddc482833910b903ae19a80ea825f00fc56840559a1a05ac39580110862015409782971b7a2d3c46683a7038a01cc85f862b18120ad214bc0791a1a0f840e681d303aa22e446c8b511186225c1cb865b08460cd406386190c4e22fc4688065044a2a3c14b884d05760afc68c88bd1176233c302820f07b104be03c8437002a16fc09781cd03a6046c68d88d8825f34346de8b4f12be23343628ef30652073c0e28f510c4e22ac4768b89128e2724063890d00ca0e6c11282bf025d0156686816b0e5601e427a85bf00aa0df44af4055839a07542b2825503aa07342b28d0d0e520dfc0ea8123002a16fc05d842b00ba34342118e4312ca22c402a809b81362e921bfc37f127116fe1d08db28acb048c00a8437023610e400b825d07420f4451c8d1b0642246447d88b712a6088415f80c700ca0e6c09744f580f20dac4c083a71b660df44aa4423874e286c0ea80110c560ad4114804282d701e401f899113da0e9c0b5833707a200fc4c8816b066e01e44f683a71a1a108c0e981cf0b7e2d3a211c03f132201e44f68d0d11aa156c5a78ff11a360dac4be416b807e2644686896702d619fc0e98b4f05ca0dec499416b9a1a00fc4c8807913da259c3668b4f002205ac6bd8042857b1a6430a416b807e264403c89ed074e108a03cc03f1a1a1bbc03c8dbd057a3a640b58715132213d44b385650d9b074c33fc37d11a915961ea855b8872005c6f844f580f200fc686816b0e2a) (ReplayFast.packedGroup 6 0x33452840e980aa1c4c4df89e513d223cc33b8ff90d6e0e7c2a18ef110d9038e1b8835f12a9033e2f68d0e8167038c21b842b0022033c0748059008e010c26d84d520ea2434484850d072a357c02e805f01660b944808371120903a606780e300aa10dc215801100b2011c02180f709be136c26a80ff20ea1dbc4868909001a14344808c3d06f60bdc47e818d1959033e067828907c200440238411173e00446cb8be8819f03a40f880e300aa0f9c1f0801707ca00441f183d907921524023804301ee137c26d84d50ede1d9416b83c3001a1a7c0678673046a1bf42e24549879203a41f183e701c6015432885c50022005c16c823505ca0f840f883d907ca011c02184d501fe041c26f84db0ed2033c380867305fa1a7a1e4c3e101d207c41ec86db0022010c0f88fe481df03bc00640e9887210ac00b8cb101d20f2410b82150c263f3a203cfad03450f260748cb100b20636143842b1abe038c02a818d072a1b4c684439587c20e520c6c43708560f9c1f080170afa06342988d7104322a147e58a250edd03a62158cb11abe038c02a83e707c2194c0748fcf1ae240c4527818d1a121b4c1caccdd0022011c5ed82398822002a0c6c43708563b62074cddf1961038e0748cb101d206344ec80e313d6245c0fb8fcd12d103a607189eb002e063410c833d0d22085c180842b1abe07c448b83e707c6218c074839513260bbc11c909713c10e561e68b7105d72fa460842398446025c15b832b04721eec3b98abd01fe22d20fac61d1a1503a638982b707ce0f8c328875d0ebe0b642e289cf13262544074838f037e1eda0c6c0e313d610e421583e707c21a340c6881d0b5a3b8c5bf418d81c627ac0bec68d07ce0f842d940e3922e0adc199840701c61c4c0be89510442063417782eb07923c144b48db51edd063638982b707ce0f8432985ad07b219d40f88d9e82fb038c20383e1002e05f432982d91f9e08541ec417d81c6245c19986a1056e0f9c1f1817d05ae1d9c69289e1044636d448b87131fe905f648b80e30e26101c19982b7087210ac1f389370c2605f40c685e90cea0c3a0c6c0e305e2245c21584390c2624dc0be8713080e0ccc35082b720621a6c0c6876503ea26d433d830e83eb00442688cf4831b1c4c19983e707ca0f8c6928d8313c225fc111883d06ce1ef446b88791f963e344da40e3880e245c19986a1056e0f9c1f283e31a1a00fc03c899313de0e9c07182df05ae34945a78b79126e2784111817d107a1ef443c818d20621a6c7988d8311ae0d9c4bf418d88720f9c2f486750d5105f60f881f481c700fc4c9807913de0e9c203891706660adc1f383e1002e00444a880e304423bcc385897f0cd20e540be85b305ca305c0f89031046a06340628d3f107905f64a8807913de038c779897f072a00fc4c983a70e1e245c1108d0d06661a845a78c1b0a9223e44e180cb02fa1f4a203c917056e276420389510442295a203c91713b21a8415b83e707c6101c3898ffb10ea1e642a5821f044627842e682411a4a18644f387670c8e0b5c2f789368a97276448b84070e263fec43a87b906660adc11f440793b2245c00b803f13260b5c49b8217080d0c4601083108123051c04844b9874e12e2297c55d2019144e3a58f3e89eb1c643434345868a29ba261c67b166512f619a86a8845f00cc1174037855200da246c4191f31108e34e8b98859b1c9416642b980360ae2076c71901d90f5e2348a708737110c5e742038eb6080a1cbc20f1fc10dfe3458ada807711a401d4377874e35f202ac6cb00a90dae16e8f82862309c43004091888e0242166c63d17350ae613b8c328397111c432412f87be202a071c055053e00fc4c9807913de2e0c07182eb04f600441538d9100162f7a078c3e707c63742071c3a7002e004416f82e70c4e08d4067c01120dd01560718d0d019e03c46de805514f6038c02a8d0d019e03c45a781cb1b7903c607884db025d06a60fb89da825f06a4071805507aa004409741cb8022155402141a99a1a01e406781a901c601541d383d3059a03c46868079019e06a439481cb0822038c5c18017066e2594367837b06ca396c4bd8b711de6399c13e82b8859b072c21c842b16de10ac77780f108222e0c00882cd086201d468686cf05710b3606789e51a1a01e40d480f10822038c5c1842b002210c40e582d716f2390c02f85f105720a9c59142b980162f82078c0cf01c6015403c8d0d002203c40d483a705720f5c19f834100910ae606780f1057227940718d0d087210ac7d0891505c2390c30985f11a110ae607880e300aa343403c80cf03520e9c01f86770e52072c15b83d307ce0f8c6678da30442088c5bd8d2513b9072e071805507a906a64f6872913d103c606780e300aa01e45c183e707c6200419f82e70aaa374407883d713da278c4a983a5074212e433b822511f626040e58b850d3a25ac19488470351072e173833f0cca169c32e41a989a222da0b5c4d91709033e06784d902d505c636d890f120207e447e416b9da6033e071834300aa343403c80cf039605aa067c0e300aa01e46868437085610c400a81a902e20bcc15c89d1019e137c26988b7098e14ac4db80bf013e15442868c2b0ac6312215cc0110aaa011c0088b8082e306a4071834300aa162c4738079170610ac00b801108620b3415c8de505ca)) (q (ReplayFast.packedGroup 6 0xf9421882bd0dde03b4190804101aa069c2c1876903be07841a384d30d5a131c33985510d920eac089847d018a0c7412881f100aa1c4c1b588a9130e26a419683931462257455f820d077e0b1c494436b873e0dac7eb88890f2e207c69888a7065a28aa23ec01108620c7c0d2822900e90dae02a87131312261428684f5106a15aa06ac3e30642010407682bd00aa0f9c6e880b308fa1d7426084cd0afa0dac25580d5130d12ae02a8713072606e40da81af1166226444b832f0cee1a9443688851e5e186432c8ea906be21a445040d58d6e0154389823717ce264445189850cee3fdc53b886d10ea025c04f8885105e255c1fe833920e23f5449f8ed11246262c0f8858701a90dae02a87130aa60dac4c888a315ca26121b5c55506d622cc1af8591095622822aac0550e2626cc453832f0aa912ae1b5837504aa226a1b5c47507260154389832d019228ac3c9879d110a35fc43c8f2f09563fdc1b589de8aa727044c3859106ea0d7c494825512e511f61f18321008203b415e86ef00aa0f9c6e88439086e10ac1f284310ed2173426986ad098e14ac33985510d9232441cf89b90aca26a21cfc5cd0d6e0154389853b131227244558393065a28ac3c98773110a1fd41fe83bf128e0b1c12a892a86d716ec6c4432181660044218804502063e8c5584303856a04661d487c281db03b418183a3067e0462181c0ed002202cc022843100ea0c8208cc0b30022046402242c188562b0402e40ed81660cfc02a875f0ec60104008843101da103c03a80731d260c0c21b82bd0dde154411482c1116627040dd853b1bfe327a160c0b3067e01543af87630082004421880ed081e01d40398e93060610dc15e86ef0aa208a416088a90a763402160c335058221dc3b983830617031418f430380aa1c4c4e688ab137219dc19a86a510ee1dcc51581a7079d03b61f083e3008201543b1875f067e0af435b871307ce374405980ed139227344558677066a1a944368845110a0ff44a3822907460ad430c864d1e5e0c2c1cf8d1911da271c7498d7109c903b61f1804100aa1d7c15e86b70e260f9c6e883e501da277c45781bb066a0b044368877110a1dcc1c18a2b018a0c344de8ae70df103b602080550ebe0cfc15e86b70e2602cc1b5830301da0ff447a894f0aa63a4c30c857113810c0e02080550ebe22cc0dd833f057a1adc37780b311121e5c07280970b3a11f433a86830606259a2cec8890f2e039404b80b3087210ac0f8859d12ce3f5410689d700be24cc30a85f31efd16764448797110e1f242ed8327136628ac25d89c088fb0f8c02080550ebe22cc444879701ca025c4438813067e1c4c1f38dd1087210c4768863b0cb217ac36a850d05fa26cc4b384bb064e28ac4e0436b867e11f40dd836a88fb19dc02a871308fa1adc02a871301da22641fe889d0aa63a4c30c88a90ae314ec37a43fd8c4a3ce21b5c6b700aa1c4c1f283e3066a0b044368877110a1dcc1c18a2b018a0c3437c8f2f0a6e186431284b7128a08a480d42bd80aa1c4c05983e507c60af41b5875f0ec61d344f689d10ae20ff402088b7066a0b0443b877310760e0c51580c5138a12ec25b89b70a6e14342b5436b857a02cc1b58571834e2ac21b5c2bd01660dac4ca85711562265402a859d06ea24e22cec439086e0f9c1f285830ed2095435690ca8ae3254c1618cc886d7015438987470e960dac2b880410b3a264445189890cee0cd435288770ee628ac79d898703ea23922cec0550e2616444e6894f11660b0c1c7832d077e1fcc3cb8a2b1e7627040fa88f48b230154389832f0cee1a9443b88790ee61dd41bc889d01ca0dd41b88097123641c449d457181660ff600880450643040c55842bd857a10c4008807300ea1b9402242bd81660ff4218801100ea08a40398055008215c43a3874b0c5607d42728659057a1f0c12883210b2217342ce898706be25ca2e6c5cd037206ec4c445cd914606fc455459d9456228c1af88a08b230154389879d10f23fbc8338990857b10e421583e707ca360c12a82bc8ae3010402a8713132a22dc0dc832d0ae21d7426089ed138a155633b85548ae32654218801100ea010445b81b90452103c02a843708561da44e8834709a63a2c29589b70acb143464e43fd8862004403a807300aa1c4c11b83e3067e1d7c3b1874d1d2627445fe89ed138a19dc1fe89a7008222dc19a81bb0aab032479343fd87fa33ba2a9c2291e8d152e6d783be83eb00fc1f283e301ae12dc2bb9060816707d4059854985c610e400b8f5a807f00fc02a89928793015403c89ee82fb10e421583e707c205f4346820f0c2616b2170c2e11cf507d621c842b0792183468480b3079207d44ea83e119c2092c40641f5886210e41f183e7016637442a482d50c6a0f242a589d303ea25222a5c3e307ce02cc6e885ed13c207d44a84549879210e4215860d1a12150e2a189371ce624c22a1cdc50be217bc4ec43c9816610e421583e707c210c41f183c90e2600fc02a8079132627bc17082db074e184c6e885ad0c6a19a438543c99a1a02cc21c842b07c2150c30983c88a8702cc1f080110862083c17082d507b205f43b780750512160c17543c984960f621cac0111702011a198c1bb15290b961728da3018e23d2172cda3139a22cc47a81b1066108d6008859d1e2d063616b8946819b) (ReplayFast.packedGroup 6 0x38c10780eb0bda25941b2817d84aa25ea075c96106ca09544bb40e3819e038c1d1833f066a07d406a805500f202cc215805f0a8605f40fd876500aa10dc00a8347079e17c40e981d5039a160405d811b01d507ee2a183a300aa10ac1f383e50e9e1b4c1e783470be207ec6c18d1b0d323c6467c434792620dec4b240e3866a07d406a807901c60d1c2f88fc5131d038e19a80d5019e0954071436b83ea17ac03c80b307c20dac14683d90a850dae215805f019e02cc12a833501aa08a476680e2866b01e40fa833506d50e761f383e11ea90dae21c83e70a86084434d85e8866b0ce40678229016621720fac0d500f210e4215836b0c1a0cd4067861303ea0f84815825501c60f9c1f28afe86d707d406782290166094419a81f501aa033c059842b0672038c12a805f06620d1e4918371123d038e0718af0866b07d4067822901663b32198cca71efa2f2a0fac42b00f210e40fa820f0c26017c0598197832e3dfa0fac43900f210ac30680b3032e3f0c7bf419787c2083206ac07913ce033c1a380b301aa15c41688993032e37a44f58041116a0cd41f383a3067e08a41f2831f03ea031437e874f0ce6273c33a8330832f033c03c89e70ae20b444c983a3045200440cb4347819e01e4218843901aa08a41f383e30b9218c20fac3b11a1a2d3c26082290022005401f8b21067e07540e6879a81ab01e44f380cf016610e421583e707c20f8c69189e101aa186c4f783b10f7e07d43068347006a42d4660434793ce02cc1f08641041b00d467141f58166033c03c89e7045207d42b840d58166335406a807913ce033c11480b303eb0b2416889371326083c76640d580f2279c0678229016610e421580110862183406a82c905a224dc4c98255067e406c4bf80732086235c02e8363051a08344b440d581663352067c079016610e421881f50c6e033c4f3895113de0b141ce40cf887201e421580d502fa18341a3843103ea18dc2a980b3019e0c841b589e913c6254c25489da86d701e40fa8431087218dc2a980d5068e05f40678321085618341e4871301661adc1b5841f13ba2754112862507fa161c86a8888883f02cc03c8431087207d431b855301aa05f4215860d068e033c190836b073b187c666436b929a252c4a4861b083d033e21c842b0c1a0f242188637002201d4059876106d60e744a6894b1292186c067439d8862004403a80b30aca2774312855486d710c421c863713d22744288895281ab07d41e48079086210e431b8553016610ac3b3876501aa18341b5839d13d2278c4a989db058a12a630e841e873b1c4c218801100ea0e744a6894b1292160c30d85ed183a336403f8ca2873b1adc1ce89dd13a60b1430f841f8bda33621cec2250c4a0ff4444841f073a34644ea436b87921c4c4f3895113c227641628a9c81ab01e4218843903ea18dc2a980b306d6279c4a880d513c10dae0fa80790eca1c4c21884390c6e154c008807501660dac1c584b907420e9434d84a90aee27a406a89e28aef154c2bb89dd11e20b1430f858f80ca300a2bbc6b707fa222c3e0857712f60d944b24577858a3482254c94d12a6253c4a5893b0c363cbc4418f6e86d70cfc2c183ce81ab0b1406a41f583ea005c21c8fba83eb01e421c83e708620f8c25481f51d2242fa1abc07f00fa2eea0fac1f500aa0dac3a786ff06ae10c40088075182201e44a6833f016615c4164807d12362f7c1e7842b00ba35b40a690711e6624ec1b2893c8ae302cc664456b979201ec63d43578aa601e419f80b30aca10c40088075182210e400b806511e6098c1ab8185079d15562158ccd182a01fc03e8065192e2f8c2aa88f28acb10c4008807501660b1428880d5139115560e2805c8a230b1421b842b199a2ffc30e806511e2410c29888d10a2233122a9c3e707c62be21b5c07903ea01541b5843907ce005c21883e304c63a44254cdd10c690dae03c83e707ca1bfc33985771f0d0c8669582c3058a263a0fac95100f2279c1628431016610e4078863513c2035630e8ccc80f30354190855301aa07d44e18079095227ac1f383e31ba2278406483350aaa00fc4c98713037215944a8862b0ad614dc1b5456b819215944a883b103720cd421c83e707c2005c3888e910cd209847c489d90cf22a522b2c1b9066a0894161858e8aab35ec03c44a98e8e155203cc0d503ea270c19083e707ca27bc03c87130952264c1c9856513d6136426984df0d5a273c4da88b50ce614ec06486b51a62289c37c4565932627bc03c87130d420cbc3b484cd09b626d445a8ff7019206e46d444a981aa27bc03c81f513860c843b1875f139e27ac2548553808222d2254c53b00f21c4c0dd833506d728ac06487930f3a35fc43c84a90cc60daa0fac32101aa02cc26484c7098212ec45a89eb139e26d40dd83350aa625a419c81f51b7a34347fb876910ee1dcc79d80e511f2027482188d683eb035419084c9116a131c4f58335097626d426089cf0aaa1c4c3a68ff703ea21dc7ee88f88aab35ec01f455393d60cd44e7809f01ca1e7443c8f8d1fce36f46bd8992895726244a38ad311d9068619481a11edd07ee0fd891e81af0f941f180d7096d11f64de89c51372251447586250a8234521cfc9ed0a7627321b5c3350d490af619a832d132103b6341867712cd035602a83e707c637440598439086e))))) (q (q (q (ReplayFast.packedGroup 6 0x52c0ac82c0807f00fc11b801100aa00340779023008503be00680551b7611fc00a80ef017901560f9847f001a10ac00a81a900ba43440608055046a0b7c09f87590872005c460809f112e0d042c58db104b90b7e11a805508fe00540d480c108560174006875905be0aba160cdb11e3908d601f8237171d015623f8015035203040f990d100aa234c80b89cb0a1e30f20d4c055007e0034215823505821c4c3ac8755035225944f28325013e2ad445888750682073c3dc82fb00be2ab47f9894c85f700343ac8055013e22c40e781670db21b7c64642c1846a0054160830f0682073c31c83d31c720e8417d430f807e08dc78b42c1807e08dc00880430682073c31c82c107a506a61f383e10e261d643aa896513ca1a240d081f102e207dc0d489d485830e8c218801100e607cc02a894d11e62b5c4e54235802a388a0f9c03f046e08d20b8c237002e08541f383e102e21a4c2da860312ca07cc498423b8bb61f343dc823a83ab36ec3ad80151e6235540ea80bc847f07c41f383e112ce07dc0f989d7126606a63498cf080ab00fc00680550eb634341bf823f03e23fb416086930352259c0fb89d6835307c47f6875b1a1a18f4199871d03520e9c78f8d2d1ade14dc18781f711de17fc4dd430f91c217fc4ae41a9835218a2160c1f10c7a0f9c1f08b8b0b6618a40fb8da713b508fe006803f046e0b3c02a875b06fe343411f863d001a1d6c6c8837f1a1a10ac6588af7171627b407182e116fa186c66a8d5f17da00345c580e30eb62e0c00884312016002c68b840f14362dc46aa86be847f0b3c31e82370cf632c457b8b8b05c22d745be4055807e0b3c0068055066619ec160837d061e18f4006803f07c2015416082e106fa19ec1f381f11fda409c167823f13a607dc4b1437d8e3a1cd44e842c1846e1d145c58d0d0d261a5c57b8735118e271a02ac2c1007e08dc006805517161a4c34b8af713ae389c4b34055858218f402a82e187ce0f8c07185c480ab27b431e8439086218c402a89de858300fc11b8394807f00fc16087130872005c170833f14b90dde4f289df13da253c47a861b058a163a1b5c0111c5d0b0601f800d07ce0f9416089190d7a0ddc11a837d06d619cc422868b0d2e21b448a84fb12010df648689130e6a0e5448a436b8c321af41f383e51e56189c33988ff12221a4c1128d19121d0b06006803f058208d448642df802210c403a82df07a90b0638f837f122903b61ce854111b500fe0068d0d0eb21d142158011086200fc1e683c301da2adc16d805f01ef01d417540ed87c60f9c07185c51226246448880558c36342a01fc00d1a1a1d643aa8745002200fc1e583c51b2e0f8c1f380e30b8a3434218805500f202cc4f489e513ba275456e886d108a29644a687bf04523a2a059ccc910fa342203cc7fb0019015600683e707c21a4c3fd85ac807f00442188ab1081e0f3c644833f1e2d003621b842b002201e402a8047008600fc38982c109b6135476c84df020603dc264800d1216243448a89090a1a12e4254890c801b01e400880470086137c26a84db058200fc3898055001a1da460b80b3136626144d7867707f902ce03c80110086011c01f800d09aa10dc2158ed905821a04059841f0a1a33e2059c00d00f200440218103008e137c26a803f086e10ac76c84db058202cc4e689910a1a02b616583c8801b01e40088043008e132407b81070206137c26d82c1007e1c4c02a80b308561d3400680ed071602b44e089ed06d628a402e904311e902b621b84310aa20ccc352886d06fa02b44ae84f512d50df64dc89d11452414c47640ad86fa0d9405689731592232a056cd7f200213d447d898111b2044c056438b80f20044021804709b6132401f80550e9a03dc00681070206137c26a82c10e2602cc4d589a9136626dc4ad853b1ede21b44428fdf07160f3a25cc74d001a246448084f510da3dba254c905037e327220fc05500f20044021804709b6137c01f8769182e1c4c4e4898907fb0b2c11f43c9837e31f21b5c0790022010c02384db086e10c426485510206137c26a803f08563b6416080b3139a2704286839f0bcd08fe1998223143208fa160c0790022010c02384db00f200440218103139e0b044c981bf00f2245c165803f0022010c02380b3086e10ac1f08c7909aa3b6407f89b518fa121c61142c180f2004402180b306820b041e789cf007e01543a689ef06d601e448b80b3086e004421883a3081e0e944a8855711f20afc0328c008583273c01f80550e9a27bc1b580790022010c0598437085610c400a81c9078a073c2ab811b0582235c2988bb2807f01e4008804300aa02cc01f83c90682040c6f2439d8a6e14ec06b890a86d714dc2a0853b11f2035c4e14347997e165c669421384260e7219ac985036a2322119c8a7037226120fac9cd219e251a074c1d51a89033e00f8ec080ab15c407480cf00a903a603c8917059e279a067c571019e07d403c80d50022010c1a08b8f01660f3c82183a3074e1d9426281fb122603a44f341fb859e0b1447f41f580f200442b88043008e2e3c21b842b00ba41d407f813f11760b3c46941cd929e264456988f481d70f9c1f085b3051616b2071c439002210c400a83e304662a2431840d581aa244c165898e81ab0b3c1688904819f0e5403cc079019e03540fa833506d6) (q (ReplayFast.packedGroup 6 0x1d4407f8107027e36e446288cd11aa23040df832f1ede21e43ba837906da22fc12a88bc81d300d45e640e3930e14ec4ca40cd85960b1c05690af125214ec49c40ad81da246202ac10300aa0104208803f07c22b3446288cd11760b2c0df80ad18f2316408780ff1845015601f80110862040c56688c5119a06fc63d82c306ae22fc7b18bf4807f10e400b8a5b019a0034008803f0eb603a46db83d0807f03340088a5f019a10ac02a805d007e0034008843101c626ac46490d1023a26dc0c683d10eb206ac0e48b0b00e608820d5c015017a36ec5498c3d02922e920c6c3cb0686343438f89b2823b015407190d1007e2324066800d0e8a3c7c1e8879f030a063463240e3801a1a545c5801108620474071848b023a038c02a818d03b2061c2188011190e01d20c6c0150841038e00680cd00aa10e400b8011002a03e405d8043066e42bc1e8875901c61efc12e411d801a1a5406683e707c20f9400884a30206010c19f83d101ef1b6433940f5886e005436086d9023e2b32066c0f507860f34215805500ba0f8400880f7156e2dc40238411019a2fd45dd800b174d0336215805500ba003407a87590e8a1d6c1e683c301ee2adc5b882d7023a06dc066411d8022011c2088431087218dc4e889cb128e187c1fc8ba917c503de00680f50eb6015401f80f7119a26ac495869507ce0f941b386730d8225d207bc00d01ea1d6c1e6842b00aa017407b88bd019a2eec13b811c819b00fc02a88c901ea0f34006875b0e8a10dc0088431037606c444b88b9097e154468980cc823b1fec64a40f7886e10ac2188015036e2eec0ae904f1762413207ac439002e37c407a8d0d031a03dc08e87230e3a273208ece97139503de07b80110239063607a800d01ee1a545c58d0d002227444f4873513da047626b84d3008903de07a8d0d007e00344d5855b13621c8c39a89b7200626ca07ac055007e00342ad80f5095a26dc46483a71fe207544ad90b906c625c207ac6ef1a1a03dc38e8d0d007e00341f083e5002204747c580f5060d0476215805500ba00fc00684370a4626cc46483430afe04740ae40f7807e00341f083e5002226c429180f58d2a128c2668dd280ab0034008805501ee03d41018af503a63e4c0c640f581ee03d402a800d007e00444d58529016a1ba457a81d3031b36dc1e940f781ee03d4006803f0e261d643a2875b0eaa272c4e889ab139a3f2c34a852901de257c04b8f6f0cfa21b40d0888503e206344ba853d04fa16e20c6c6bb06c200f40c6892a81ef03d402a800d007e00441ea87130eb61d544d589cd1f961a5407780b512be025c4558f6f10ee1dcc07281ab11da36dc82140f580aa003401f80f503f608d407b83d50eb21d140f988b7127206ec1648c7a83a710e421b842b07ce10c41d083a5025240ba07bc1fb03a6015400884311e2e0b6c07b4235846a03d46fe4235801a08d434a83e507ce0b063608672846b00fc07a8055001a10e400b82df1ece09820fdc0f500aa003401f9023016a256c0fd89b705821c4c3aa89b31ede0b7c436888504690b0621c80171cde3e4a0fdc74514f503d602a800d007e03d416082e50682408c55682fb0e261d143aa80b5136207ec18789b6816b02d4059430f92b6250c84f89b285f70b94006805503a600fc21b86391f260e841d3902f0a520b7c4db42e580aa0b0478b40f58eb203d20e9c42b05ca074c6b58f1700aa10ac02f82c18872005c19f8ab7155a315a0f9c9e90e8a0b020e9c42b00be0154006803f03a607cc389875513660b7c1d28235156e222448488711fe90b7e377855d086e10c416f42e58aba015401f800d086e10c46dd80b312b6074c37781f30e261d544d98f6f10da221411a82df91d2155c5a442359ece25c47d585370a76035c4d441f3807e343471c823483a70154006803f136e1d146868e3915ea0b0439a86af13650156006803f0856074c0e781c500aa017c6b68d73016626ac45382df136e07cc3a28db085bf36ec4ad832711d2031c4d5854105be1c4c51742df9a1a36c411ac723136102ce34a80ee80ab00340e281cf03a6069c01f80550166272c4d588ab11da3f2c34a852901de031c4af8097064e039c3ce887905be1b9c35e823513a10b7e38987551ede273211ac03f1356343438e89cd09a60daa059c05503a610c400881c500e6073c006803f086e07cc377855704421a5407780b31a1a1c8c38f837f13c902ce04b803f0862004403984370dde155c11081a7001a0f9c1f18755079a0f141b580430976374407187bf08fa0ddc03c80b30a762a6c4584221936223a439185411a1a2f7460783cd00fa331a0f9c03f001a07cc7e58697171626da0f9c00d038a073c0d3803f03e61c4c3a2875512d6088451b89ec83e7003401f81f312b608d44b541f3801a00fc0f982c1936227a411ac6bd0cc107ce68681c5039e069c006803f0e6a07cc3ce82210d7a198445388e9018e0c9c1c14221936e23ec45b869501de031c1938d9483e7069c01f800d107e07cc1bf89ec83e71af41d38f1f0cc214dc4d985690d1614143734055801a1d6468681c5039e074c01f80550cea1a5434589ab114e26cc38f89b71e5635ec4a18909057e08841724055801a1d6468681d3007e2e2c02a80ef135626dc38f89b30353217c1ca40ef87c20f9429484a280ab00343ac8439002e) (ReplayFast.packedGroup 6 0xb7c8558875015a1ee44f18f4512310b7e19789db121e26b40568ab4817302e407740ad872621b443c88850eea1be41df82cb015902ce197890d138e0b2c5574061801a084c07a8d0d0e821d441f383e31ba242bc03089cd13a2271c4af89c9065e42ac4368359108a25d452c8255128d018600690af07ce0f8c6e880550c0e0a340f88265042603d468687410ea203340d3803f086e10c405986c11e4214f412a85b103be155c33a806105ae253c4ef89ed11ea0b0c312854119a10b5e008843107ca10dc2ab8a55065e1a944368879110a1dd416f82d706f2254a16bc32f072614ec16b86fb135e18944a142df86f2251216bc53b10361bec478862511bd02ce14b80b312c20d644bb429792ce08d61ac897c816702cc4b1835912f102ce33c832f034e1b2c1f08587215621b443a886f10f2221441787c90eea166c1cd823512aa3cd404b80b304b625c42ed88a0846b0f6c1c683bf06b2224c4b586bb1f561bdc29f85390bf5084e07a8d0d001a1d043a88055007e0f9c1f18991132a084c303828d03e208d44c582971ba242bc4c689571ede21b443788450fba1f2452c8f35127e025c12a816512da04241cc86bb069d0a5e01f898b03e234340068751132210e400b8af7120a14f41998ffb04c621d412087b91e8a263211ac00d07ce0f84110c6931f11084e07a8d0d001a1fec07a8d0d035706ac0068439002e074e29e8260835700fc491800d002e1a4c34b86dd1316255c10d8331194e07e41368bc081eb00fc0068439002e1c4c07a885b023a36c40d541a98872005c006803f10b606ac08ecb271312264439a898e81eb1c4c01f800d0d1603d442f87f7020d03d6006868b17160034345803f0e26004407a8989023a010a07ac68b07ce0f9433986c10e263ec41098db11f9a2d1c1b68aeb1241033601f800d01ea03340e98b8b0352216a109c85f002e36c47a141fb80220a5c02141d3807e00345c581078a5e3ec44c440cd81ea00341f383e5058201540b181091a1a033401f800d086e40bc08387510e8226444be89ed071a1aec1a787df110e1be429b839f01ae27020c6c2c705a224c2083c03f086e015481780f5031a058c084800d08720f9c00b83e5171619cc35a8263020e263c4bd89e9071a0d3c3ef88870df214dc29d80d7137d041e01f83e707c6041c4ca896d07320d3c3ef88870dee068630c861b1a4626320c6c03f001a0f9c1f28011131219cc360897506b20d6c4af892b204642bc02140cd81ea015401f800d0d42063468681a117161db40b1816703a603340848097125626244e88607065e0e4c29e86eb051a25d435a81f1069e1f843e588711e6a42ac4af8213138d033602a80f5031a34340d0803f0d4200345c5876d03f60f9c1f281d3019a08841608920844324e41c98167012e0cbc006843706921aec8178aeb204602e444d89271e523e34064886d1252221406b85370df1033602a8167012e058c08480f5031a34340d0803f0d4200345c5876d03f610dc303853d0dd60a3481786b503e203343e487df1e6a08841c6834e844300344aa80b9215e084c4b8890312ee19ec1658aa51b3d0336197888710de3e34066898107261be429b853b0407035c4b940cd8fe2221c006838d077e0d6410182211f5614ec066895c844325ac05c89b6840720dc06b85370ad907ee0068b8b1a1a00fc21b899502c604240e989230c0e14f4375902f12da1ad41cc834f0fbe221c7d581f38a6e035c07141d383a62edc3fd82771901074e3fd826d19290636350818c8343003402a803f0b9a02d481180f507ce0f9438981d3037e26144ab81b10cf623947b3896d02ce025c0d081f115da0a3436b867283a7003401f85cd204626244af81af11da3d9c0e4c35912e906de4c58957034207c40fc828d124506ae795825c81eb01540068697002a1a5405ece1b02cd015601f800d07c2005402a85cd03c202f438980f50cea1a54349868b0d2e3b2c36e813f112e232446788d51182027c6128c2f0b2e068207ac1ab007e01542e6800d171602f438980f5118a225c46c87fb0a7a230c0db81c90a6e3eac446883b0ad9072601f88c5065a0f941f180d7096e22e40628541145d06de19688d91196032429d8a2e81eb02f401f805503c200341f383e501e906ae05e803f00aa078400683e707ca233407ac0f50ce502f601f80550b9a0784006843707ce0f9400a8d0d017a262446681ab031a2e2c3398fb10d82217c08f890d18b20b2c6f641ab919a00fc0f080151d9604fa05ecd0d007e01540f085cd001a00540e481d3017a06dc34586970356216a0dbc727001a06345c58a2511b226dc7f481b683a7343402a800d07c20f9400a86950946063443180ba8393343401f805503c2173400683e107ca00540e481d3094602ec5c581d590c6216a0e9c8a3118a005405e89850a1e027461541c9807e231400680150d2a1a5c76589f1130a06de2878c2a835700540608fc10e723cac4d988d512ce253c28780a1058630da08ec03f001a343408e8d0d007e003414b8b8b0a5d063601f800d023b2e2c42d40ed84aa249a02ac10300aa00540068eb1007e0f9c1f280ed0ce61a5434b80c1027e231446688d3020f06fc1688c7a81db005421b8055023e003401f8439002e03b468686e91b62358c12e8f2b10b503b600a843700aa047c01f800d0e26))) (q (q (ReplayFast.packedGroup 6 0x1044b389ed06b225f47b3825500e6155c47a894f00ca1504161827b1801010600686750856015402e80b5037e0cbc352886d10f222143ba8379017a0b7c1df82cb019a01044b840cd86b224044b5893b1fa61b944704041886e0f84218893d120625dc4c080410dca25bc471855707d6150466f40bd865e06fc006842b00aa017405a86a510f21dd41bc805f07ce0f8c7b3825505ae237c6e88d27059623fa02ac0bd00aa016411b80111b2e0baa05ec0cd017a015401f80110a9224140df80591b2e2efa066c03f001a262406680ed0b9a06d44668f67204625d44af803f06b22622076c03f131202f402a800d01da257c09f86750d261a2c4e381b7121a07dc0c841b785c60db44954191856e0db40fa82d9125504fe01f8989001a0f9c1f286730d820722076c0bd00aa00fc0068697171603b432981d51a1903b605e800d0d2e00fc4c480550dd22e2c4e88393056e0f9c1f087130ea216b44e68aa3138d033601f8989017a01540068011086201cc06686c101da12ac12a813f0d2e3ad429e413f92560db44af40ed801a1b0401f898911da10c4008807307c2005c0ee81df2046257c1b6892b05c60b6430384590432251c53c89c6819b005421b8121019a2b3481788cc819b25d401f8989001a077407681de817b005421b800d00c2343401f8079017a385c36080cd024210c40088073027e2b3481788b9177e06bc462413f807e07740ef80fb04b503360068055056e0184686803f00f202f470b86c10d6a03344ca896d073226544c782e121362632066c055017a0adc0308d0d007e01e40068e170d6a1b0416f80cd12f62604170909b12f1033602a80bd056e0184686803f00f2003470b86c1027e06fc16f876d06ba0d641ad80cd03a6234a066c055017a0adc0308d0d007e01e40068e170d6a1b0409f81bf05be064446080cd113e0cb41df87ef110a06ae4b5819787ce0f8c01e86f71276186430d8d2312c503360e180cc8323015405e82b700c2343401f8079001a385c360813f037e0b7c3b6833d1f9a07c40c89023117a42bc45d82ef075e087c3db419180aa0184686803f017a1db47e6801119e904fe00682b700c2343401f876d131225d416f813f06b2257c512809706ba233481189fd115504fe01f8989001a17340da88cd01db408c1ac895e817b01540308d0d007e003400884310e7e2e2c3498697032e02f44e689cb12be271c197856f10da21e4422877506da0d64495897504aa01d4177894706f23ff40d385cd13920d1425540bd832e003402a82b717161a5c34980611a1a01e435e85b10e7e06fc05e81911366256c4d68aa3071e0e341b6894301da25c205ec197037e003402a8b8b0d2e018468680790d7a16c400a813f017a018424a8d0c827f065c0068055056e2e2c34b869300c2343401f80790d7a16c439f8437002a03040ee811b027e346c62c88d5119e230c1a58aa28323065c0df800d00aa0adc5c586970cea018468680790d7a16c439f8011002a0ecc0c887110c320a9c0d580c1036e04fc15788d311aa230417a8f6c836f003435e83b30e2200fc21881e1053e355c1a282ee8357035c0d581c309c906ae20381668323065c0068055056e2e2c34b869300c2343403c86bd0b621cfc00a854f032202f400a81c3030a302a0c8c537002a03040d5813f030a06420d5c8d5119e232c1978aa3061a370a0cbc00d00aa0adc5c586970d2619d40308d0d007e01e435e85b10e7e26244c78991130a262c4ab83290ade3db443688770c3235fc41d80b90a6e15b40d385cd019a34bc46240cd81fe059a05cc3e507c61c4478d831b11ca12dc800898680c300fc00681072006047202ac00d01ea34343fd80f51a1a00fc05c80cd00aa00340d5828d05ca018435e873f171611642d889910cea1a5c4c28957036e025c04f825b1145018621c803f00c202e44c7843119920354078863110fa065a05cc0b900c2084c0be8cc885cb00fc07a8d0d00c200343fd80cd00aa1b047b3853d1c2e077c57b83ad048a34ea0bec03f06420b440be421381ea343403080cd034e00341c6835904421fec1094221801a1a4c345869712c2259c4b282d11545084e1ac800d0172018407a8d0d007e1bac35e876d1992035458782d112c9074e4b29023144a22c404b89fc817303d4686800d0872005c3fd80b90d2e074a05cc06101ea343400687fb019a069c02a801715d602e43458f010a7a086c10989208173063401f8d0d001a2bac3fd80170eda2e2c349821b0166084c49680b907222a8a109c36d066225942f78960817324847b388dc8167259c1b6893280c303d468680cd00aa003421c83e7002e0f8c3a88741042601840598dd1017208841304241816a3dbc35282238cf6256a110c03f001a10dc1f2801108623d9c0ef8557016a2954111836d12ce25ac4ad88e10442257205cc1a7007e003434b902306723b9c05c81df1b7208447b3809705be0904172897d154625da172c35b15d224cc493832d0a963fda16fc393071a2602120c1a7058e0b0c49989271136246c79482291e960c2a111c9331272249c46e892904430cbc40d40b3971e0332030c00d07ce0f84110800d00aa181c14681f1042603d468687410ea203340d38439002e018457b82190a7a1bac13186b5048202e405989df13da2454111839305963cf2059c32f0166) (ReplayFast.packedGroup 6 0xb8201ec6bb07320f9c1f1803d0dee068449f402b808200ac01f8055001a1c4c030807910b6264435e8b8b1e56366c34a8697127e262c4c28957010602b448281f7219902b602a803f0e260034030807910b62e2c1f386bd1b36262c34b895713223cac49f802b07c637444c6822509f621b44228d190c321952041c98b13220f9c1f182b7057e24146e8898d0cae161c11286190b7a13ea03cc0610e2600fc02a800d10be07ea015c02b001a10e421583e7086204a202ac02b007e003421b842b0082015429686951716216c211808280ab0f9c21c802b008210c4215800d077604a45c1805500be35cc03c8d5f18ee0aca03cc3bb07722e0c4fc827f0566165c639405587ce10e4015803f008210c4215800d0252018438980170022005402a807910b63cac03a82631ece37e468d8e83039a1ce42554079801a005c42f840480ab01541f38439005600fc020843108560034094871307ca0a3403c81a915da1a2c3578673168e1b041b6892080ab0f9c21c802b008210c4215800d025201541598b83101a3422041c3e7087200ac02084310856003409483e50d161abc3398b470d820d647d4813e80f33f346d2405587ce10e4015803f008210c4215800d02521c4c00b805515ee2e2c202885a80ab01042a48060808300ac00683e707ca343436f80f680570034015842b00aa0174811805f215e3c5a015c0551d5201e429b803f00820034215805500be01740568995016a264435e845912ae262402986e915561c4c3a08703130a3dbc436887510ee21146bf87890f3220ec2b685670b9a06c4285850711ca153c4c384751a62129c01580b909c2263c4c5864b112a1044685845d025e1e1440484031ffa3dd404140b9807e0354372832080f300fc020800d0856015402e80ad132a02d44c886bd12ae0f941f180790dd22aac389898501723dbc68e84b710ee132406287730b9a3c8c45140b9807e01042158055001a017405689950d7a01e43748741131e262455589850e26255c4c380cd10da21d443b8d7f0f321dcc05c90010c32239432480d506421b942e68a23114501e601f8041001a10ac02a805f015a265405a8607023a01e468640b58d7a1a2c74740ad807e0104056896d131210ac02a805f001a10dc21886ef01d6181c0838d0d017a1b74444888d10e220ec06b855101c602d2075c6ef007e0104056896d12ae2624006843708621ba438980bd11122234438883b01ae154407180cd0cd202d206bc713007e01044ab80111ede264426384cb008902d601f800d0856015402e8cf701ae03bc05a8d6d0b9a324206bc3e119be1c4c01f8989130a121c2b68c3f01fe1732066c00d0dd21c4c01f86eb0d163dbc4c840bd8d760e643778fd30df207cc47240ad807e2624006842b00aa017c02e8439086e0f8400884310d823d9c12a845900e6239449f898b036201945fa814d1a3626542ab8bd51d5215046038c190b2e2fea020c00d0856015402f805d0082257c19180f5015a1f3c4e6867d0d4a21e43ba835912ea3d9c12a88ed128e06bc1bc40ad839203d46868079001a10ac02a805d007e1b047b38e1711da06bc05e4041801a10ac02a805f00821c4c39387390e7636c44f4907f13c901060df800d0856015402e8d0d00f2010435e87410dd602b419180bd06b20034215805500be017468680790d7a1bac33a845915561d0439f81bf02fa25f44bd897112ee3e3455188771eda0e3c41d8619127a15b429b8b12817b00343a0842b00aa017c02e84390692346c12a817d1e0e05345ea827b18460bdc63940ad801a08841c8838d11c23d9c4aa404180aa003402080ad0cd21ad436082df017a27ec14b80eb10da2214066835912d61be47e985370a76238406b895c819b260437c85370a8214ec10188e2817b02f40068041015a1b0416f86b5037e10ac02a805f0f9e03b4066835902f90336191800d0856017c3e782df037e0f9c1f183bf06b21fbc4bd8981110a033437b40ed92ca227c0c882d11fb502f60068041015a1b0416f86b5037e10ac02a805f01da1f3c05e889f127606441968de306f102f61918359017a378c4bd8981007a24f20c8c1ab12c903b600680ad0d8219a402081bf00aa27ec14b80bd0fe621c4075c6a51ede19e40758960817b0de449d8359127902b60208d0d00f20034215805500be017455586eb0cea1a2c05689fb037e02f412a82df077e1fcc43886a5052d02f64fd80ed017a1fca076c3bf06f20e4c4a940bd93f621c43cb86a51366259c459809f157902b615b8d0d00f200fc006842b00aa017c02e8e170cb2010455586eb0d1619d40df843907ce004421883e30086374431d84e504aa324c4fd803f03be035c29b856d0d4e0a5a020cd0d00f20104006842b00aa017405a8d0d037e017c01f83e707c61ad436082df015a1db405e832306b205f44bd8981077e1fbc442803d0dee24f4066c6190c36348c4bc40bd837e25944ad896b05a2065c444888f103e1dd41df83091eee132c4ae40ad801a10ac02a805f00ba1f3c05680bd06b2259a05ec6c105be06fc197824110da21e4442877506f20efc16580cc815b0034215805500be1f3c36082df0d6a06fc1f383e5002210c41f1897d12aa26041978f6f10da02b44428dd10df214dc29d8a5512e50106006842b00aa017c02e8437002210c437584590d16)) (q (ReplayFast.packedGroup 6 0x341f283e30d7a3732041cb1f00f3018401584d90982136c03c832d065e22ca03cc061008200f4686802b001a01e40418693013a275c45689bb03721c8451189db0f2634b479588ef1292305c50989d281070184020803d1a1a00341f383e101061c8486389d6813b1a4c34b8960810700345c5805513b501e603080410056003403c80830142027c44b8ac706da226a041c079012e1a142c980410056003400b808312ce22cc34b809d11aa2b1c6dc83050672085a041c061007a343400687210d5221dc3b98083015a27147dc895c815b01840dc8a2a8107003444f8fb9116d01e63428061001a01e404186a910ee1dcc0598b8b0d2e2574056889e816700f468680610e42271445b80ad837238aa041c061008200f4015800d12ce27044598697037203245c580e713da1e4c3ca8d7f102e34c42478b330a6e23d42828585038e23546d88373126501e60308041007a00341798079138222cc0dc80c9146207e411f8933122a181c7bd40798d0a0184020803d1a1a00ac00686a910de21dc40b877306da0eec1b7807911962b1c4944079808200f400684c3144614146d8889a80c3010401e8b83005600fc00681bd1322018433a86950d261a5c4c2898b12ae0fac19489830982136c3548987114621bc064809f102e370c54684c30a6e069c282858480c300fc0068b8b132a01544c58061007e010401e802b037a264433c8d0d002213344c284c109b6261c451804308ea032415e84bd046e370c4368be70de2161c3bb4061807e01544c58b83005600341f083e50022260c1f589850a46374c2514055808200341f390c880832e0c015803f00f2020c4c58041099e26141f5878e808300fc020808312ae01e44c58055007a2e0c686802b001a2cbc4c886bd1a5a0ca403088e5130a0fac4c184c1130e032c6e185371b7e2814386408380f20154020803d17063434015800d0e6e0b4404186bd1a5a2e2c030868b1366259c4eb88f507d60c8c0d78391134613044e080cb015a03c44ef80b7129e02e405981f9016a24ca05cc967002e086c05ac255046902ce0068b8317161a2c4eb83eb086200440158d2d00e602cc00580b4816f089430e8daa816b275c00686bd007a10ac1d882d50e16017c4998e890bde2f1a059c00d005634b401e8b8b0d1623d4218801100e62fdc6398065129e0ec467440ad80aa00f46868737001a010403c808317161a2c4eb896715ee389c48a4083807a34343928b83005600fc59784cf02d501e602a803d1a1a00ac01f800d00221a4c5c58b2f09ba40840214055807a343401f800d131e01544f2872113d201e43498b8a80f300fc4c7800d005600f4686805513ca1c844f48d2d11e61af4020896506462e0c03089b120aa268426089bf0196370c29b8df906b225ea030c03d0056003434a85230dcd01565c1802b099e02dc006802b09ba22c401e84cf13621a2c0208965007e0f9c1f083e520420354489823b0ce607c40b8860b1659010601e8d0d007e003434b8b8b0082263c4f4872110c62792020c00d0d2e2e2c01e8d0d005600fc0088df7165d00f6006802b0eae010405a8083007a02cc197871301720e4c02a83bf036a06e403c80610cf602f41df80ad019901563f9887100a9020e05a803d001a00ac3ab803f010502e605a803d01660cbc015800d0e861d5c38989e905a202e402a88790eea0efc0da81b911b2408c45b405580aa02ca05cc00d016a1a5c01e802b0e860f9c1f282c105bd02d6059803d005600343a187570e2602d44f4896b05a20d644c080b9072223ec7b3836f11b102e67b788790eea0d644c0832f077e0dbc0d788d91ece23ea05ac00d00561d5c01e80b5031a05f4168835912c902d601e83930172031405a40cd819a25ea062c03d072602cc197802b001a1d5c38980c512f6033477b83be819b06d40d788d31ece23ca062c0b30cfa00f419780410e2602f630d8f6c816b00f4059832f005600343a187570e26255405a81910cbe1a9443c8775077e06d40d788c11ece238205ac32f1112223c4388775016902e601e8393016600ac00687570e261aec1ac8965032e0cbc444888f10e21dd41ac80b5877e06e444f86a509a2088a059c03d005600343a980b512ce08d401e802b001a1d4c05a80410eae2794168871307ce0f9436080b304aa253c3398693153a275a05ac02b001a1d0c3a989ed00821d5c4f2861b007a0b4438983e707ca1a5c05a82c112f902d61c986bb0dee223c3ba80b506562454857835b12650106015800d0e861d4c3ab804105c2277a05ac3bf06ba06e446a902311650106015800d0e861d5c02082e113b902b61df835d0372234c81188b081070354857818c80f3036c268889680c300fc0068335204608ca02ac03d065e0152020c03d065e00ac00687430eae1c4c17089e305a20e4c020896300aa21e43ba83bf036a06e44689023115d015638986aa80830cbc7b7887906de0d643ba88d112f20efc7b381af11e100f601f8713001a00ac3ab898f0e8626543a9899107ce0f9402086730d8225b401e888910e21b6421b842b002a3dbc4ab8add130a036c02e88c5023e160c5664041807e00ac0068743132a1d4c4c88757131e1c4c34a86930d2e26144c589570ade21b443a8845110a20bc01e896d008226347fe893f04aa248c0fc8840808300ac00687570e86) (ReplayFast.packedGroup 6 0xc54018869b01c60bcc0468300842b1a2c10e41018c86342a07bc21501ee0a1c0804215842a086c0074215801e169c30b87c282332d5429a8bcc801f003c22980498bbe0a04309400f8516003c0248c0900ee406c6a1410597c601f460a4049850e183c2d48c2d0491003e14080770c1e003c74885a90b4e3ae2007cd59001e01dc1208cd7020a012412e41059ab2003c1208cd700ee365c12e82310605012608c87be801f183c2d386b3020a0b2403b860f0b4e1acc189870f062a408443182b5042a003c02484d905fa0ac411f42c188523e7a158c2b105b20b0217ec25d19ad0bee1ab8e4482d70a040b540ab888e02aa158c72f05610a5e2228296835311240d442f988a635e217ac6511cd50bce34b8f2485df111c65d41ad804606b2030c44700c10b9603b8eb685c701dc75942e1809e205216fc449214d03ae07581a484371f0c63f821a85b30ee41598b651bf21c645b342b387720aca16bc47b01b10b2651a82c881b3036425b42d199ae2b8c5f242cd85a20b341f78c9085ab07cc7d98bf285a321ec64c42cd8ac6157c64742c9a0420bc2163ccdd0abe337a10ec8631bc20872160ccc50abe331a15ec6b11bfd0aee631823a85672d1459b836516c90ac639d872316d90abe5358a6114ce0d7c53142a783b242440f04297803e375212fcf8517bd097612e82c9058e0aec58d425d84ba2bf41618b0484bb0b441628afa84b709646508b4a84b309641b8836516850966598835f166908b65ef822d19c1086e0f58281043508161028018837f06fc5ed81471749095e72e8bb48493002c5ef41cd97b607345ee424196d228745b182cd0e522daa11fc23f04822cf41b68b5884830dec1ba8b34847f2c0458883711605067e0cf807280ef38d403b423d981a01ec5ed423b840639145ff4207840e301205bc441016d01de7548076846b40f418f407780ee0baa05cc141004a0bdc7628487017101de75480768467040c20c817f1c263a8c018802f04a212dc53641f7994a2ffc5e48cc7186a07dc62f40b79bea20a405b422d99f234348318d00844b121c51041b9982206266808c6902f2386203bcc6300ee06e40c4400785ee050c00341c390ae07220ccc4151cea376c01d8d4683132f4c66140779c6a01da0bfc41909262a2a07ec605024d01de03b8ab100ee0a2417540f78496070a05ec08d01fa076480c817f017901de0c484710bb20ac47cd8e3300ee003c0c080f70c1206620c4c3fb0372089208dc1890235027617b8acf062202743bd40cf888a033a112cea90441088e09a84b084432f7c608821f80fa33220ccc2b1033238cc68d8bb883c7114c0ac860d03c638ea10cc48705ee001e00380a8842f02045e6421398b202045d74211994a01fc63a420b986a01fc6144207974e2f32101c3570ad507ee1628d3683f3007400d8c3083ef09c4222883283eb114c182869d0dc614ca0f9c173047907760a18131183d07562bf8ee91c8203ec24d86e12125029e0c080a683a702340a58ebc83a3120c2448384839b157c5f2400b801633820e4c08d0031071e097908d18f5070e24d8cb8837f050c77a4127889e049a036c45309363b0c03641bd8afa3d7a0dcc64f053e09f4316900905da33ac1e083cd1aae18cc2368d8a836f040c75141b584fa0d4c12f400185ee050c00041af855a062c85241ab82d238720d4c14917b1068e17b83868343053473c41978da613b4127413f99d604fa0c8cd610832384c1078d28831b00840a3826705ee001c13382f71cbd05f62288f9a82e3115c77f416b83d602ca036c57500da37ac6bb413f853e402468d8632819b11b427e85e3019904be1db83bb19ad04a627f8ab6823f1784742411d866e0bf208dc4b317d5041e22b85df0506184207bc2b104b903d60a087eb1ac903c682b8ced06763faa077c419093e03fc6ec804b1cd2084405f40ed883203fc7348e0c801b003417c40eb801a39c206cc00d01b1039e00690ac81c7003410540db801a352a06bc00d1c0103560068206819b003421e4019801a0062065c4191d5d0326006802d03d60a046a1905b1ced03167d7851c815f09ec144907d001a394c13f90a903d6017c82d842f172a3a041d486690cde215c2d680ae817b41ac72a40b98f2202a205bc4870a2d02d6006845500be11bc279825710a102ce2ef8a42815b003412440ab82921532053c14b200902861168d8c813b1e3482f409588762902041c5031c8d01e634c841a80c31b4c28c4055801a023408d8d7503460964738400181560004053404186720844816403f9812406a01ec03d007e01f4641803517e500fe63d803d80f602045ff8d4d197900ae84a8e14802f1ac442b4015806611a420b840880230c5c435400d80c2010401e8d0d005600fc00680150022136426684db13661c844db8d2d1e56144c5c588e912861a5c569857903ae37e45638aeb12e1004601580111bce00540308041007a3434015800d002e26cc39089b71a5a3cac289809d11d2250c05084e6802f0c64015401588fe018401e8b831a1a00ac03c808309ba015400a8b850e42268c1f589d6802b01e4006802b010601840208017002200546968f2b17161a5c056872d12b207441b78094815b00ac0208513001a3cac696847f1706020c02a806107d61eac4a480a182062b4a02ac00d0d26015204ec03d0056)))) (q (q (q (ReplayFast.packedGroup 6 0x10743d887ff0ba637d40818a0901ca1e4c3ee811d19de32c46208f7518ba3c340ab82bf17ad0476032817b02f22ca41a782551699041e2178ece81cf11dc06c40c797be031c01a8f84818f031c02388051a022f3466e8cdb009a09bc276845b216e00f40738ca9003a041c3bc81491f91041e276901f1c6a3392073ccdb07be0134439908519c9031e02380c7006a0aea063cefd216d0186019847908ee08bc00c40479a12011c680806110fa031c7278dd71a6605f40918c4118d202a4608808703f633ba030c0470832125c08180e71a66318c0c88e371a5201147098f090926164c01880d9206e13a42ae8583196e33fc0308c6e8203112c2238bda81cf011c063c2a304bd0046008819e808f011c43e841921162a42054c4511dda40546b08ddb018e1622023c0470152340206acefb0faa31647c78c2881a713fc56040a99ac2099472781230832125c62a80b1015201fc0cb8c8e815302a460640b1883234a471b8d611c9e00b47268ea3041e351c7b280e7016242ca023c04710860bea063c20f0331011e17d8419211600b408084191a02019c02380d507e9011e24b849f195621f420c859301a613b422380c704da011c5ef820f009a24bc7da410181ee0bea050cd8d0142284207bc41907e603562148fa481a72f6c6478c3d19fa09bc09b8400818f031c5ef81450411031e04d8d4110b21e045ef81f91f9102a62768bf317de04ec369824e813b11fc0a1809c814f3bb41fb84291be6384204fc01305ad026e134826f1785021601984bf01a60354832407d9cda0a4c251406d88920872028c0cb01ed01260bf85a1024d00fe3898077001e00fc06380491a0a32446638643077a01441ea806d02aa29fc3ea8139187d01b622b828302d62c141338cae80a33244166858500a10126063803f001e32445ee8081198d00fe04d807d018e026c22980850ac6003c389807701521bcc01f83d5025e012404f8bc900f601b204fc7130c862d9c3878e910d86029a036c13d0e2604bc1ea84f900ee2ffc036809f1d221b0c7f18c1b1565027e38983d51506054c2938a2d186a09045a984dd144a027c501406d80ee2d6c3878fe307664292024c4530e2601dc50f8b5b16122d9c3218bc9027a09c45418049194900fe0078085018e02a437985630e2601dc1ea812f007e2f245d7864302de06240368b66807f003c042809b018e00fc054810102ba099423086f30ac6111400f80570ef22044809821318bd040605486f308a61c4c03b8a1f07aa04bc0718b66815301dc054409f813e2ce201fc0c70136114c042800f0e2601dc6728cbd0de6190c1de810107aa00fa080c2171979031e1448059018e0212024c5270091031e7e38bde813702142b1800f0e2601dc2c2809b00a20f540808ea9018d040667e86431989031e1dd85630e261b445ac8dbf16b61bcc054ce491999026e144809b010a04640548059047902a605484610de6158c276814117b22094408854702e6016460840a980ee33f45f1821b196a01ec7438c148137021400787130b0a01dc0548289013502a62b18713197a339432183bd0de6062204dc059040d02160078c92807f00fc5b3407d88a63a9a036cc1b159501461ea812f16ad00fe1418a1e801f340403e808508a608fc01f8643056e1bcc007871300ee053c64581810fda01447798aa907722d9c2df83a107a22d041a0806d0136283a036c07704d601b412a90a480fb0214229823f007e190c3898077018e05ac054808508a608fc379803f0c860ee40b58b6702023c445548baf025a01f2080c15b02b22f0c5d282f7023a2d02063c08508a608fc01f86430de6003c389807704d601b40b580c701531c3c74890830e1236fc18980a8818f0ee432186f30e262d9c06381dd09fe28e45de40c7834e2aa40e781c5141e2b8406384ff056e0f446d9834316822e5c33e8a96814f36fc18982b31e0a1832042c0851d520462042c03f0772021411f8643056e1bcc007871300ee04046458bdb039a13b439e86d11122209c5ec8515024606fc23f80a701f6030c77985bf16cd040632186f302023aa45ed41018abe1cf4448882717b2095c6c090dc810b00fc042826b20c633e2054c66905fe0aca042c23f007e190c3798cdd058e1cf40d48827112100fe01f8cc880fb02145d2406d943e2c6201fc059001f04040368c0f198e01f45ee8d73198e1c4c0078caf04ce0ee403b8d050c860a0c083803f160901b6754806d1821009601282f7010e0744054406d80da072603e8bde80db08c437981010e2601dc65e8bc9001e08cc2ef806d029e13e40ed80d7030611cc387803303ea072407c84a103de16cc0f1406d80da07da0facca504ba30d20edc4f9029e329403b8e2103b607d461a8ef302860bdc534423382021c4c0078ca5179232f410d8cc48463040403b81051999041e22b82830bbe041c30981fd0d8236b20c4cb8d21062d5a080cea902022f7a036c57f00d904066808c110e26003c080807719c208cc11f86f308a608c42228189049210440ea418984e20624620825d829e13e417b814303ea29a211fc0771a1508ce389800f196108c636187091b7e3a82080c713001e1c4c080421d803a09c4825421b84e2418a080c22d196209c45ef40f798c608ca071c1011991003e007807701ee1f0c1408d4307521efc15a8ba31dbe) (ReplayFast.packedGroup 6 0x340427680399882051c684880d0da60892013c58302ae1f9c629802703c10076007801d0e2600ae32e80770cb50076670825f1dfa2f7c12f801d005609ac6e484110192347a015c01d00ee003c32d825f023218f41358cf9005632c400f8c41028a41146fd8b5f0efe1dec11b87b30f1a0862015cd0b19f2160c7638067003e01341ee8103012e40cc5de8e31082208dc2e5903b04ae015c3bc87d71962175c2ea801f00ae1de469c877f0f661f1c14b848105be1a140d38c690eee1e4c43680e50d4600ac16983b503be05a46138f6880570b0c310862313fe282c3a48a0c803b003c32c8e3504bd003e664802b001e032c01c802b001e125c1518bf9181a3aa45ce84491d522e7400e844f0832049c7308a8b0b26027201cc00f0072032c01540398056003c0318051052201dc01c80e30772040c7518e1300623b34128840b1635014603b8ea90209003e0078ea90055003e5ef802b00720144007402b9a1200ac03481910056125c664802b0832040c73480691c7a384c07780390c8a1c4c37481bf04da1b3c1dc8aa7162e2d940b2820f038a0f4484a835107ee372c24e850080d300ac01c8713013635cc3748cc900721b3c389864507722d9472781cf1ac238dc20c8e13093a124c7848edd14720e84034409b9992026c01c86450056125c38986cf051a1ba458b4095888617d46fa402b99923424670802b007219146b987130dd209b43678b1704fe00e4322802b1ae61c4c37486cf101a0f645c9402b839200ac1068c128057072401580e9173900ae01c86cf04da191440281c90e2600ac2338095017a02ec608803510ce30e463087c519bd02f62bf841702663ba4720825300823b9c8578214812b105c08180390e261ba458b828d1cd22182015c03904da0ee432281c9017a00ac04a8c05187200b415c8e3319c902566a68c10805715fc01c8713012a05642578ee91c82126c7638a01140e2fc40988a4914fe0a3419b802a817b00e405e8ec7182102f6389822c817715fc20b810300721c4c0a782a718e2012a04ac10320d9023e07c8419093e12340778e691f2100e6664808f1d5234340478039012a15ec6b98191020610647098ea31a5208ac81b82510b6e380a04ac08f1ae600e404a8cf919c211042bd81031e2a43746318ec719c202ec3658c4119de0f746848c1118d209b4027845f09de17ec1128d0b023a203205dc57b02063c5405e876b0ede1c1c35880ba817b0f141e580bb988231a442b810f0822011204ac1030af61f9c6b68ebf0236055c062818f085210bc0f08c531c123954114822704c6346c7648f3315861d92047ccc917be00e4028cec71f0900e60128ea9004a00e415182d10b06014201ccd0d004a023c6648bdf00ee02ec04a84530dc200e485b4095817a02547b940bd882e40cc7b940bb8b06105c03b84450176114c37081d5203a09ac0dc8039882e3a9401c8d5b107102ee51e8f85012b105c019846b1d4a219c7ca8181081e0aa4814816518a5023e0128d0d011e33846648bdf0b06114c370901d1dd2040c0ee826b012a104424880bb0b2600b41f88b5f08fe14ac275843320920e5c03a40bb888a06e204ac6e108a604ac04a80ce811f160c081808f017604640b281d902d22f7c664826b1c3102ee0478ce10b06040c1108181005a3d340ef8071214633240df8bdf086609ac14b80cf08fe164c1608e8d0eaa0954272809f0241023e05e8583020601dc12b80bb04423c3c6e4802d0b96031c0ef818b030e3a548358fcd0d5a1ac42698251017e030c114808f205617745d58f52818f0f2c0e2807300e210a4114816b04a1030e0168f0f0b06040c0ef818b030e3a548358fcd0d5a1ac412880bf1f2e08a4047811100ea19cc36b82c08177160c08181d903c2314c1e288571caa38bc20880bb1c1241ac0d2822900ea10a421a8ce117be030c1328a5281870a5c067847f0b26030c7f5860c81770c740688251040a02ea05ec08d0296160c08180bd18a63af2062c15701f20ffc02d40a99ac209fc05485830206384c20c8ea31e1200c481b80e68147006c27140878b0610640818e131d463c24018802f01ce38245d686b103c2215c128818301de0592012c0251991011e7bc81a4804b011c6708035004a304c0a48136804b05240638d01006a03145f9823b0faa11541368efb17de017c5f88edb0f4e1e8c3d987e90f1a0edc012827f17f1009604381250b2e0bdc10080a3070207940f380e101be0d341a580250ee1031601a807f04763bec3ea8c2908aa09b40ce82d500ba017c09180d50f4e1e8c13f87b30ffe08446a7859705ee104400180c5059e2b1204ec09d17dd05260638035028730446b981c8826f01fc64a40c7818e3422097ce81025b19a433785ad0b85047613f81eb2152394c2f2805f02ae05342148e811a3619a453985c281cf13ac07384e8804f074c75e83c5004d031e0238ce119f219ac6318d01006a031c08e8c11025e0b146778d0d0206160c0968f750f0a209c04890a1188104be276846308860f7402790850da609b468585e504fe07ac7298b17029a3c7208ecd01006a031c0238c1104da047416782c519de32c468681030b0604b47ba8785104e1ebc3fe80911e1a353c620815717ad04b60b4817903b20534634411d8da609b40d384ed08860f741ec880d162a426442788530f06)) (q (ReplayFast.packedGroup 6 0x339c64a4015802a00ac0208015005600ec03b802f1a06007463580150056310c0238be11d761e9424b804b0efa33ec6598449010d011e00a802b1c96000a017c015005600bc020ca4b000500be00a802b005e00ee07d849f0832384c6ec8e69008202fa017c0a90076014c00e80150056018c0b2827704ae01dc0818003083206dc7848055005e1ba40628a4d0e0a011c0eb40559e92000a025ca15000500ee00a803b0005007600a80030056106400e4033889a33ec7098b61092a01b4688401d805600540818f09053e387c1a882a0802b0054015841900aa141400e804a802b0054015804b08a200ca025c04b040501560158055009600ac24b80de80973d3c01dc02b1c962f7a019c41901b60fcc066811e803b315480840158066005400e803b0a0a014c025403b807600ac02ac497191d00ce015801d011a00ca00ec01500a601dc0158497007630a46488c950202007403a8c59110209bc13a80bd18f5007601d8c29002a00ac24b8c8f028a014c03b8c950832018c11d8167003a09dc369877f0efa15643f48d5105de10b4217829f0a363cdc1a481a318e900ee03d80158056005424f8e37002a02a401d804b8056058c076403b811a00ac019c49f01fe10646ec80bf0082012a00ac05d00ee00ac1eb801508a201547314015802a12d42528469005638441eb8033082600ec054807700c62e945dd8bdd17c22f6c09d846302e613b408085451062209c0e587e317ca11fc11d8a3b1e5a066c053806680bb02a45ef80650056114420c80770416017c02e8265024602c463d8c91192a323c06381968163099403f8ccb198a331c36984ed1f4e093c415863d0fd209fc01287a1042102861aa85a280cb00ac71b849d09261064694845100ee3bac808805d060a39942db80a10b1a091c06c8313054a0bd435982cd0b0a13a405980b100c902ce089863904b502a624b802b80ee00ac00180a9005700ac0418f4f005502a6054802a807b01ec642402b8056000c01e802b1f7a2f7a015cce10056034202bc0c1184202cc8168aa080572f7c015846d0196119c2f2829f04f6015a065cbdf007a0544728402b80ee034c5ef80e10196324c015807f198d00ae221802b00ea00f407f83dd08c62e8406f856109da01fc7d38c5f104a1e0c69c841d044604342e78005069201ac3f2828f0422387c785862e805700f4031802a81c300f40318a3d005601d40ce80e10ca2161416686e915aa02c606280b119f50386031803d005609ec09f8e6681a700f403187d505d500f603b803c810b001c657403d99c2021401e80851a1207fc7a74085810a034a06fc07f198903562c9809481a7000c068cc9300fe3322042c0851e6e028c67c40658b0a0b34592806515a902167b08bde80eb01d404240cf84da09cc65240cb992a01fc66540c78c7a191401240c58d9e1b4c67f40c3901a3382055cd53015502f679b8c74817716c407840b3818230847f540b18da23442054c053040501d60b68074806b092c13c81eb006a022e045905b038502962cb8f0d04e6423a051cc411962001c6844023828e008c10c409f890e06b204ec44705c1026e2248f58811f199c1a74087837e201a042c1f319210076225801c810733840ff8d0880f309dc7e4407582e6319a01ac1eb04f2416c01a829b053208d201ac1eb04f200d2018c443006101a613e8eab05ba02ca01ec0030079019e3288d690b8e1db2030c14f16c21bb2003c273090e051c003405b82c2394202bce670bee402202ac4691c221704019841510fe11446948f9d0b5601e4030808318aa0212028c46f1f49013602c80b0809309f42ef8e7f024e0124150829b0369010e0818419036e3c242d780f3160e0a6c42483ab04c500e62088a46806b09342068f3305d100c613985f880570544783805b085a0152013c14d1e25007e12181e8803b09dc05140179bbe0294679400f828204d462c400d805a04a40698042800f1b4c22085971e1a001c401842520b1001e2208f571e19000e0018e9b000e000c0078659001a03f46b040078006125c007802b00ee000c08184190b06005c381846d000e06446948039014216bc2db83cb0d62381431d4017801e00ac00180a9010d003600780030056001e20c81030b06125c0db8f09011e00c40178e09175a07840b281850306005c07340039992001c00e8d7317a2001c0268ec719be000c77e802d03d6006404f81af1c6640d400e800f0056365c32c8581048a41ac14087c31bfe003468d826b1575001e00e80071ae62f7a003c01d00063e1401a8453001e06bc2ef82810f860b8c01586030b023ab413590a30255000e00e8d7317be338400e8027001e00ac026826b08a61604370901d003e11140d7802d1c663b1c77481dd00ae1dec3ff800308220fb4095847f086613dc0de80751c3a1c4415481c5057a1da2001cee90206012c11b8cb1003e111480e81dd00ae1dec3c6877f0f663b1c001812b086606ac70c4003803e310417b800707d6000a013c027009b050c00e4027a0e6003a00ecce1003a30ec0138ea90039009e0138ce080730114025803104a1009e00e800f0056040c2c180272152394c0ab814d025a3e02013c01d19f2040c00786590056009c3fc804d007213bc634404d801e00ac2c181030bca055c3f3811b18a6063c1558ebd1caa35741724027804e) (ReplayFast.packedGroup 6 0x164257849719c23534006801d85ee008a006c1f1095e002c24c830500b2005c24b84f9000e0074006401784e2099c5e4400d8016003400b401d89f2035c2ef806f022607f4132801c800f0be40e38006803b00b400e800b08fe33840898f531dca0114208829717bd0036016801d00e20aa412a8ee520a2149429489f5001a09640dd81b113e500760c982ad00e1005e0f68a3f0a4a2c040dd81b113ee2ae40c98ee480270014670801700b20084670801d00b2008c0128bdd1d8a20b43d681410ac23be42088bc91a9a002c01683b70026070406e804480273b1441587e90a0a05042768561016e164c084844102d205d4009826505022f0c17b80b90b32165407a838101121ae4047401382ce177c308861500261a5430b87570eb229f2012c5a50039008e61a8081174900760028059003a00860408cc8803b338428280051a9a05c45ef4019803211e403e400b80162f7c00e8081000a01640018c92803f020400ec00500b23322005c005002e002a00dc005002f3aa46a6401588c2010c012400b80163382007c00500b2331c0ca8c5e801703dc002400980563292002cc11000a002c6b98c9300fe33240048005800a33e2004cf610015001e1ea8a62800b002c00b8009000a003c00f80290ba211940278007002a1b4c2238c3f186213b40134015802a3ef4004400f802a00247de801f001e00a42e88447002a002402786d31c9632a4139800500363b84427801c803f00540048eeb1f6e06846af842f050a17ac0f5812e801f0054004806307ba392c002800f050a06846af8c61085e1b4c7b88d351eba07ac5ca83a901d623da007c01500123ef400a8e4b07ba32a413986d318720bdc13d8935053a2472004c00f00120054282805a801f00547258c930012005400782891a11006e66f8085187d003e36985eb002a141467080a31ca2092c0104007800e32bc276844107ba17440114009803600a4232804f001205040078c950ba2007c63a802f1e06320a017c6d3088e02942848026803f00240918e790029002600d801500521194282804f0012325422386d3003e316427780350ba231d40138e4b1905009e1ee87d90061007e64a808d02a209ec758804b0176007c63a4009802a39440a8801b1a1231a40b680150052119422385d10da600244278e4b015e17446588273003b030c2fe401b8512005600a8063152200cc00ac0150052119402780631d52332c2e8801b02ae2ac200dcea919961b4c2238e4f1ca632f465283dd068e0294018847f109e1f5c277850918be023402b40159d52000c00a801b003a099c42988550f1a1ec471f81370da601fc614814705ee001c1c48c8308a20b2c0c6401b802a30d46658007197a358428280031c9e058401485d1028e31ec20c801b0161005600185050b3e329400a81611ca50056001859f19961b4c6528c7b002a1414031827f03d6394c02f81070041007600a807f0039008e2138090804342a47078e2902261a6c6f78d9d0a7a1e2a00fc2731499006e7258d291f3a00bc2c9847f093a15cc0508ca50042009a00bcd091d52002e0058bde800b000c7de8005002a15e400d8017051231aa00bc0230072001400a85790036307c2e886d3000e316c1428d5f085210b41b48017078e0f041e6831f18de007c31f80d4802f15e400a801b000a008c01c8c1f000e316c6af8429085a0da421782850da617445ca80170536164c04c80950c7a0bc2002c03b09de15e401c8465004611041ee804f026a00f481f82891886174404e87d70f0e1ea4427800502d22122018c2731c49001613d810b021a00141a4806b21520a3c61882ed0c7a00c201ecfbd079a0f041e3803b007200542828c470da20a240818b071caa1ba462186551fb20b6c31f8ade807701740114039804600cc2bc8015199a3ef462280390036043c636401b830a053400d8a9f1a0e3bcc86d4033856e000a013c447019e1b4c0a382f70bfa214c3c687b10909008e0208ce080370f34013400b802a342c00d8a3d009232c4677803b00f6002c0118053008e04640198c830b2e3252005c07b0016324c00d80ff00aa087a005c21f0076018c208800a8077006c20c849f1daa398401d8dd9087e164c01e8033808e00cc030804f09da01ec64a901f109e00fa030cf4f043e01842088a471a01018600d803b043e018c005405581e63c24522404b84f207ac0454049803600d410f4047843e006c8408f4e8037006c62040438ac613c201fc4490ba209dc6a440258cb20092009c26100262a0200dc01b1e9d00ce03d8c8e805f124c04940238106087a00dc0030036008c02580488047008c670401b8066000c0118ce1092e33e40208d0109da0514025801b0086157401740338006008c6718a4b0206012c24b84190542340c78485af196633ec019844918d620cc14d8a748053005468540238006018c01182391cb1008e02a804703fe014c11b8029088a025c029808704e21dfc3bd8cf90f661e34011402984960fa462d8cb3195a00a41e682e7196e00fc02ec039021d00a66568c5b0206025c0148411148e32bc14a855d02ca078202ac0471752104472c8b1d148e2d8465884951a1a33e40368d00808f018c11c810303fe111472c8b1d148e3c247348061008e09c4680883318d1011e659845300d100be0558078805702045e1401d992e))) (q (q (ReplayFast.packedGroup 3 0x6cc08b8a168023069c008400f800a016400e400199f20504000801704ca003c005849f19c2006c5ef4017800a002c24f8ce11a9a359c5ef800500b2002c24f8ce11a9a359c00b8141001d00060d3801300022f7a009c005002601346704013800a069c1f48d4d08ae004a000c00500b2005c010800f000205da007c00b08fe0014016880f1ba6338420882968003002c23f809b0efa3544820877b0f1a0014016800119c2004c21480731882002c23f809b0efa3544820877b0f1a1de469c809f0102003a000c00b08fe001401684191d4603740008051187d008609e814117b50036006813d027212bc5d2400d800a) (ReplayFast.packedGroup 2 0x7ac01b8115055a066c0f58005005a002c670801905023532003c00500b2329401580131959000600080070936002a003c0050002125c6708d4d1d52001c09e81391749001e0d38001000e00340af4007800a069c24b8ce11a9a07c40058af3005a0164056800f000e10cc29084f90a3e29940088a63055e)) (q (ReplayFast.packedGroup 1 0x2f7a004c00500b2002400280590faa3bec71a80b51d5230c462d8cb5002a32ba003c0011962001c00280ef19c203246a64007800a00b400081a7000e) (ReplayFast.packedGroup 0 0x6000464940038006016400240018002001c004905d003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27518 : (runProg 6 (evenMask 217) (s27518,get4 s27518 0) p27518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h40 h52 h66 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6613 u40 40) u52 52) u104 104) u116 116)
  have u89 := (R (R (R (R Z6614 u40 40) u52 52) u104 104) u116 116)
  have u59 := (R (R (R (R Z6615 u40 40) u52 52) u104 104) u116 116)
  have u123 := (R (R (R (R Z6616 u40 40) u52 52) u104 104) u116 116)
  have u30 := (R (R (R (R (R Z7708 u40 40) u52 52) u94 94) u104 104) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27518 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z5010,Z908,Z908⟩,⟨Z1787,Z7113,Z1787,Z1787⟩,Z2780⟩,⟨⟨(R u8 Z367 8),Z3875,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u85 Z1128 85),Z5146,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2122,Z7431,Z2122,Z2122⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z608 68),Z4264,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5436,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7808 u40 40) u52 52) u104 104) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3241⟩,⟨⟨Z752,Z4512,Z752,Z752⟩,⟨(R u30 Z1521 30),Z5804,(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2477,Z3380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z5067,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z7182,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2819⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,⟨Z1180,Z5181,Z1180,Z1180⟩,⟨Z2162,(R (R Z7483 u52 52) u116 116),Z2162,Z2162⟩,Z3052⟩,⟨⟨(R Z670 u69 69),Z4324,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1394,Z5555,Z1394,Z1394⟩,Z2361,Z3271⟩,⟨⟨Z774,Z4576,Z774,Z774⟩,⟨(R u91 Z1580 91),Z6901,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2573,Z3443⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3775,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z5090,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 Z1910 37),(R (R (R (R Z7268 u40 40) u52 52) u104 104) u116 116),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2863⟩,⟨⟨(R Z510 u66 66),Z4140,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1208,Z5231,Z1208,Z1208⟩,⟨(R u108 Z2254 108),Z7649,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u30 Z687 30),Z4384,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1426 91),Z5649,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2392,Z3292⟩,⟨⟨Z800,Z4640,Z800,Z800⟩,⟨Z1640,Z6947,Z1640,Z1640⟩,Z2632,Z3540⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3830,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5115,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R (R Z7354 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z577,Z4204,Z577,Z577⟩,⟨Z1238,Z5309,Z1238,Z1238⟩,⟨(R u108 Z2270 108),(R (R (R (R Z7744 u40 40) u52 52) u104 104) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3198⟩,⟨⟨(R Z720 u94 94),Z4448,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1505 30),Z5745,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2439,Z3309⟩,⟨⟨(R Z829 u72 72),Z4704,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7013 u40 40) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2738 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,Z5043,Z914,Z914⟩,⟨Z1813,(R (R Z7133 u52 52) u116 116),Z1813,Z1813⟩,Z2795⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1137,Z5159,Z1137,Z1137⟩,⟨Z2137,Z7456,Z2137,Z2137⟩,(R u57 Z2956 57)⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨(R u27 Z1365 27),Z5463,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,(R (R (R (R Z7812 u40 40) u52 52) u104 104) u116 116),Z2336,Z2336⟩,(R Z3258 u123 123)⟩,⟨⟨Z757,Z4528,Z757,Z757⟩,⟨(R u30 Z1526 30),Z5840,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u121 Z2516 121),Z3395⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),Z5072,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),(R (R Z7194 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2839⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,⟨(R u85 Z1186 85),Z5189,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7523 u40 40) u104 104),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u30 Z674 30),Z4340,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1398 27),Z5573,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2374,Z3275⟩,⟨⟨Z781,Z4592,Z781,Z781⟩,⟨(R u91 Z1590 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2586,Z3449⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3787,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1026,Z5098,Z1026,Z1026⟩,⟨(R u37 Z1914 37),Z7278,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1217 8),Z5257,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2258 108),(R (R (R (R Z7663 u40 40) u52 52) u104 104) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3155⟩,⟨⟨(R u30 Z691 30),Z4400,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,Z2414,Z3297⟩,⟨⟨Z809,Z4656,Z809,Z809⟩,⟨Z1650,(R (R Z6974 u40 40) u104 104),Z1650,Z1650⟩,(R (R Z2644 u116 116) u123 123),Z3564⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3841,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1108,Z5126,Z1108,Z1108⟩,⟨(R u101 Z1996 101),(R (R (R (R Z7373 u40 40) u52 52) u104 104) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4220,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1248 u72 72),Z5332,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2274 108),(R (R Z7765 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3208 u94 94)⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨(R u30 Z1509 30),Z5750,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R (R Z2457 u40 40) u44 44),Z3313⟩,⟨⟨(R u65 Z859 65),Z4720,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,(R (R Z7023 u52 52) u116 116),Z1712,Z1712⟩,(R u101 (R u85 Z2746 85) 101),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z5057,Z924,Z924⟩,⟨Z1818,(R (R (R (R Z7148 u40 40) u52 52) u104 104) u116 116),Z1818,Z1818⟩,Z2802⟩,⟨⟨(R u65 Z443 65),Z3888,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z5165,Z1158,Z1158⟩,⟨(R u108 Z2144 108),(R (R Z7463 u40 40) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z645,Z4296,Z645,Z645⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5492,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2345,(R (R Z7816 u40 40) u104 104),Z2345,Z2345⟩,(R Z3263 u123 123)⟩,⟨⟨Z761,Z4544,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5852,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2537,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3752,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z979 91),Z5078,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),(R (R Z7207 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2853⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,⟨(R u85 Z1190 85),Z5194,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2201 108),(R (R (R (R Z7542 u40 40) u52 52) u104 104) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u30 Z679 30),Z4356,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1402 27),Z5591,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2379,Z3279⟩,⟨⟨(R u8 Z786 8),Z4608,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1597 91),Z6926,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2590 u116 116),Z3491⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1037 u116 116),Z5103,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1938 101),(R (R Z7288 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2894⟩,⟨⟨(R u91 Z550 91),Z4172,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1221 8),Z5284,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2262 108),Z7680,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u30 Z3174 30)⟩,⟨⟨Z702,Z4416,Z702,Z702⟩,⟨(R u85 Z1487 85),Z5716,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2429,Z3301⟩,⟨⟨Z816,Z4672,Z816,Z816⟩,⟨(R Z1654 u94 94),(R (R Z6997 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u37 Z2703 37),Z3572⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3860,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u30 Z1112 30),Z5132,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z2000 101),Z7383,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z595 108),Z4236,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1253 u72 72),Z5378,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z7773 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3214⟩,⟨⟨Z731,Z4480,Z731,Z731⟩,⟨(R u30 Z1513 30),Z5767,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u108 Z2462 108),Z3317⟩,⟨⟨Z883,Z4910,Z883,Z883⟩,⟨Z1737,(R (R Z7060 u40 40) u104 104),Z1737,Z1737⟩,Z2768,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3715,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z933 u66 66),Z5063,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z7164,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2806⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨(R u85 Z1175 85),Z5176,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2155 108),(R (R Z7467 u40 40) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),Z5505,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2353,Z3267⟩,⟨⟨Z770,Z4560,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5871,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2561,Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1011 u52 52),Z5085,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),(R (R Z7249 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2857⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,⟨Z1202,Z5209,Z1202,Z1202⟩,⟨(R u108 Z2250 108),(R (R Z7557 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u30 Z683 30),Z4368,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1422 91),Z5607,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2385,Z3283⟩,⟨⟨(R u8 Z794 8),Z4624,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1621 30),Z6937,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2594,Z3512⟩⟩,⟨⟨⟨Z293,Z3817,Z293,Z293⟩,⟨(R u85 Z1073 85),Z5109,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1958,(R (R Z7303 u52 52) u116 116),Z1958,Z1958⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u91 Z558 91),Z4188,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1231,Z5302,Z1231,Z1231⟩,⟨(R u108 Z2266 108),Z7685,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3187⟩,⟨⟨Z710,Z4432,Z710,Z710⟩,⟨(R u30 Z1501 30),Z5736,(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2433,Z3305⟩,⟨⟨(R Z825 u72 72),Z4688,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1658 u94 94),Z7007,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u101 Z2729 101),Z3578⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1122 85),Z5137,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2100 121),Z7424,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z602 68),Z4248,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1331 u25 25),Z5404,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7804 u40 40) u52 52) u104 104) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3234 u59 59)⟩,⟨⟨Z739,Z4496,Z739,Z739⟩,⟨(R u30 Z1517 30),Z5785,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u108 Z2468 108),Z3372⟩,⟨⟨Z901,Z4980,Z901,Z901⟩,⟨(R Z1763 u66 66),(R (R Z7087 u40 40) u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2776,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z5011,Z909,Z909⟩,⟨Z1788,Z7116,Z1788,Z1788⟩,Z2790⟩,⟨⟨(R (R u8 (R Z376 u4 4) 8) u40 40),Z3880,(R (R u8 (R Z376 u4 4) 8) u40 40),(R (R u8 (R Z376 u4 4) 8) u40 40)⟩,⟨(R u85 Z1131 85),Z5147,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2126,(R (R Z7445 u40 40) u104 104),Z2126,Z2126⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4268,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1357 u89 89),Z5457,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7809 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3245⟩,⟨⟨Z753,Z4516,Z753,Z753⟩,⟨(R u30 Z1523 30),Z5820,(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u108 Z2480 108),Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z5069,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),Z7190,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2821⟩,⟨⟨Z480,Z4080,Z480,Z480⟩,⟨Z1182,Z5182,Z1182,Z1182⟩,⟨Z2168,Z7486,Z2168,Z2168⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u27 Z1395 27),Z5562,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2367,Z3272⟩,⟨⟨Z775,Z4580,Z775,Z775⟩,⟨(R u91 Z1584 91),Z6908,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2577,Z3445⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3780,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1016,Z5093,Z1016,Z1016⟩,⟨(R u37 Z1911 37),(R (R Z7269 u40 40) u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2868⟩,⟨⟨(R Z511 u66 66),Z4144,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u8 Z1209 8),Z5233,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2255 108),(R (R Z7652 u40 40) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u30 Z688 30),Z4388,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1427 91),Z5656,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2401,Z3293⟩,⟨⟨Z804,Z4644,Z804,Z804⟩,⟨Z1641,(R (R Z6951 u40 40) u104 104),Z1641,Z1641⟩,Z2639,Z3545⟩⟩,⟨⟨⟨Z300,Z3833,Z300,Z300⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5116,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),(R (R Z7362 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z586 u4 4),Z4208,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1240,Z5312,Z1240,Z1240⟩,⟨(R u108 Z2271 108),(R (R Z7745 u40 40) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3201⟩,⟨⟨(R Z721 u94 94),Z4452,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1506 30),Z5747,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2445,Z3310⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7014 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2740 101),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,Z5048,Z918,Z918⟩,⟨Z1814,(R (R Z7137 u40 40) u104 104),Z1814,Z1814⟩,Z2797⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z5162,Z1140,Z1140⟩,⟨(R Z2138 u44 44),Z7458,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R u27 Z1371 27),Z5472,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2340,(R (R (R (R Z7813 u40 40) u52 52) u104 104) u116 116),Z2340,Z2340⟩,(R Z3259 u123 123)⟩,⟨⟨Z758,Z4532,Z758,Z758⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,(R u121 Z2519 121),Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3747,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z970 91),Z5073,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),Z7196,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2841⟩,⟨⟨Z485,Z4096,Z485,Z485⟩,⟨(R u85 Z1187 85),Z5190,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7531 u40 40) u104 104),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z676,Z4344,Z676,Z676⟩,⟨(R u27 Z1399 27),Z5581,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2376,Z3276⟩,⟨⟨(R u8 Z782 8),Z4596,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1591 91),Z6917,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2587,Z3464⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3789,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1027 68),Z5099,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1915 37),(R (R Z7279 u52 52) u116 116),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R (R Z2885 u40 40) u52 52)⟩,⟨⟨(R u27 Z531 27),Z4160,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1218 8),Z5264,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2259 108),(R (R Z7664 u40 40) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3158⟩,⟨⟨Z698,Z4404,Z698,Z698⟩,⟨(R u30 Z1450 30),Z5691,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2418,Z3298⟩,⟨⟨Z810,Z4660,Z810,Z810⟩,⟨Z1651,Z6979,Z1651,Z1651⟩,(R (R Z2645 u116 116) u123 123),Z3566⟩⟩,⟨⟨⟨Z326,Z3854,Z326,Z326⟩,⟨(R u30 Z1109 30),Z5127,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u101 Z1997 101),(R (R Z7374 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4224,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1250 u72 72),Z5334,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2275 108),(R (R Z7770 u40 40) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3209 u94 94)⟩,⟨⟨Z725,Z4468,Z725,Z725⟩,⟨(R u30 Z1510 30),Z5751,(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R Z2458 u44 44),Z3314⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4724,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1726,(R (R Z7031 u52 52) u116 116),Z1726,Z1726⟩,Z2753,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z5058,Z927,Z927⟩,⟨(R u108 Z1846 108),(R (R Z7149 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2803⟩,⟨⟨(R u65 Z450 65),Z3922,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1169 u21 21),Z5171,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2145 108),(R (R (R (R Z7464 u40 40) u52 52) u104 104) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z647,Z4300,Z647,Z647⟩,⟨(R u91 Z1379 91),Z5493,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R (R Z7817 u40 40) u104 104),Z2348,Z2348⟩,Z3264⟩,⟨⟨Z764,Z4548,Z764,Z764⟩,⟨(R u27 Z1560 27),Z5858,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2541,Z3432⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z980 91),Z5079,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R (R Z7211 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2854⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,⟨Z1193,Z5204,Z1193,Z1193⟩,⟨(R u108 Z2203 108),(R (R Z7543 u40 40) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z680,Z4360,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5599,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2380,Z3280⟩,⟨⟨Z787,Z4612,Z787,Z787⟩,⟨(R u91 Z1598 91),Z6927,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2591 u116 116),Z3495⟩⟩,⟨⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R u85 Z1069 85),Z5106,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1939 101),Z7298,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2900⟩,⟨⟨(R u91 Z554 91),Z4176,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1223,Z5291,Z1223,Z1223⟩,⟨(R u108 Z2263 108),(R (R Z7682 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u30 Z3178 30)⟩,⟨⟨Z704,Z4420,Z704,Z704⟩,⟨(R u85 Z1488 85),Z5724,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2430,Z3302⟩,⟨⟨Z819,Z4676,Z819,Z819⟩,⟨(R Z1655 u94 94),(R (R Z7001 u40 40) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u37 Z2708 37),Z3574⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3861,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u30 Z1113 30),Z5134,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2009 u104 104),Z7399,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u68 Z596 68),Z4240,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1307,Z5381,Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R (R Z7774 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨Z733,Z4484,Z733,Z733⟩,⟨(R u30 Z1514 30),Z5773,(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2464,Z3337⟩,⟨⟨Z894,Z4924,Z894,Z894⟩,⟨(R Z1760 u66 66),(R (R Z7074 u40 40) u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2771,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z934 u66 66),Z5064,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1873 37),(R (R Z7167 u52 52) u116 116),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2811⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,⟨(R u85 Z1176 85),Z5177,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2156 108),Z7474,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z666 u69 69),Z4316,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1388 91),Z5538,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2354,Z3268⟩,⟨⟨Z771,Z4564,Z771,Z771⟩,⟨(R u27 Z1570 27),Z5872,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2563 u52 52),Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1012 u4 4) u52 52),Z5087,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 Z1901 101),(R (R Z7257 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2858⟩,⟨⟨(R Z506 u66 66),Z4128,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u8 Z1204 8),Z5214,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2251 108),(R (R Z7561 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z684,Z4372,Z684,Z684⟩,⟨(R u91 Z1423 91),Z5616,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2388,Z3284⟩,⟨⟨(R u8 Z795 8),Z4628,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1622 30),(R (R Z6938 u40 40) u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2613,Z3514⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3823,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5112,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R (R Z7312 u40 40) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z560,Z4192,Z560,Z560⟩,⟨Z1232,Z5304,Z1232,Z1232⟩,⟨(R u108 Z2267 108),(R (R Z7733 u40 40) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3192⟩,⟨⟨Z712,Z4436,Z712,Z712⟩,⟨(R u30 Z1502 30),Z5737,(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2434,Z3306⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨Z1659,(R (R Z7010 u40 40) u104 104),Z1659,Z1659⟩,(R u101 Z2732 101),Z3579⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3866,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1124 85),Z5139,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2106 121),(R (R Z7426 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z604 108),Z4252,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1347,Z5420,Z1347,Z1347⟩,⟨(R u101 Z2313 101),(R (R Z7805 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3236 u59 59)⟩,⟨⟨Z744,Z4500,Z744,Z744⟩,⟨(R u30 Z1518 30),Z5787,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2471,Z3375⟩,⟨⟨Z904,Z4988,Z904,Z904⟩,⟨Z1765,Z7090,Z1765,Z1765⟩,Z2777,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z5020,Z911,Z911⟩,⟨Z1791,(R (R Z7129 u40 40) u104 104),Z1791,Z1791⟩,Z2792⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1133,Z5156,Z1133,Z1133⟩,⟨Z2134,(R (R Z7453 u40 40) u104 104),Z2134,Z2134⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z610 108),Z4272,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5460,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2329,(R (R Z7810 u40 40) u104 104),Z2329,Z2329⟩,Z3246⟩,⟨⟨Z754,Z4520,Z754,Z754⟩,⟨(R u30 Z1524 30),Z5825,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R Z2485 u104 104),Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z5070,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),Z7192,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2824⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,⟨Z1183,Z5187,Z1183,Z1183⟩,⟨Z2170,(R (R Z7504 u40 40) u104 104),Z2170,Z2170⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z672,Z4332,Z672,Z672⟩,⟨(R u27 Z1396 27),Z5570,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2368,Z3273⟩,⟨⟨Z776,Z4584,Z776,Z776⟩,⟨(R u91 Z1585 91),(R (R Z6909 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2584,Z3446⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3784,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1018 68),Z5095,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1912 37),(R (R Z7270 u40 40) u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2874⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u8 Z1211 8),Z5243,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2256 108),(R (R Z7661 u40 40) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z689,Z4392,Z689,Z689⟩,⟨(R u91 Z1428 91),Z5659,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2404,Z3294⟩,⟨⟨Z806,Z4648,Z806,Z806⟩,⟨Z1642,(R (R Z6955 u52 52) u116 116),Z1642,Z1642⟩,(R (R Z2641 u116 116) u123 123),Z3546⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3835,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1095,Z5120,Z1095,Z1095⟩,⟨(R u37 Z1974 37),(R (R Z7371 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4212,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1242,Z5330,Z1242,Z1242⟩,⟨(R u108 Z2272 108),(R (R Z7746 u40 40) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z722 u94 94),Z4456,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1507 30),Z5748,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2451,Z3311⟩,⟨⟨(R u1 Z833 1),Z4712,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7015 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 (R u85 Z2742 85) 101),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5050,Z920,Z920⟩,⟨Z1815,(R (R Z7146 u40 40) u104 104),Z1815,Z1815⟩,Z2800⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1147 u94 94),Z5163,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2140 u44 44),Z7459,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z642,Z4288,Z642,Z642⟩,⟨(R u27 Z1372 27),Z5481,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2341,(R (R (R (R Z7814 u40 40) u52 52) u104 104) u116 116),Z2341,Z2341⟩,(R Z3260 u123 123)⟩,⟨⟨Z759,Z4536,Z759,Z759⟩,⟨(R u27 Z1554 27),Z5849,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2523 121),Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z971 91),Z5074,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R (R Z7198 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2847⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨(R u85 Z1188 85),Z5191,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7540 u40 40) u104 104),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u30 Z677 30),Z4348,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1400 27),Z5582,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2377,Z3277⟩,⟨⟨Z784,Z4600,Z784,Z784⟩,⟨(R u91 Z1592 91),Z6923,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2588 u116 116),Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3792,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u68 Z1029 68),Z5100,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1936 101),(R (R Z7283 u52 52) u116 116),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2887⟩,⟨⟨(R u91 Z544 91),Z4164,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1219,Z5266,Z1219,Z1219⟩,⟨(R u108 Z2260 108),(R (R Z7665 u40 40) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3172⟩,⟨⟨Z699,Z4408,Z699,Z699⟩,⟨(R u30 Z1457 30),Z5694,(R u30 Z1457 30),(R u30 Z1457 30)⟩,Z2420,Z3299⟩,⟨⟨Z813,Z4664,Z813,Z813⟩,⟨Z1652,(R (R Z6993 u40 40) u104 104),Z1652,Z1652⟩,(R Z2646 u123 123),Z3568⟩⟩,⟨⟨⟨Z343,Z3858,Z343,Z343⟩,⟨(R u30 Z1110 30),Z5129,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1998 101),(R (R Z7375 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4228,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1251 u72 72),Z5335,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2278 37),(R (R Z7771 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3210 u94 94)⟩,⟨⟨Z726,Z4472,Z726,Z726⟩,⟨(R u30 Z1511 30),Z5752,(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R (R Z2460 u40 40) u44 44),Z3315⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4728,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1734,(R (R Z7032 u52 52) u116 116),Z1734,Z1734⟩,Z2764,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u66 66),Z5059,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u68 Z1848 68),(R (R Z7150 u40 40) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2804⟩,⟨⟨(R Z455 u89 89),Z3930,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1170 u21 21),Z5172,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2150,(R (R Z7465 u40 40) u104 104),Z2150,Z2150⟩,(R u121 Z2978 121)⟩,⟨⟨Z656,Z4304,Z656,Z656⟩,⟨(R u91 Z1380 91),Z5495,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2350,(R (R Z7844 u52 52) u116 116),Z2350,Z2350⟩,Z3265⟩,⟨⟨Z765,Z4552,Z765,Z765⟩,⟨(R u27 Z1564 27),Z5869,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2551,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z5081,Z985,Z985⟩,⟨(R u101 Z1896 101),(R (R Z7230 u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2855⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,⟨Z1199,Z5205,Z1199,Z1199⟩,⟨(R u108 Z2205 108),(R (R Z7544 u40 40) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3105⟩,⟨⟨(R u30 Z681 30),Z4363,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1404 27),Z5601,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2381,Z3281⟩,⟨⟨(R u8 Z791 8),Z4616,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1606,(R (R Z6928 u52 52) u116 116),Z1606,Z1606⟩,Z2592,Z3508⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3814,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1070 85),Z5107,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1940 101),(R (R Z7299 u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u91 Z555 91),Z4180,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1228,Z5296,Z1228,Z1228⟩,⟨(R u108 Z2264 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3179⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨(R u85 Z1493 85),Z5730,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2431,Z3303⟩,⟨⟨Z822,Z4680,Z822,Z822⟩,⟨(R Z1656 u94 94),Z7004,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u37 Z2712 37),Z3575⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3862,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1114,Z5135,Z1114,Z1114⟩,⟨(R u57 Z2067 57),(R (R Z7403 u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2946⟩,⟨⟨(R u108 Z598 108),Z4244,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1319 30),Z5386,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u101 Z2307 101),(R (R Z7775 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3232 u59 59)⟩,⟨⟨Z734,Z4488,Z734,Z734⟩,⟨(R u30 Z1515 30),Z5778,(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2465,Z3339⟩,⟨⟨Z896,Z4935,Z896,Z896⟩,⟨(R Z1761 u66 66),(R (R Z7078 u52 52) u116 116),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2774,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z935 u66 66),Z5065,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1876 37),Z7170,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2813⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,⟨(R u85 Z1177 85),Z5179,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2157 108),(R (R Z7475 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z668 u69 69),Z4319,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),Z5540,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2355,Z3269⟩,⟨⟨Z772,Z4568,Z772,Z772⟩,⟨(R u27 Z1571 27),(R (R Z6893 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2565 u52 52),Z3439⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3763,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5088,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7266 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2859⟩,⟨⟨(R Z507 u66 66),Z4132,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1206,Z5215,Z1206,Z1206⟩,⟨(R u108 Z2252 108),(R (R Z7644 u40 40) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u30 Z685 30),Z4376,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1424 91),Z5636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2389,Z3288⟩,⟨⟨Z796,Z4632,Z796,Z796⟩,⟨Z1626,Z6940,Z1626,Z1626⟩,(R (R Z2616 u52 52) u59 59),Z3515⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3828,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5113,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R (R Z7316 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨Z565,Z4196,Z565,Z565⟩,⟨Z1234,Z5306,Z1234,Z1234⟩,⟨(R u108 Z2268 108),(R (R Z7742 u40 40) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3195⟩,⟨⟨Z715,Z4440,Z715,Z715⟩,⟨(R u30 Z1503 30),Z5739,(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2435,Z3307⟩,⟨⟨(R Z827 u72 72),Z4696,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7011 u40 40) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 Z2734 101),Z3589⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1125 85),Z5141,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2112,Z7428,Z2112,Z2112⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z605 68),Z4256,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5427,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u101 Z2316 101),(R (R Z7806 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3239⟩,⟨⟨Z747,Z4504,Z747,Z747⟩,⟨(R u30 Z1519 30),Z5788,(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u108 Z2473 108),Z3376⟩,⟨⟨Z905,Z5003,Z905,Z905⟩,⟨Z1773,(R (R Z7091 u52 52) u116 116),Z1773,Z1773⟩,Z2778,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z5040,Z913,Z913⟩,⟨Z1811,Z7132,Z1811,Z1811⟩,Z2794⟩,⟨⟨(R u1 Z411 1),Z3882,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1134,Z5158,Z1134,Z1134⟩,⟨Z2135,Z7455,Z2135,Z2135⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4276,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1364 27),Z5462,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2330,(R (R Z7811 u40 40) u104 104),Z2330,Z2330⟩,Z3247⟩,⟨⟨Z755,Z4524,Z755,Z755⟩,⟨(R u30 Z1525 30),Z5837,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u57 Z2490 57),Z3390⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨(R u91 Z964 91),Z5071,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1888 37),Z7193,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2837⟩,⟨⟨Z482,Z4088,Z482,Z482⟩,⟨Z1184,Z5188,Z1184,Z1184⟩,⟨(R (R Z2191 u44 44) u59 59),Z7509,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z673,Z4336,Z673,Z673⟩,⟨(R u27 Z1397 27),Z5571,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2371,Z3274⟩,⟨⟨Z777,Z4588,Z777,Z777⟩,⟨(R u91 Z1586 91),Z6911,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2585,Z3447⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3786,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1021 68),Z5096,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1913 37),(R (R Z7271 u40 40) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R Z2881 u52 52)⟩,⟨⟨(R u27 Z518 27),Z4152,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1215 8),Z5256,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2257 108),(R (R Z7662 u40 40) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u30 Z690 30),Z4396,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1429 91),Z5671,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2406,Z3295⟩,⟨⟨Z807,Z4652,Z807,Z807⟩,⟨Z1649,Z6956,Z1649,Z1649⟩,(R (R Z2642 u116 116) u123 123),Z3550⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3840,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u30 Z1106 30),Z5125,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1995 101),(R (R Z7372 u40 40) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z588 u44 44),Z4216,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1245,Z5331,Z1245,Z1245⟩,⟨(R u108 Z2273 108),(R (R Z7763 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z723 u94 94),Z4460,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1508 30),Z5749,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R (R Z2456 u40 40) u44 44),Z3312⟩,⟨⟨(R u1 Z840 1),Z4716,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7022,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 (R u85 Z2745 85) 101),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5053,Z922,Z922⟩,⟨Z1817,(R (R Z7147 u40 40) u104 104),Z1817,Z1817⟩,Z2801⟩,⟨⟨(R u65 Z441 65),Z3886,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨(R Z2143 u44 44),(R (R Z7462 u40 40) u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u27 Z1374 27),Z5487,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2342,(R (R Z7815 u40 40) u104 104),Z2342,Z2342⟩,(R Z3262 u123 123)⟩,⟨⟨Z760,Z4540,Z760,Z760⟩,⟨(R u27 Z1558 27),Z5851,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2529 121),Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z977 91),Z5076,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),Z7199,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2850⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,⟨(R u85 Z1189 85),Z5192,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2197 108),(R (R Z7541 u40 40) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z678,Z4355,Z678,Z678⟩,⟨(R u27 Z1401 27),Z5583,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2378,Z3278⟩,⟨⟨(R u8 Z785 8),Z4604,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1596 91),(R (R Z6924 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2589 u116 116),Z3489⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1032 68),Z5101,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1937 101),(R (R Z7287 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2889⟩,⟨⟨(R u91 Z548 91),Z4168,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1220 8),Z5276,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2261 108),Z7675,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u30 Z3173 30)⟩,⟨⟨Z701,Z4412,Z701,Z701⟩,⟨(R (R Z1473 u21 21) u25 25),Z5696,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2427,Z3300⟩,⟨⟨Z815,Z4668,Z815,Z815⟩,⟨(R Z1653 u94 94),Z6995,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2700,Z3569⟩⟩,⟨⟨⟨Z346,Z3859,Z346,Z346⟩,⟨Z1111,Z5131,Z1111,Z1111⟩,⟨(R u101 Z1999 101),(R (R Z7376 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z593 68),Z4232,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1252 u72 72),Z5336,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7772 u40 40) u52 52) u104 104) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3211⟩,⟨⟨Z728,Z4476,Z728,Z728⟩,⟨(R u30 Z1512 30),Z5760,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R (R Z2461 u40 40) u44 44),Z3316⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4732,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1735,(R (R Z7045 u40 40) u104 104),Z1735,Z1735⟩,Z2766,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z932 u66 66),Z5060,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z7151 u40 40) u104 104),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2805⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨Z1173,Z5175,Z1173,Z1173⟩,⟨(R u108 Z2154 108),(R (R Z7466 u40 40) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5504,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2351,(R (R Z7849 u52 52) u116 116),Z2351,Z2351⟩,Z3266⟩,⟨⟨Z768,Z4556,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5870,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2560,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5084,Z989,Z989⟩,⟨(R u101 Z1898 101),Z7232,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2856⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,⟨Z1201,Z5207,Z1201,Z1201⟩,⟨(R Z2222 u123 123),(R (R Z7545 u40 40) u104 104),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3106 57)⟩,⟨⟨Z682,Z4364,Z682,Z682⟩,⟨(R u91 Z1421 91),Z5604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,Z3282⟩,⟨⟨(R u8 Z792 8),Z4620,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1620 30),Z6934,(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2593 u116 116),Z3510⟩⟩,⟨⟨⟨Z272,Z3816,Z272,Z272⟩,⟨(R u85 Z1072 85),Z5108,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1941 101),Z7301,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u91 Z557 91),Z4184,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1229,Z5300,Z1229,Z1229⟩,⟨(R u108 Z2265 108),(R (R Z7684 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3186⟩,⟨⟨Z708,Z4428,Z708,Z708⟩,⟨(R (R Z1496 u89 89) u94 94),Z5734,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2432,Z3304⟩,⟨⟨(R Z824 u72 72),Z4684,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1657,Z7006,Z1657,Z1657⟩,(R u37 Z2714 37),Z3577⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3863,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u30 Z1115 30),Z5136,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2093 121),(R (R Z7407 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4247,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u30 Z1324 30),Z5402,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2310 101),(R (R Z7803 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3233 u59 59)⟩,⟨⟨Z737,Z4492,Z737,Z737⟩,⟨(R u30 Z1516 30),Z5782,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u108 Z2467 108),Z3341⟩,⟨⟨Z898,Z4953,Z898,Z898⟩,⟨(R Z1762 u66 66),Z7083,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2775,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5066,Z936,Z936⟩,⟨(R u37 Z1879 37),(R (R Z7180 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2815⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,⟨(R u85 Z1178 85),Z5180,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2158 108),(R (R Z7479 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z2998⟩,⟨⟨(R Z669 u69 69),Z4320,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5550,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2356,Z3270⟩,⟨⟨Z773,Z4572,Z773,Z773⟩,⟨(R u27 Z1572 27),(R (R Z6897 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2567 u52 52),Z3441⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3764,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5089,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1905,(R (R Z7267 u40 40) u104 104),Z1905,Z1905⟩,Z2861⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u8 Z1207 8),Z5221,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2253 108),(R (R Z7648 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z686,Z4380,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5639,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2390,Z3291⟩,⟨⟨(R u8 Z797 8),Z4636,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1631,(R (R Z6942 u52 52) u116 116),Z1631,Z1631⟩,(R (R Z2619 u52 52) u59 59),Z3539⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3829,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5114,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R (R Z7335 u40 40) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2915 57)⟩,⟨⟨Z566,Z4200,Z566,Z566⟩,⟨Z1236,Z5308,Z1236,Z1236⟩,⟨(R u108 Z2269 108),(R (R Z7743 u40 40) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3196⟩,⟨⟨(R Z718 u94 94),Z4444,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1504 30),Z5741,(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2438,Z3308⟩,⟨⟨(R Z828 u72 72),Z4700,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7012 u40 40) u52 52) u104 104) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 (R u85 Z2736 85) 101),Z3591⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3874,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 Z1127 85),Z5144,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R (R Z7430 u52 52) u116 116),Z2117,Z2117⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4260,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R (R Z1355 u89 89) u94 94),Z5433,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u101 Z2317 101),(R (R Z7807 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3240⟩,⟨⟨Z751,Z4508,Z751,Z751⟩,⟨(R u30 Z1520 30),Z5799,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u108 Z2474 108),Z3378⟩,⟨⟨Z906,Z5007,Z906,Z906⟩,⟨Z1782,(R (R Z7110 u40 40) u104 104),Z1782,Z1782⟩,Z2779,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27518 ok27518)
