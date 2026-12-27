import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 990910674404835336) (lf 57349)) (node (lf 8412490009117514285188) (lf 954870334929666092) (lf 999920073488187412) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 139652339056726) (lf 118761215344728) (lf 8523341883)) (node (lf 16443547813) (lf 9372081002112122585152) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 3539287) (lf 891802895568650276) (lf 110512261111943)) (node (lf 97318390292645) (lf 1144016569262653498) (lf 90167335747616) (lf 97318390292645)) (node (lf 7047028745) (lf 9297933718055750565916) (lf 7047028745) (lf 7047028745)) (node (lf 201218077802542) (lf 135804585345118) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 7822230220957885309060) (lf 12483387450) (lf 6051198666989325418510) (lf 7822230220957885309060)) (node (lf 1482931) (lf 1035951072684589152) (lf 936845490522554404) (lf 1482931)) (node (lf 9076770979996205891734) (lf 9298167906335885885470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950943320) (lf 1153030368271532102) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 52229017165839) (lf 954870333855924252) (lf 1044949472289554446) (lf 52229017165839)) (node (lf 34638576050203) (lf 138549069316126) (lf 936857585955946544) (lf 34638576050203)) (node (lf 139103322218653) (lf 9150368781461153497132) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023808577) (lf 114358336307208) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204363) (lf 3309867) (lf 792711609138413582) (lf 1204363)) (node (lf 8486285992611741450374) (lf 900827139535339566) (lf 792723697592205338) (lf 8486285992611741450374)) (node (lf 70922862583841) (lf 6346391613663047041048) (lf 122060555534430) (lf 70922862583841)) (node (lf 57731273498665) (lf 8486511197877514797142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 94567463469188) (lf 3228009) (lf 93467884503082) (lf 94567463469188)) (node (lf 12684992677) (lf 1135012668542779456) (lf 999895880608120864) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 9150422815860589019164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1007699) (lf 13960110106) (lf 1007699) (lf 1007699))) (node (node (lf 48930482233365) (lf 16644137080) (lf 792711602964267022) (lf 48930482233365)) (node (lf 6936804533563976614036) (lf 1144040758518464614) (lf 891802893555384356) (lf 6936804533563976614036)) (node (lf 66526426865737) (lf 6862972514117985091624) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114833147) (lf 639588122027474952) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749209) (lf 810734803673841694) (lf 792714901499150356) (lf 35736342749209)) (node (lf 35738222026781) (lf 98967589650476) (lf 9445705840024416354352) (lf 35738222026781)) (node (lf 140202833862875) (lf 8265105209906579554348) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224751841) (lf 1152996279987732488) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 972858892768444436) (lf 11074084997)) (node (lf 101716168319113) (lf 878307492533633076) (lf 972874282441244698) (lf 101716168319113)) (node (lf 9445602264933595545776) (lf 8412616101106624823320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712016103) (lf 806237800914829320) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 3449251) (lf 103363489153084) (lf 14161191059)) (node (lf 96218744414351) (lf 1135017066589290568) (lf 1044943972181000224) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 8486511165991677591580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 98417297440804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972861642219094152) (lf 878304192119652376) (lf 8191093037137563779086) (lf 972861642219094152)) (node (lf 1466519) (lf 109961363914776) (lf 1044925280886259748) (lf 1466519)) (node (lf 136903762043081) (lf 8265006128515753967656) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224768221) (lf 5460875831733246869512) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11208532131) (lf 878296496611885096) (lf 738671710131486740) (lf 11208532131)) (node (lf 68723570810909) (lf 123156980039726) (lf 999913479102775356) (lf 68723570810909)) (node (lf 70925010329633) (lf 8265042160611307880494) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 990885385637019656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 9396142106) (lf 11208351879)) (node (lf 1342104577880973346) (lf 1135014320561684532) (lf 127557308317722) (lf 1342104577880973346)) (node (lf 127008023060679) (lf 6862945485923151052828) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056427) (lf 16577036314) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 3178881) (lf 999917873928061016) (lf 117108525670547)) (node (lf 1369129474381430828) (lf 1144030862913814612) (lf 14764851232) (lf 1369129474381430828)) (node (lf 1098999269854716052) (lf 7895981169550786134046) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980549861) (lf 1112511165563125808) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279055281669775380) (lf 1134990678310223896) (lf 8191147080333092323342) (lf 1279055281669775380)) (node (lf 3825541145) (lf 117658213859356) (lf 114360618696746) (lf 3825541145)) (node (lf 9150562459341049888920) (lf 8486529186987256873000) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2089087) (lf 6051198663690790535176) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 1026913083346157608) (lf 936852086518677524) (lf 88255274414891845003001860)) (node (lf 139101174472861) (lf 139650460008506) (lf 9445777904215524180028) (lf 139101174472861)) (node (lf 1859683) (lf 8486403096093294919738) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 8191201120230085984264) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3178789) (lf 1044956068956667912) (lf 286727)) (node (lf 1368103) (lf 1026915282369413164) (lf 8560289130689348747284) (lf 1368103)) (node (lf 12953575611) (lf 138553498501216) (lf 14765654126) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 9371909869724328706120) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 110512261243017) (lf 3244383) (lf 999889286625738788) (lf 110512261243017)) (node (lf 95119232770189) (lf 954868683447631936) (lf 891806189405683744) (lf 95119232770189)) (node (lf 114912455614601) (lf 9297942725255005323292) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908945) (lf 16577036398) (lf 1908945) (lf 1908945))) (node (node (lf 5838725143) (lf 13422911560) (lf 936830095883141134) (lf 5838725143)) (node (lf 1482805) (lf 1135030264486920288) (lf 8560081973902582349860) (lf 1482805)) (node (lf 53332287348821) (lf 6641602578033813061672) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445145505848) (lf 122059750793310) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550765582) (lf 1008913529384468508) (lf 972855592220295182) (lf 86441664369572614550765582)) (node (lf 94905178124557991190806554) (lf 98967321215016) (lf 891809490625151024) (lf 94905178124557991190806554)) (node (lf 1135030266232520860) (lf 7084387488397454164012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889394241) (lf 74774172876808) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3244337) (lf 972855594233561102) (lf 1597587)) (node (lf 26940786647049) (lf 1008901983371526190) (lf 1044925280483049498) (lf 26940786647049)) (node (lf 70922862469153) (lf 8486258962213521129496) (lf 140752253354094) (lf 70922862469153)) (node (lf 66527500738633) (lf 9372081019704308629600) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 148436083138566) (lf 3244399) (lf 114361021595696) (lf 148436083138566)) (node (lf 1433647) (lf 954873081494143048) (lf 891816085010481184) (lf 1433647)) (node (lf 1925339) (lf 9150449837458353291292) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 103366105989152) (lf 2007267) (lf 2007267))) (node (node (lf 84628054252200188107210772) (lf 17046790270) (lf 972855590743441422) (lf 84628054252200188107210772)) (node (lf 9002857884217955877012) (lf 1144050654123114616) (lf 1044949473765949476) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 8264925063722461151272) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114816747) (lf 738667313829806088) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528777241) (lf 900827138461597726) (lf 972858889278324756) (lf 53328528777241)) (node (lf 68723570860085) (lf 116559775957036) (lf 1153042462698111024) (lf 68723570860085)) (node (lf 140202833862815) (lf 9150611975841031946284) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224555201) (lf 7305649318299359805448) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 738671712145571973) (lf 3522875) (lf 81373256597524) (lf 738671712145571973)) (node (lf 6789194545579406164104) (lf 954870335466537012) (lf 96764405612570) (lf 6789194545579406164104)) (node (lf 1153027620096901296) (lf 9150539907251877609496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608430249) (lf 135803645788168) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 3187075) (lf 120959567757382) (lf 29139004497941)) (node (lf 792729753094504590) (lf 963886877818667092) (lf 14765654048) (lf 792729753094504590)) (node (lf 12544308436063486623764) (lf 9150611967044938924060) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131093) (lf 891811143919124522) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 900827138058944536) (lf 6494019603950962294798) (lf 32437673631771)) (node (lf 1368215) (lf 136349643374616) (lf 990888686453653546) (lf 1368215)) (node (lf 136904298930389) (lf 9371810772940340330536) (lf 136904298930389) (lf 136904298930389)) (node (lf 139105067049149) (lf 6272532570977943535624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15235113123) (lf 878300894658461736) (lf 990885386442326036) (lf 15235113123)) (node (lf 106115557187765) (lf 102266661453876) (lf 990910677894496316) (lf 106115557187765)) (node (lf 141302345490653) (lf 9371846805035894243374) (lf 141302345490653) (lf 141302345490653)) (node (lf 3211529) (lf 9445498652451324379144) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 96766418878496) (lf 7305658333200028598407)) (node (lf 102815948431523) (lf 900822189384204346) (lf 1044953867785797658) (lf 102815948431523)) (node (lf 963880284776317062) (lf 8412471988117571960860) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 98417700339754) (lf 1925349) (lf 1925349))) (node (node (lf 117108525703317) (lf 10470121500) (lf 122060555780190) (lf 117108525703317)) (node (lf 106114751783085) (lf 1026938372113596502) (lf 1153049056546455584) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 6862972508620426952734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 114361827221564) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730829) (lf 711654512359882780) (lf 7305757407988951777294) (lf 121508719730829)) (node (lf 12416622761) (lf 136349911810076) (lf 972870985383084074) (lf 12416622761)) (node (lf 14832853203) (lf 9298194933431208296488) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634616894) (lf 7305577260705321746440) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063587) (lf 1134999474403246120) (lf 990900779605344276) (lf 99517145063587)) (node (lf 139100905906333) (lf 126456722931776) (lf 999913479773864006) (lf 139100905906333)) (node (lf 15772475619) (lf 8265042170506912530496) (lf 15772475619) (lf 15772475619)) (node (lf 3375385) (lf 936857583271591944) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1044909887723470856) (lf 1138821)) (node (lf 11342766243) (lf 1135001673426501676) (lf 96760244731930) (lf 11342766243)) (node (lf 12819325103) (lf 139653278580836) (lf 140751448047726) (lf 12819325103)) (node (lf 1108013067185963206) (lf 9150620998433449492552) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 7379454317793297612932) (lf 3342687) (lf 792727002301202474) (lf 7379454317793297612932)) (node (lf 11611234445) (lf 1008911878976176192) (lf 1044928579017981984) (lf 11611234445)) (node (lf 128107668971721) (lf 8264952078723155656732) (lf 128107668971721) (lf 128107668971721)) (node (lf 1712305) (lf 806237801317482510) (lf 1712305) (lf 1712305))) (node (node (lf 14429659287) (lf 14362435670) (lf 738668406630465550) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 1117018065000661092) (lf 936852087592419364) (lf 93091568007182266614972436)) (node (lf 53332287348809) (lf 7822194198753371848744) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360888) (lf 118759269187672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122056462221454) (lf 1116978478823964700) (lf 999877189984567310) (lf 122056462221454)) (node (lf 855787295844221098) (lf 116559507521576) (lf 999913478297468976) (lf 855787295844221098)) (node (lf 69825498701911) (lf 8265006130714777223212) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002337) (lf 846751500763136008) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 78074721714190) (lf 1409359877)) (node (lf 57727649128457) (lf 1035935128356700206) (lf 891806189405683738) (lf 57727649128457)) (node (lf 106115691421873) (lf 6641602569237720039448) (lf 106115691421873) (lf 106115691421873)) (node (lf 13282196222757368004680) (lf 9372081021903331885156) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96217938911367) (lf 3342703) (lf 1044931879969292336) (lf 96217938911367)) (node (lf 61026184060943) (lf 1008916277022687304) (lf 999902477677985824) (lf 61026184060943)) (node (lf 15101206729) (lf 9150485866255372320796) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 127555362160672) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 878294296514854936) (lf 1152999578522615822) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 85772107743256) (lf 8560262117887677497380) (lf 93696104730989123072213014)) (node (lf 103972048137830297449857048) (lf 9297942731852075089960) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16846119099) (lf 891789701160681480) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756950164884652056) (lf 1008913529518686238) (lf 81371242692628) (lf 10625756950164884652056)) (node (lf 35738221977645) (lf 136350985551916) (lf 1044931877956026416) (lf 35738221977645)) (node (lf 1144037465621479638) (lf 7822230230848925761582) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17248821441) (lf 8191093033839028895752) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 93467883946010) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 1008913530995081268) (lf 999902477677985818) (lf 8560118009301034123400)) (node (lf 696393) (lf 6198817663272125448220) (lf 696393) (lf 696393)) (node (lf 136904835899593) (lf 98415418392584) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 1153030365654286406) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 1026937272601968724) (lf 140751448047648) (lf 1450033)) (node (lf 134705007239381) (lf 9372062967922403770396) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 98417700093994) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270046982634954770) (lf 1008889888743620632) (lf 990885386039672846) (lf 1270046982634954770)) (node (lf 1515577) (lf 92369446043676) (lf 990895283523518506) (lf 1515577)) (node (lf 136903762026649) (lf 9298059825442386935848) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249050845) (lf 936826796945555464) (lf 17249050845) (lf 17249050845))) (node (node (lf 55528088969251) (lf 878307491728326696) (lf 7305703368091958116372) (lf 55528088969251)) (node (lf 139100906021045) (lf 105565599039546) (lf 9445705846621486121020) (lf 139100906021045)) (node (lf 141302345474265) (lf 9150620984139798331438) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326217) (lf 7969786148149640167432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 118756651761696) (lf 9740061028098481635332)) (node (lf 8633913991695816810634) (lf 963877535123947578) (lf 122053173428250) (lf 8633913991695816810634)) (node (lf 5973286983) (lf 6641602571436743295004) (lf 5973286983) (lf 5973286983)) (node (lf 16980467885) (lf 108863664783430) (lf 16980467885) (lf 16980467885))) (node (node (lf 117108525670533) (lf 11275427880) (lf 1044957168736731230) (lf 117108525670533)) (node (lf 12953460911) (lf 1117010368419266646) (lf 7305676355290286866468) (lf 12953460911)) (node (lf 122610110881991) (lf 9297969747952281223198) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 103366106398780) (lf 974951) (lf 974951))) (node (node (lf 120958896808076) (lf 783712106397941788) (lf 8560136005003482988558) (lf 120958896808076)) (node (lf 12953526425) (lf 94568603549726) (lf 1044928579421143082) (lf 12953526425)) (node (lf 1126021967399051474) (lf 6641611587432091074604) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099733975230) (lf 8191020976244990836744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 878297596391964716) (lf 999913476418420756) (lf 95119098552453)) (node (lf 9298023808193998979228) (lf 116561655005256) (lf 8560262136579375169606) (lf 9298023808193998979228)) (node (lf 7047258211) (lf 8265105220901695832128) (lf 7047258211) (lf 7047258211)) (node (lf 3162395) (lf 8560181037701221892104) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 78074721026062) (lf 1138823)) (node (lf 15503515811) (lf 837765197531136046) (lf 14764212250) (lf 15503515811)) (node (lf 17114325167) (lf 139654620758136) (lf 1153042465382465624) (lf 17114325167)) (node (lf 1108012517094375590) (lf 9372062992111659581512) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1171595) (lf 3359079) (lf 972870987396349994) (lf 1171595)) (node (lf 103915728511117) (lf 1035933476740448320) (lf 891809487940616224) (lf 103915728511117)) (node (lf 1044953874766045382) (lf 7822257242551085383708) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17248690353) (lf 1044933529370951694) (lf 17248690353) (lf 17248690353))) (node (node (lf 14429708439) (lf 15301959780) (lf 1044913185855062030) (lf 14429708439)) (node (lf 103915996881045) (lf 1144039662764933220) (lf 936857585150640164) (lf 103915996881045)) (node (lf 66526426882073) (lf 9150359772062875484200) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 1153057309192093790) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552427150) (lf 1144000076588236828) (lf 738671705165348884) (lf 999903581552427150)) (node (lf 1126004372998078634) (lf 136350717116456) (lf 990910677089189936) (lf 1126004372998078634)) (node (lf 1576329145255452758) (lf 9150485875051465343020) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17249067233) (lf 120955406123016) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 172037) (lf 3359031) (lf 792714907673296916) (lf 172037)) (node (lf 89464347826477860678582280) (lf 1135014320159031342) (lf 93465870680090) (lf 89464347826477860678582280)) (node (lf 141300197728441) (lf 9297933715856727310360) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257893) (lf 806222407751811080) (lf 15638257893) (lf 15638257893))) (node (node (lf 783713206178758790) (lf 3252619) (lf 972880883000999996) (lf 783713206178758790)) (node (lf 97318524510375) (lf 1035937874786959432) (lf 114362497417248) (lf 97318524510375)) (node (lf 14295916691) (lf 9298113862040845713436) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 891811143516471332) (lf 2056371) (lf 2056371))) (node (node (lf 119307280490633) (lf 878297595049787416) (lf 7305649321597894688782) (lf 119307280490633)) (node (lf 1515671) (lf 95667712540696) (lf 120957285810212) (lf 1515671)) (node (lf 119311441764505) (lf 7379535391378320605224) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020102025499227619388) (lf 999876092217769992) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10625756967207516209176) (lf 1116999920575774750) (lf 936838892378947604) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 102266258800686) (lf 8191246184813662093372) (lf 68723839311917)) (node (lf 1144036915530088606) (lf 7379562416274619760686) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260675) (lf 6494019600652427411464) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 118756651761690) (lf 10134560903)) (node (lf 10994520702001000833058) (lf 1035935128759353396) (lf 1044943972181000218) (lf 10994520702001000833058)) (node (lf 56630687899719) (lf 8264852999531353325596) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638012073) (lf 98415821291534) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 127557308612712) (lf 83418980840616371656237060)) (node (lf 35737416605737) (lf 1117009265149542484) (lf 118754638495776) (lf 35737416605737)) (node (lf 1098999269854716114) (lf 6641602572536254922782) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980582645) (lf 891811144321777712) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477275) (lf 1035911486507892760) (lf 7305703364793423233038) (lf 33537319477275)) (node (lf 8120639541) (lf 102265050841116) (lf 972891880130543658) (lf 8120639541)) (node (lf 136903761928345) (lf 8412724196293774934056) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980549821) (lf 639585921259388936) (lf 16980549821) (lf 16980549821))) (node (node (lf 55528894341157) (lf 954870334661230632) (lf 8560081965106489327636) (lf 55528894341157)) (node (lf 106115557138589) (lf 125356808634426) (lf 1153042463503417404) (lf 106115557138589)) (node (lf 1153045214564942040) (lf 9371810779537410097204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260687) (lf 9445525674049088651272) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152083657170950) (lf 3539285) (lf 9396142112) (lf 9740205152083657170950)) (node (lf 26941055131685) (lf 1116994971498381370) (lf 891802890870751264) (lf 26941055131685)) (node (lf 48933166964745) (lf 7822194192156302082076) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980418733) (lf 118759269433432) (lf 16980418733) (lf 16980418733))) (node (node (lf 7822122132367603810436) (lf 11678081070) (lf 1153049057351958632) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 1144031966183538774) (lf 765702103988781092) (lf 864788446912544936)) (node (lf 122609976631447) (lf 9150485867354883948574) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 135803646296134) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 864776899690758172) (lf 7969885230639977381902) (lf 18144022454295)) (node (lf 16711622809) (lf 109961766567966) (lf 7969840213335401267248) (lf 16711622809)) (node (lf 121510733455517) (lf 7822203208151649861676) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841401) (lf 738665108095582216) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229502117) (lf 864785695783780396) (lf 990910675210141716) (lf 125906229502117)) (node (lf 4362592287) (lf 138551887888456) (lf 1044943972583931974) (lf 4362592287)) (node (lf 15369789605) (lf 9298167925027583557696) (lf 15369789605) (lf 15369789605)) (node (lf 3293467) (lf 999913475613114376) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 8191327221019652587528) (lf 155653)) (node (lf 8412526037914533249156) (lf 963864887586111532) (lf 1044956069761974292) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 125359358771296) (lf 1153040265822339160) (lf 4228243487)) (node (lf 1099005867797004452) (lf 9150539933640156676168) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 92919001325701) (lf 3277145) (lf 114360216289316) (lf 92919001325701)) (node (lf 97318390292621) (lf 1144021520219095098) (lf 1153011673150554144) (lf 97318390292621)) (node (lf 57730333745161) (lf 6862972507520915324956) (lf 57730333745161) (lf 57730333745161)) (node (lf 201219084509230) (lf 127555362455656) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 1237015) (lf 13087752250) (lf 6272559595874242691086) (lf 1237015)) (node (lf 1532083) (lf 1117015862219309152) (lf 7969786163542802956324) (lf 1532083)) (node (lf 9076798002144061472918) (lf 9371954882630858309662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 118761215909976) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52231030448159) (lf 963856091493089308) (lf 114358739648526) (lf 52231030448159)) (node (lf 67623924883483) (lf 139648580960286) (lf 7969885249331675054128) (lf 67623924883483)) (node (lf 139103053717661) (lf 6862999537914772619308) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 972852292208508936) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335435) (lf 3326251) (lf 846754804666957838) (lf 1335435)) (node (lf 1384489) (lf 954858787842981934) (lf 891802890870751258) (lf 1384489)) (node (lf 35738221944865) (lf 6346436649659320827928) (lf 1153043565162528862) (lf 35738221944865)) (node (lf 66527500755017) (lf 9150593984532266614870) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 94568470126730) (lf 3309929) (lf 1153014972491497514) (lf 94568470126730)) (node (lf 11611185293) (lf 1135014321366990912) (lf 1044931877552914464) (lf 11611185293)) (node (lf 1044953874766045320) (lf 9297996768450533867548) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 111830139851395718072385586) (lf 16577593370) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 16644595832) (lf 846754799298019342) (lf 48929945329673)) (node (lf 9002857885867424759972) (lf 1144040762276560998) (lf 972891879727890468) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 7084333443002902364200) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599019) (lf 666609719791747080) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793625) (lf 837756401438113822) (lf 846758097832902676) (lf 53328528793625)) (node (lf 68723839311931) (lf 102266124582956) (lf 999920075367235632) (lf 68723839311931)) (node (lf 123710025195679) (lf 9371909854331165917228) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224751809) (lf 6272631650169745866760) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 120956212314132) (lf 10000375941)) (node (lf 128104447385737) (lf 900818890849321012) (lf 120958090608666) (lf 128104447385737)) (node (lf 1153027620231151800) (lf 9150485864056349065240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257865) (lf 806241099449761800) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3473785) (lf 1153024868096147516) (lf 14161207443)) (node (lf 105015105904783) (lf 1135017070347386952) (lf 108859033698336) (lf 105015105904783)) (node (lf 1744981) (lf 9150593952646429409308) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1153019921904435236) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667668) (lf 864774700667502616) (lf 8560027918612425900046) (lf 972878684850667668)) (node (lf 1564839) (lf 116558433779736) (lf 7305703380186586021930) (lf 1564839)) (node (lf 119311441666201) (lf 8412580081105698816040) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224768189) (lf 639585915622244360) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 11476967587) (lf 783718703467708456) (lf 9445471637450629873684) (lf 11476967587)) (node (lf 68723570745373) (lf 126455514972206) (lf 1044949475376562236) (lf 68723570745373)) (node (lf 70925010280481) (lf 8412616113201252728878) (lf 70925010280481) (lf 70925010280481)) (node (lf 3547567) (lf 8191120055436793167880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 140746884644890) (lf 13355835527)) (node (lf 96218878664867) (lf 1144013270727770164) (lf 13959544858) (lf 96218878664867)) (node (lf 118210990497927) (lf 7379454319987958022172) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925291) (lf 12013633568) (lf 1925291) (lf 1925291))) (node (node (lf 117110136283283) (lf 3309953) (lf 1044953870201847896) (lf 117110136283283)) (node (lf 1369129474381430824) (lf 1144030866671910996) (lf 140752253354016) (lf 1369129474381430824)) (node (lf 1761367) (lf 8264916051025648255006) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 1044933531652653104) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 1135014318682636312) (lf 8560081961807954444302) (lf 103914386137229)) (node (lf 8120639529) (lf 123155772080156) (lf 1153035865225691178) (lf 8120639529)) (node (lf 9150593986187843141784) (lf 9150611973642008690728) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 70927023726687) (lf 6272559592575707807752) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88255274414894044026257412) (lf 1026927928699289640) (lf 8191201126827155750932) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 109964048269376) (lf 1153024867290693692) (lf 103915996946589)) (node (lf 6913040483) (lf 8486529196882861523002) (lf 6913040483) (lf 6913040483)) (node (lf 3227925) (lf 8560136001704948105224) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 120955406761992) (lf 286739)) (node (lf 3154452519) (lf 1026927928967725100) (lf 1153002877058138132) (lf 3154452519)) (node (lf 12953575599) (lf 139653010145376) (lf 140752254009472) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 9371954905720602493000) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 756688309476966532) (lf 3277151) (lf 1044925282899525668) (lf 756688309476966532)) (node (lf 11611234469) (lf 954870336271843392) (lf 114360618139680) (lf 11611234469)) (node (lf 128107668906183) (lf 6862999529118679597084) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908913) (lf 140749501988992) (lf 1908913) (lf 1908913))) (node (node (lf 10268893331) (lf 13423370312) (lf 7969660050658608447502) (lf 10268893331)) (node (lf 33538661720085) (lf 1144037459983581280) (lf 792723701753053220) (lf 33538661720085)) (node (lf 48934106603593) (lf 6862963506918730334248) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641107641) (lf 127557308932200) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218043535) (lf 1026906486276390940) (lf 1044956069359321102) (lf 122606218043535)) (node (lf 105016045559979) (lf 102265856147496) (lf 9445624775231123537968) (lf 105016045559979)) (node (lf 1135028616763703452) (lf 7822257251347178405932) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926620958785) (lf 738665108095631368) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597603) (lf 3309873) (lf 120955809660942) (lf 1597603)) (node (lf 57727649128485) (lf 1008913530592428078) (lf 90167335747610) (lf 57727649128485)) (node (lf 96716463925156082222497824) (lf 9150341748868272947224) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66527500738601) (lf 9150621013826612281444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 148437156880390) (lf 3260783) (lf 972874285931233328) (lf 148437156880390)) (node (lf 26941189349391) (lf 954873085252239432) (lf 114361826246688) (lf 26941189349391)) (node (lf 1794187) (lf 9298023790048298139676) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 13960110112) (lf 2007251) (lf 2007251))) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 120955808776206) (lf 84628054252196339615170568)) (node (lf 466967) (lf 1144050657881211000) (lf 114360216043556) (lf 466967)) (node (lf 66526963769369) (lf 8412499016312405999656) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114816731) (lf 765688911594078216) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293661) (lf 954849991749959710) (lf 120956211429396) (lf 53330676293661)) (node (lf 33539064438813) (lf 123156845821996) (lf 8560289146082511536176) (lf 33539064438813)) (node (lf 122610245099679) (lf 9298276000423524368428) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249018081) (lf 936838891573641224) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1153002877863591956) (lf 1105927)) (node (lf 8560118009301034123428) (lf 963869285632622644) (lf 1153018270220419098) (lf 8560118009301034123428)) (node (lf 1630403) (lf 8265105198911463276568) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 1112511162878771208) (lf 16712016101) (lf 16712016101))) (node (node (lf 46731190542357) (lf 3219847) (lf 999907978323411014) (lf 46731190542357)) (node (lf 855780697969082510) (lf 963886881576763476) (lf 122059750096928) (lf 855780697969082510)) (node (lf 121510599237843) (lf 9298185919634883772444) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131061) (lf 114361223168042) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404224882845128286226) (lf 954846693215076376) (lf 6936741461720796839950) (lf 10404224882845128286226)) (node (lf 2023591) (lf 138548666662936) (lf 8560081977201117233194) (lf 2023591)) (node (lf 123709622493337) (lf 8412616109902717845544) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249050869) (lf 6493893499862860808200) (lf 17249050869) (lf 17249050869))) (node (node (lf 8338730055520019054755) (lf 837761898996252712) (lf 8560054943508725055508) (lf 8338730055520019054755)) (node (lf 106115557187757) (lf 105565196386356) (lf 8191327249606954909756) (lf 106115557187757)) (node (lf 123710025179345) (lf 8486529190285791756334) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 6936768480020026228744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3227975) (lf 103363488743456) (lf 1122313)) (node (lf 129204361715875) (lf 900827140340645946) (lf 118754638495770) (lf 129204361715875)) (node (lf 1035937878814244998) (lf 8486258964412544385052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2072811) (lf 98418102992944) (lf 2072811) (lf 2072811))) (node (node (lf 99516071190661) (lf 13087506460) (lf 127558113919080) (lf 99516071190661)) (node (lf 11879702701) (lf 1026938375871692886) (lf 140746079191072) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 7379481342685233922078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443416757) (lf 114361826730044) (lf 16443416757) (lf 16443416757))) (node (node (lf 103364630315148) (lf 756690508633669660) (lf 936852086116024334) (lf 103364630315148)) (node (lf 12416622745) (lf 138548935098396) (lf 1044956071238369322) (lf 12416622745)) (node (lf 16846135515) (lf 9371981909726180720680) (lf 16846135515) (lf 16846135515)) (node (lf 141304358756543) (lf 936830095480487944) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517413499043) (lf 1135014319756378152) (lf 8560181044298291658772) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 136352327729216) (lf 1044949476047650886) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 8486403099391829803072) (lf 15504007331) (lf 15504007331)) (node (lf 3408153) (lf 7969885227341442498568) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 9445777875628221857800) (lf 1204357)) (node (lf 11745435815) (lf 1135014320024813612) (lf 103358119804954) (lf 11745435815)) (node (lf 12819325087) (lf 136354877866086) (lf 999920078051590232) (lf 12819325087)) (node (lf 1108013067185963174) (lf 9298194951023394340936) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 900812294652502150) (lf 3514795) (lf 846770197829746730) (lf 900812294652502150)) (node (lf 103915728511141) (lf 1008913531800387648) (lf 93465870680096) (lf 103915728511141)) (node (lf 119311039013001) (lf 9297969746852769595420) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248886993) (lf 806241099852414990) (lf 17248886993) (lf 17248886993))) (node (node (lf 10671546515) (lf 14362894422) (lf 792711602964217870) (lf 10671546515)) (node (lf 103916265447589) (lf 1135032459752079460) (lf 990895283120865316) (lf 103916265447589)) (node (lf 66526963769431) (lf 8264916056523206393896) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 1153040263876182104) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122058542669974) (lf 1116999920441557020) (lf 1044913186258354190) (lf 122058542669974)) (node (lf 9224227824150620029098) (lf 123156577386536) (lf 1044949474571255856) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 9150449846254446313516) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002305) (lf 891787497707929608) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 1152999579328708622) (lf 2483101701)) (node (lf 89462576903014139050622984) (lf 1116988374428614702) (lf 114360618139674) (lf 89462576903014139050622984)) (node (lf 141300197744829) (lf 6862963498122637312024) (lf 141300197744829) (lf 141300197744829)) (node (lf 13282128667113555558440) (lf 9372081032898448162936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86871016292486) (lf 3482023) (lf 96766419386416) (lf 86871016292486)) (node (lf 25841409253391) (lf 1008916280780783688) (lf 1044938474622779424) (lf 25841409253391)) (node (lf 15034097864) (lf 9298059818845317169180) (lf 15034097864) (lf 15034097864)) (node (lf 2023603) (lf 7382392864) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507029) (lf 774702708119928856) (lf 6272631653468280750094) (lf 119307280507029)) (node (lf 1515699) (lf 86871619387416) (lf 972867686848200740) (lf 1515699)) (node (lf 123709622509781) (lf 9371729708147047514152) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372081034554964132026) (lf 114358605643784) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87046201075363972919820312) (lf 1026907585788018718) (lf 1153002877057499156) (lf 87046201075363972919820312)) (node (lf 35738221977629) (lf 138550008840236) (lf 9445777897618454413360) (lf 35738221977629)) (node (lf 1008928926708973726) (lf 8264952088618760306734) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9482770506747171569856) (lf 8560027915313891016712) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 96766418878490) (lf 4764803079)) (node (lf 8560118009301034107016) (lf 1026919680415924276) (lf 1153024867290284058) (lf 8560118009301034107016)) (node (lf 6778691657) (lf 6641539521041959993372) (lf 6778691657) (lf 6778691657)) (node (lf 136904835899561) (lf 135798813736968) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 118761215590488) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 1026937276360065108) (lf 120960775290912) (lf 26941189365801)) (node (lf 121510599237781) (lf 8264898036627138740254) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564565) (lf 1153019922307088426) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270046982769172498) (lf 1008913529116033048) (lf 8560054940210190172174) (lf 1270046982769172498)) (node (lf 4362543157) (lf 94568469331996) (lf 936857585553293354) (lf 4362543157)) (node (lf 136904298930377) (lf 9371846801737359360040) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249050813) (lf 7969633025762309292040) (lf 17249050813) (lf 17249050813))) (node (node (lf 29140078370853) (lf 900812293779554344) (lf 936845489448812564) (lf 29140078370853)) (node (lf 103916399599773) (lf 109963645616186) (lf 999920076172542012) (lf 103916399599773)) (node (lf 141302345474257) (lf 7084387492795500675124) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162383) (lf 990888684171952136) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 14765096992) (lf 9740205143286557491204)) (node (lf 8633913990596238000266) (lf 1008908580441292858) (lf 1153049056546455578) (lf 8633913990596238000266)) (node (lf 7047028807) (lf 6862963500321660567580) (lf 7047028807) (lf 7047028807)) (node (lf 2072805) (lf 135802974732358) (lf 2072805) (lf 2072805))) (node (node (lf 117110136348821) (lf 13087604776) (lf 122055186825310) (lf 117110136348821)) (node (lf 106114751766697) (lf 1135024763170685014) (lf 936842191987621924) (lf 106114751766697)) (node (lf 122610110881943) (lf 7084387480700872769566) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 1153024870713393212) (lf 974935) (lf 974935))) (node (node (lf 990895282651824268) (lf 878297595318222876) (lf 846754802653691918) (lf 990895282651824268)) (node (lf 16711688377) (lf 95668115193886) (lf 9445777894319919530026) (lf 16711688377)) (node (lf 123709890978005) (lf 6862972516317008347180) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153061708849987774) (lf 8559955857719852957704) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125905692598437) (lf 810742500255236140) (lf 1044949472692207636) (lf 125905692598437)) (node (lf 1564735) (lf 117661166649416) (lf 972886378545872966) (lf 1564735)) (node (lf 7047258149) (lf 9150548936441364922432) (lf 7047258149) (lf 7047258149)) (node (lf 3195163) (lf 9445624753240890982408) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 78074721075214) (lf 1204359)) (node (lf 11745419399) (lf 864786795295408174) (lf 127550328406042) (lf 11745419399)) (node (lf 17114325151) (lf 139654889193596) (lf 999917871914795096) (lf 17114325151)) (node (lf 1908841) (lf 8265105231896812109908) (lf 1908841) (lf 1908841))) (node (node (lf 1400971) (lf 3539303) (lf 120957688709162) (lf 1400971)) (node (lf 12685025453) (lf 1035935129564659776) (lf 114361020842016) (lf 12685025453)) (node (lf 972891882211819656) (lf 8264979100320919928860) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753059315888) (lf 98415821045774) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14429642887) (lf 15302418532) (lf 78072707760142) (lf 14429642887)) (node (lf 134702859460773) (lf 1117019164512288870) (lf 7969885242734605287460) (lf 134702859460773)) (node (lf 53332287332425) (lf 9297933724652820332584) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523849851) (lf 127555362209896) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022470681) (lf 1144021518205829148) (lf 114359141613588) (lf 18144022470681)) (node (lf 1548349) (lf 138549740404776) (lf 8191327243009885143088) (lf 1548349)) (node (lf 1576312652513853470) (lf 7896161321232462676012) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17249067201) (lf 999873890375434248) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 303109) (lf 3408183) (lf 846758103201841172) (lf 303109)) (node (lf 92919941079177) (lf 1144009972192886830) (lf 846773490995822618) (lf 92919941079177)) (node (lf 141300197728433) (lf 9371720692151699734552) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835916005) (lf 666607519627640840) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3375481) (lf 120958896668732) (lf 1204243)) (node (lf 97318524510351) (lf 1035937878545055816) (lf 972886377069330464) (lf 97318524510351)) (node (lf 14698602707) (lf 8265105201110486532124) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 114361223118884) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007061) (lf 810731505138958360) (lf 936838891976294414) (lf 119309428007061)) (node (lf 2023609) (lf 98966247473176) (lf 1153042461892804644) (lf 2023609)) (node (lf 123709622509769) (lf 9297996775047603634216) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065756220) (lf 1044912088491556872) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1335331) (lf 1134993976845107230) (lf 990882087907393556) (lf 1335331)) (node (lf 68723839311901) (lf 105564793733166) (lf 9445624781828193304636) (lf 68723839311901)) (node (lf 1843297) (lf 8265006131814288850990) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7305676339897124077576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 14765096986) (lf 11208302727)) (node (lf 1342097980676988962) (lf 1116991672963498036) (lf 118761215164442) (lf 1342097980676988962)) (node (lf 1468229559387750471) (lf 9150296715071022415900) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835670185) (lf 135799216635918) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 86321931657363) (lf 3408255) (lf 13959790702) (lf 86321931657363)) (node (lf 11215908654132681343016) (lf 1117009268907638868) (lf 1153040260453302304) (lf 11215908654132681343016)) (node (lf 990910679573217428) (lf 6862963501421172195358) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114405) (lf 1112497971423395888) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 1035935126880305176) (lf 936845489046159374) (lf 33537051025429)) (node (lf 4362543145) (lf 105563585773596) (lf 120960239091754) (lf 4362543145)) (node (lf 9150593986187843240136) (lf 9150593959243499175976) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 139104664395965) (lf 9445372551661757775880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88253503491431971867082756) (lf 963862688562855976) (lf 792714905660030996) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 126456320278586) (lf 8560289152679581302844) (lf 139101174472885)) (node (lf 1153045214564942032) (lf 9298023806540972556346) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 7305757404690416893960) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170948) (lf 3359063) (lf 140746884644896) (lf 9740205152083657170948)) (node (lf 33538393350187) (lf 1116999922454822970) (lf 114360215437344) (lf 33538393350187)) (node (lf 57729259986953) (lf 8264916049926136627228) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554170441900) (lf 135804182691928) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 7822230220957885309074) (lf 13087653934) (lf 140746884644974) (lf 7822230220957885309074)) (node (lf 434227) (lf 1026943869671735392) (lf 9445498667844487168036) (lf 434227)) (node (lf 122609976533143) (lf 9298059819944828796958) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 1044943977214443590) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 900805696709787676) (lf 972891878251495438) (lf 18144022454287)) (node (lf 1531963) (lf 117658348077086) (lf 990895283926171696) (lf 1531963)) (node (lf 139103053766813) (lf 8264925065921484406828) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841377) (lf 765686706262458376) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229436549) (lf 900814492802809900) (lf 8560262109091584475156) (lf 125906229436549)) (node (lf 8523358271) (lf 139651399532616) (lf 120960776274008) (lf 8523358271)) (node (lf 16443580645) (lf 9371954901322555981888) (lf 16443580645) (lf 16443580645)) (node (lf 3326235) (lf 1044949471886901256) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 8560262102494514708488) (lf 286725)) (node (lf 8412526040113556504708) (lf 963877534184423468) (lf 120956212068372) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 126458870415456) (lf 122060556337246) (lf 8523341871)) (node (lf 1892455) (lf 9298113886230101524552) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 3162463) (lf 972867688861466660) (lf 110511187370117)) (node (lf 11879686315) (lf 900825487919087680) (lf 792726996127137824) (lf 11879686315)) (node (lf 119311039013063) (lf 7084333436405832597532) (lf 119311039013063) (lf 119311039013063)) (node (lf 1648386740300070958) (lf 135805256433768) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 2080579607) (lf 12886040640) (lf 6493920524759159963662) (lf 2080579607)) (node (lf 1466531) (lf 1117015865977405536) (lf 990888686051000356) (lf 1466531)) (node (lf 9076798001593970114710) (lf 9371981904228622581790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 14765654195) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915351) (lf 963877533110681628) (lf 8191327224318187470862) (lf 52228882915351)) (node (lf 94905178124558541550665770) (lf 94569274638376) (lf 990900781484392496) (lf 94905178124558541550665770)) (node (lf 1135030266232520916) (lf 7084360466799689891884) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889590881) (lf 120955406073864) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597579) (lf 3178801) (lf 891790800940744718) (lf 1597579)) (node (lf 22542605918217) (lf 954870335063883822) (lf 114360215437338) (lf 22542605918217)) (node (lf 70922862567473) (lf 6420223625954293252120) (lf 127558113673320) (lf 70922862567473)) (node (lf 66527500754985) (lf 9298276029010826690656) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3162479) (lf 846773496364630064) (lf 1171471)) (node (lf 12684992653) (lf 1144019867797536832) (lf 96764405612576) (lf 12684992653)) (node (lf 1794243) (lf 7822284264148849655836) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 135804584968218) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233353) (lf 16912572540) (lf 891790796242812942) (lf 48930482233353)) (node (lf 9002857885867424759956) (lf 1135043454868357240) (lf 120960239042596) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 7379481348182792060968) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599003) (lf 76974940962824) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293663) (lf 864777999202385950) (lf 891794094777696276) (lf 53330676293663)) (node (lf 33539064504365) (lf 105564659515436) (lf 1044956071641022512) (lf 33539064504365)) (node (lf 140202833862871) (lf 9371954890327439704108) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050849) (lf 6493992579054663139336) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 999880490532716564) (lf 11074117765)) (node (lf 101716705222793) (lf 900827139937992756) (lf 999895880608120858) (lf 101716705222793)) (node (lf 1153027620231151792) (lf 7896161310237346398232) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257833) (lf 891787497708085256) (lf 15638257833) (lf 15638257833))) (node (node (lf 945853788350218387) (lf 3506553) (lf 114362497990726) (lf 945853788350218387)) (node (lf 7010555477762724118670) (lf 1144024265844047944) (lf 1153030364848504864) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 9371954881531346681884) (lf 5973385237) (lf 5973385237)) (node (lf 8389599349) (lf 806241101731463210) (lf 8389599349) (lf 8389599349))) (node (node (lf 972878684850667656) (lf 878307490654584856) (lf 738668411596603406) (lf 972878684850667656)) (node (lf 1564823) (lf 117657945423896) (lf 936845490925207594) (lf 1564823)) (node (lf 136903762043033) (lf 9150449844055423057960) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599005) (lf 639585916024897544) (lf 16980599005) (lf 16980599005))) (node (node (lf 15235063971) (lf 878297596123529256) (lf 6494019607249497178132) (lf 15235063971)) (node (lf 95507501207548606221221916) (lf 136351119769646) (lf 114361826656316) (lf 95507501207548606221221916)) (node (lf 123710025212121) (lf 8486403089496225153070) (lf 123710025212121) (lf 123710025212121)) (node (lf 3383707) (lf 8560054936911655288840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 90169349013536) (lf 13355901063)) (node (lf 102816082665643) (lf 1144021519816441908) (lf 140751448047642) (lf 102816082665643)) (node (lf 127008023044231) (lf 7822176177757792567324) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772442795) (lf 16577036320) (lf 15772442795) (lf 15772442795))) (node (node (lf 86321931657349) (lf 10201686040) (lf 118756651941976) (lf 86321931657349)) (node (lf 1369129474381414440) (lf 1008923973604081750) (lf 1044957166320730144) (lf 1369129474381414440)) (node (lf 52232775721031) (lf 9297933719155262193694) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 98418102747184) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 1143997877564981272) (lf 792711607125147662) (lf 121506572181645)) (node (lf 8120639513) (lf 125354795368476) (lf 990910676686536746) (lf 8120639513)) (node (lf 9150593986187708924056) (lf 9371972902526925963304) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 70927023595583) (lf 6493920521460625080328) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 88255274414894044227608580) (lf 1035920282600914984) (lf 9445579723841686962196) (lf 88255274414894044227608580)) (node (lf 139100905971885) (lf 123158187999296) (lf 972891882009591878) (lf 139100905971885)) (node (lf 15504023779) (lf 9298194943326812946490) (lf 15504023779) (lf 15504023779)) (node (lf 3277077) (lf 846751504118808584) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1161947396767268868) (lf 3227941) (lf 1153042460013756424) (lf 1161947396767268868)) (node (lf 6912548903) (lf 1035935128222482476) (lf 90162369658906) (lf 6912548903)) (node (lf 12953575583) (lf 126459138850916) (lf 122059750228062) (lf 12953575583)) (node (lf 128108608643271) (lf 8486529204579442917448) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 900803497552822404) (lf 3293535) (lf 90169349619748) (lf 900803497552822404)) (node (lf 103915460059277) (lf 963875882702389312) (lf 120957687906336) (lf 103915460059277)) (node (lf 119310502125705) (lf 7084360458003596869660) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 140754065391744) (lf 2105553) (lf 2105553))) (node (node (lf 10671562903) (lf 14228217940) (lf 8559955861018387841038) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 1144037463741677664) (lf 9445525689442251440164) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 7084324435803647606824) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 13960110190) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 122608365592719) (lf 1026927927893983260) (lf 120955809415182) (lf 122608365592719)) (node (lf 138001528627387) (lf 105564391079976) (lf 972891880533196848) (lf 138001528627387)) (node (lf 1135030266232471708) (lf 9150422824656682041388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14167680482238152835136) (lf 765686706262507528) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 999877191997833230) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1026927929101942830) (lf 792726996127137818) (lf 31338833158153)) (node (lf 96718788228421268288241712) (lf 9371702677753190219800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731139051561) (lf 9298194966416557129828) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 148437157003279) (lf 3285391) (lf 120958091362352) (lf 148437157003279)) (node (lf 61026184060971) (lf 963880280748900424) (lf 972880879511109664) (lf 61026184060971)) (node (lf 1925259) (lf 9371810766343270563868) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 16577593376) (lf 2007219) (lf 2007219))) (node (node (lf 84628054252200188107210760) (lf 711652313336627224) (lf 1044913185855111182) (lf 84628054252200188107210760)) (node (lf 417815) (lf 1144052853146370172) (lf 1153035864823037988) (lf 417815)) (node (lf 66526426767385) (lf 8486285992607378423848) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114816699) (lf 792710509358350344) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293657) (lf 963857191004717086) (lf 999880487445200916) (lf 53330676293657)) (node (lf 68723570860077) (lf 125355869110316) (lf 999895881682239536) (lf 68723570860077)) (node (lf 140202699612319) (lf 9372062976718496792620) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018049) (lf 7969732104954111623176) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 9395503130) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 963877534721294388) (lf 114361826246682) (lf 8560081976655523119240)) (node (lf 1728707) (lf 9150548914451132366872) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 1044933528968298504) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 3375485) (lf 1044943974597197894) (lf 46732801155093)) (node (lf 855780697969049742) (lf 1008922874092453972) (lf 127557308317728) (lf 855780697969049742)) (node (lf 119311307530389) (lf 9150620974244193681436) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 114360618770474) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270031589472165906) (lf 954870333587488792) (lf 936842190511226894) (lf 1270031589472165906)) (node (lf 2023575) (lf 139648178307096) (lf 936852087995072554) (lf 2023575)) (node (lf 136903762026697) (lf 8486403086197690269736) (lf 136903762026697) (lf 136903762026697)) (node (lf 141304224719069) (lf 6936615357632695353352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351717) (lf 878304193193394216) (lf 765693307895758868) (lf 1351717)) (node (lf 106115557187741) (lf 125356405981236) (lf 8560262131081817030716) (lf 106115557187741)) (node (lf 141302345490649) (lf 9150611976940543574062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260681) (lf 7305703361494888349704) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666164743) (lf 3260743) (lf 108861046964256) (lf 22541666164743)) (node (lf 6862972516324592599178) (lf 954865384912748602) (lf 1153040260453302298) (lf 6862972516324592599178)) (node (lf 1035945575395639430) (lf 9150341751067296202780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925293) (lf 135801498337328) (lf 1925293) (lf 1925293))) (node (node (lf 117108257235077) (lf 10604339230) (lf 14765097070) (lf 117108257235077)) (node (lf 106114751783081) (lf 1035945571368353878) (lf 6494019616045590200356) (lf 106114751783081)) (node (lf 122610110882003) (lf 6862999530218191224862) (lf 122610110882003) (lf 122610110882003)) (node (lf 991351) (lf 972880885618245692) (lf 991351) (lf 991351))) (node (node (lf 120956816359564) (lf 774704907143184412) (lf 990895281644470286) (lf 120956816359564)) (node (lf 16711622837) (lf 139648446742556) (lf 120957688463402) (lf 16711622837)) (node (lf 14967070931) (lf 9298275998224501112872) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619870) (lf 7969660047360073564168) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125906229436579) (lf 1144006673658003496) (lf 972891878654148628) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 138551351017536) (lf 114362497744966) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 9150485886046581620800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490073) (lf 990900778800037896) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1152996279988371464) (lf 1335429)) (node (lf 15503532199) (lf 1144008872681259052) (lf 13958905882) (lf 15503532199)) (node (lf 17114325179) (lf 139653412798566) (lf 1044956074325377112) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 9371981927318366765128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900812294652502148) (lf 3391845) (lf 891806194103533610) (lf 900812294652502148)) (node (lf 97318390243469) (lf 1026926277485690944) (lf 1153014971685486624) (lf 97318390243469)) (node (lf 128107132035209) (lf 7084387479601361141788) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248886961) (lf 891811142040076302) (lf 17248886961) (lf 17248886961))) (node (node (lf 14429642899) (lf 15033524320) (lf 114358738960398) (lf 14429642899)) (node (lf 103916265447573) (lf 1135032463510175844) (lf 8560136017098110894116) (lf 103916265447573)) (node (lf 53332287348761) (lf 8412490009113151242280) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 140754066047104) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 122058542669966) (lf 1134992877333479452) (lf 1152999578523254798) (lf 122058542669966)) (node (lf 1126004373065261234) (lf 125355600674856) (lf 114361021349936) (lf 1126004373065261234)) (node (lf 69825498701855) (lf 9298023798844391161900) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067257) (lf 114358336356360) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 73733) (lf 3506485) (lf 81373255958548) (lf 73733)) (node (lf 89464347826477860678582308) (lf 1116999921649516590) (lf 999892582073188378) (lf 89464347826477860678582308)) (node (lf 141300197744817) (lf 7084324427007554584600) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196222757367775272) (lf 98415687041032) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 95667109314694) (lf 3359091) (lf 1153018271026380848) (lf 95667109314694)) (node (lf 61026049810447) (lf 1026930675532202056) (lf 103361475477536) (lf 61026049810447)) (node (lf 5839167571) (lf 8486457122796149047324) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 806237802793877540) (lf 2056419) (lf 2056419))) (node (node (lf 119307280507017) (lf 878296495538143256) (lf 6493992582353198022670) (lf 119307280507017)) (node (lf 1564857) (lf 92369177608216) (lf 999920074561929252) (lf 1564857)) (node (lf 119311441764553) (lf 7084360464600666636328) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 972854494453497864) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225564) (lf 1035914785042776094) (lf 6493992585651732906004) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 139649520484396) (lf 1153018270220927024) (lf 68723839311925)) (node (lf 1144037465621479582) (lf 9297969756748374245422) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195139) (lf 738665113061720072) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 108861046964250) (lf 4764852231)) (node (lf 1400875) (lf 1026927929504596020) (lf 114362497417242) (lf 1400875)) (node (lf 1459221260487163908) (lf 6862900449926877265948) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16712016073) (lf 1153019920025387016) (lf 16712016073) (lf 16712016073))) (node (node (lf 83418980840616371656237074) (lf 3539325) (lf 14765654156) (lf 83418980840616371656237074)) (node (lf 35737416622125) (lf 1035944471856726100) (lf 999917870841004064) (lf 35737416622125)) (node (lf 134704738771093) (lf 9371702681051725103134) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 846775148047990832) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 1026904287253135384) (lf 765690009360875534) (lf 1286173)) (node (lf 3825639465) (lf 95667980976156) (lf 7969885246033140170794) (lf 3825639465)) (node (lf 123709622395033) (lf 8412670153098246389800) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224522429) (lf 8190993954647226564616) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 55528357437477) (lf 900827139132686376) (lf 7969786154746709934100) (lf 55528357437477)) (node (lf 139100906021021) (lf 116560715481146) (lf 1044956072446328892) (lf 139100906021021)) (node (lf 141302345441489) (lf 9297996781644673400884) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211535) (lf 8560081958509419560968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 122055186694176) (lf 9740205152082650513412)) (node (lf 8633913991695749628042) (lf 1008913531397734458) (lf 792723697592205344) (lf 8633913991695749628042)) (node (lf 4899528713) (lf 7084324429206577840156) (lf 4899528713) (lf 4899528713)) (node (lf 1876141) (lf 13960110220) (lf 1876141) (lf 1876141))) (node (node (lf 117110136283269) (lf 11543863340) (lf 1153043559793819742) (lf 117110136283269)) (node (lf 12953460909) (lf 1135024766928781398) (lf 8191120070829955956772) (lf 12953460909)) (node (lf 119311441649815) (lf 8265006123018195828766) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 1153057306910392380) (lf 2040055) (lf 2040055))) (node (node (lf 990895282651824268) (lf 810733704162213916) (lf 9445579720543152078862) (lf 990895282651824268)) (node (lf 12416524441) (lf 102265185058846) (lf 7305757426680649449520) (lf 12416524441)) (node (lf 123709890977949) (lf 7084333445201925619756) (lf 123709890977949) (lf 123709890977949)) (node (lf 1148555360443547838) (lf 666607519023661064) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 878300894926897196) (lf 114359142301716) (lf 125906229469349)) (node (lf 4362592315) (lf 126457259802696) (lf 1044956073117417542) (lf 4362592315)) (node (lf 13134604255219359170596) (lf 8412724209487914467392) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244315) (lf 972891877848842248) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 738668413609869326) (lf 1335431)) (node (lf 15503581351) (lf 878307492130979886) (lf 7382237210) (lf 15503581351)) (node (lf 1581121) (lf 7822122132363240767512) (lf 1153040260453482584) (lf 1581121)) (node (lf 66527500755045) (lf 9150548947436481200212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907278172292) (lf 3178857) (lf 999892585160622122) (lf 774704907278172292)) (node (lf 11879686285) (lf 1116998270033264704) (lf 972874282441244704) (lf 11879686285)) (node (lf 1044949476249747592) (lf 8412553052910864777244) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007733) (lf 1153019920428040206) (lf 1007733) (lf 1007733))) (node (node (lf 1253401) (lf 15436177510) (lf 738668406630514702) (lf 1253401)) (node (lf 134702859460757) (lf 1135033559263707238) (lf 990900780679086116) (lf 134702859460757)) (node (lf 66526963769429) (lf 9371720700947792756776) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615675) (lf 1153049059969204328) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749213) (lf 756691608145297438) (lf 120956211380244) (lf 35736342749213)) (node (lf 35738222026805) (lf 139649252048936) (lf 8560262124484747264048) (lf 35738222026805)) (node (lf 1576329145255452702) (lf 9150539918246993887276) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358772929) (lf 1044909887320227848) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 891794099475628052) (lf 9463472261)) (node (lf 97318121824393) (lf 1144021519413788718) (lf 891809487940616218) (lf 97318121824393)) (node (lf 141300197695665) (lf 7822284261949826400280) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659657) (lf 74770213502984) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3408249) (lf 999902480765272124) (lf 1812111379)) (node (lf 97318524477583) (lf 1117002668079775816) (lf 120959567183904) (lf 97318524477583)) (node (lf 14430134419) (lf 9150548916650155622428) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 972875936809287716) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007049) (lf 878300893584719896) (lf 7969732108252646506510) (lf 119309428007049)) (node (lf 1564851) (lf 102264782405656) (lf 8560289139485441769508) (lf 1564851)) (node (lf 136904298930391) (lf 9371783751342576058408) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711438235534524476) (lf 76974941650952) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 2885984291) (lf 1144001176099864606) (lf 8191093040436098662420) (lf 2885984291)) (node (lf 33538661785629) (lf 109962840309806) (lf 972891881338503228) (lf 33538661785629)) (node (lf 70925010329689) (lf 8412580084404233699374) (lf 70925010329689) (lf 70925010329689)) (node (lf 3416479) (lf 936842190108573704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 122055186694170) (lf 13355786375)) (node (lf 1342104577880981547) (lf 1116999922052169780) (lf 14765654042) (lf 1342104577880981547)) (node (lf 1468220762355195910) (lf 9371657643955939688476) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9150634525732254580904) (lf 135799619289108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 3506559) (lf 140751448146048) (lf 99516071190675)) (node (lf 11215908654132681343016) (lf 1135023663659057236) (lf 122060555403296) (lf 11215908654132681343016)) (node (lf 1098997070630109332) (lf 7379472335485979164702) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712114389) (lf 114361223217200) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477269) (lf 1116976279800709144) (lf 7969786151448175050766) (lf 33537319477269)) (node (lf 4362543129) (lf 109961632350236) (lf 999913477894815786) (lf 4362543129)) (node (lf 8265118743802991411352) (lf 9298167911833444024360) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980353213) (lf 666607513386516488) (lf 16980353213) (lf 16980353213))) (node (node (lf 88255274414894044227608610) (lf 1008898684836642856) (lf 9445525680646158417940) (lf 88255274414894044227608610)) (node (lf 106115557073053) (lf 136351925076026) (lf 999902478752006204) (lf 106115557073053)) (node (lf 1153045214564909264) (lf 7822320309438543102010) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326223) (lf 936852085713371144) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001325703) (lf 3408215) (lf 765702106002047012) (lf 92919001325703)) (node (lf 33538124898341) (lf 1135009370007896122) (lf 120957285204000) (lf 33538124898341)) (node (lf 7047159881) (lf 8412490002516081475612) (lf 7047159881) (lf 7047159881)) (node (lf 69826438291503) (lf 14765416588) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 12080734260) (lf 666610811921399822) (lf 7822230218758660702340)) (node (lf 483379) (lf 1026943873429831776) (lf 6936768495413189017636) (lf 483379)) (node (lf 9076798002144061571270) (lf 9371846796239801221150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1112516664597741638) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 900827138327379996) (lf 120960238862350) (lf 52229017165851)) (node (lf 33539064422427) (lf 123155906297886) (lf 8560136023695180660784) (lf 33539064422427)) (node (lf 139103322218709) (lf 8412499018511429255212) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841345) (lf 792708304429334536) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6641602578041397330052) (lf 900827139401121836) (lf 972858890755178516) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 136353669906516) (lf 999917878491463768) (lf 4228341807)) (node (lf 15638241445) (lf 9298276011418640646208) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 114358336995336) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 972852293685411848) (lf 155655)) (node (lf 8412526040113757855876) (lf 1008900883859898412) (lf 1153042460819062804) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 136354475212896) (lf 127558114476136) (lf 8523341855)) (node (lf 61029942616135) (lf 8486466154184659615816) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 110512261111941) (lf 3211615) (lf 120957286055972) (lf 110512261111941)) (node (lf 103915460059301) (lf 900827140743299136) (lf 846770192460890144) (lf 103915460059301)) (node (lf 128107132035271) (lf 9150368772665060474908) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105577) (lf 12013633646) (lf 2105577) (lf 2105577))) (node (node (lf 5838675991) (lf 13087801408) (lf 7305577264003856629774) (lf 5838675991)) (node (lf 1466515) (lf 1135030260728823904) (lf 8191147092427720228900) (lf 1466515)) (node (lf 1777753) (lf 6420241649148895789096) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 16577691856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 52228882915343) (lf 1008892087766876188) (lf 8560262105793049591822) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 95668786282536) (lf 8191246178216592326704) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 9297969755648862617644) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889590849) (lf 1044909887320178696) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3211569) (lf 114358739894286) (lf 1335443)) (node (lf 57727112241161) (lf 963865987097739310) (lf 999889283538255898) (lf 57727112241161)) (node (lf 70922862567457) (lf 7084306412609045069848) (lf 1153049062720667752) (lf 70922862567457)) (node (lf 57731273269289) (lf 9372063005305799114848) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1215997190170861574) (lf 3211631) (lf 891809492638416944) (lf 1215997190170861574)) (node (lf 6936768500368374268044) (lf 1144021520621748288) (lf 1153018270220419104) (lf 6936768500368374268044)) (node (lf 1925315) (lf 8265006121918684200988) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 93461911257120) (lf 2056437) (lf 2056437))) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 114358739009550) (lf 84628054144109948558278664)) (node (lf 9002839869819446395028) (lf 1135043458626453624) (lf 999913477492162596) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 7822203205952626606120) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980598971) (lf 76974941011976) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342732825) (lf 900806796221415454) (lf 114359141662740) (lf 35736342732825)) (node (lf 33539064504349) (lf 109962706092076) (lf 120958091116592) (lf 33539064504349)) (node (lf 123710025162911) (lf 8486529189186280128556) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249050817) (lf 6936714436824497684488) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 1044916486806503444) (lf 11074183301)) (node (lf 128104984289417) (lf 954862086377865268) (lf 1044931877552914458) (lf 128104984289417)) (node (lf 1153027620231119024) (lf 8265096191712208519192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915977) (lf 114361222889480) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3539321) (lf 972886380559138886) (lf 1220629)) (node (lf 855780697969082534) (lf 1144024269602144328) (lf 118761215164448) (lf 855780697969082534)) (node (lf 7852433429) (lf 8486529180390187106332) (lf 7852433429) (lf 7852433429)) (node (lf 8121131109) (lf 846775147645337642) (lf 8121131109) (lf 8121131109))) (node (node (lf 972878684850651272) (lf 900803497686532120) (lf 9445471634152094990350) (lf 972878684850651272)) (node (lf 2023615) (lf 123155503644696) (lf 7969786166841337839658) (lf 2023615)) (node (lf 123709622493385) (lf 9298023796645367906344) (lf 123709622493385) (lf 123709622493385)) (node (lf 16980598973) (lf 6051171642093026263048) (lf 16980598973) (lf 16980598973))) (node (node (lf 11476983971) (lf 810740301231980584) (lf 936842190913880084) (lf 11476983971)) (node (lf 95509714830349899919622172) (lf 139649654702126) (lf 1153035866433650748) (lf 95509714830349899919622172)) (node (lf 123710025212113) (lf 9150485876150976970798) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178761) (lf 765686710825992200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 93467883946016) (lf 13356032135)) (node (lf 129204361732267) (lf 864793392365174842) (lf 999917870841004058) (lf 129204361732267)) (node (lf 1035945575462789314) (lf 8264898035527627112476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16846250155) (lf 98417297686564) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516339658901) (lf 13087473688) (lf 1153040261258936408) (lf 99516339658901)) (node (lf 97318524526761) (lf 1008923977362178134) (lf 122053173428256) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 9371720695450234617886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 114361826246707) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 1144021517937393688) (lf 9445525677347623534606) (lf 121508719730837)) (node (lf 12953526453) (lf 126454307012636) (lf 8560262121186212380714) (lf 12953526453)) (node (lf 14967087323) (lf 9150620980841263448104) (lf 14967087323) (lf 14967087323)) (node (lf 115457138711704186634747966) (lf 6936642379230459625480) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 95119098552483) (lf 1116999921246863400) (lf 936857584076898324) (lf 95119098552483)) (node (lf 139100905971869) (lf 125357211287616) (lf 120960239321158) (lf 139100905971869)) (node (lf 15369789603) (lf 7896107289032050409536) (lf 15369789603) (lf 15369789603)) (node (lf 3293461) (lf 9445579717244617195528) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 8560289124092278980616) (lf 1106053)) (node (lf 6912598055) (lf 1116999921515298860) (lf 93461307195418) (lf 6912598055)) (node (lf 17114341567) (lf 136354743648356) (lf 127557308366952) (lf 17114341567)) (node (lf 127008828350631) (lf 9150611991234194735176) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900812293645844612) (lf 3318163) (lf 1153011673956614180) (lf 900812293645844612)) (node (lf 12684992683) (lf 963877535526600768) (lf 999892582073188384) (lf 12684992683)) (node (lf 128106595147913) (lf 7822230220953321111580) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105521) (lf 78068748386318) (lf 2105521) (lf 2105521))) (node (node (lf 10268893319) (lf 14228676692) (lf 666610817558544398) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 1035953271707844708) (lf 7305757420083579682852) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 7379472340983537303592) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812360920) (lf 140751448465536) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 104464276177038) (lf 1035913685531148316) (lf 1153042460416409614) (lf 104464276177038)) (node (lf 138001394393259) (lf 109962437656616) (lf 120960239140912) (lf 138001394393259)) (node (lf 1826911) (lf 9297996777246626889772) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 792708304429383688) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1044913188271620110) (lf 1089541)) (node (lf 57727112224777) (lf 1035923581135798318) (lf 846770192460890138) (lf 57727112224777)) (node (lf 96718788228421268288241696) (lf 6420241640352802766872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500509225) (lf 9371981942711529554020) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1215997190170861574) (lf 3309935) (lf 999895883695505456) (lf 1215997190170861574)) (node (lf 26941189316623) (lf 963880284506996808) (lf 120958896013344) (lf 26941189316623)) (node (lf 128657491771530) (lf 8486403079600620503068) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056439) (lf 135804584968224) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107194376) (lf 756688309610414104) (lf 78072707809294) (lf 84628054252200188107194376)) (node (lf 516119) (lf 1144052856904466556) (lf 990910676283883556) (lf 516119)) (node (lf 103971162662587912732344344) (lf 9150368779262130241576) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846250171) (lf 846753704886894600) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625612834976808796184) (lf 1008893187278503966) (lf 1044916484389994516) (lf 10625612834976808796184)) (node (lf 68723570860061) (lf 126455380754476) (lf 9445732861622180626480) (lf 68723570860061)) (node (lf 140202699579551) (lf 7379508373079091216430) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956119745) (lf 990882087102087176) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 90169349013530) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 1008905281906409524) (lf 120958896013338) (lf 8560118005452542083208)) (node (lf 1859779) (lf 9150593950447406153752) (lf 1859779) (lf 1859779)) (node (lf 15638241449) (lf 1112516660436992008) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801187861) (lf 3391869) (lf 108861047291974) (lf 46732801187861)) (node (lf 855780147877691534) (lf 1008922877850550356) (lf 13959544864) (lf 855780147877691534)) (node (lf 121510330785941) (lf 9298275991627431346204) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 1044933531249999914) (lf 8389566549) (lf 8389566549))) (node (node (lf 1270046982769180699) (lf 963853892469833752) (lf 7969759129850410778638) (lf 1270046982769180699)) (node (lf 9076653869361316282518) (lf 86871887822876) (lf 7969840210036866383914) (lf 9076653869361316282518)) (node (lf 119311307448473) (lf 9150485872852442087464) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224719037) (lf 7305550239107557474312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29139809902627) (lf 864783496760524840) (lf 6936768486617095995412) (lf 29139809902627)) (node (lf 139101174472891) (lf 138550545711156) (lf 972880880987734076) (lf 139101174472891)) (node (lf 123709890961617) (lf 9371972905825460846638) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 936845488643506184) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 13959790624) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 963872584167505978) (lf 14764851226) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9297915703657241051164) (lf 1646665) (lf 1646665)) (node (lf 16980467941) (lf 103366106644540) (lf 16980467941) (lf 16980467941))) (node (node (lf 117110136316053) (lf 13087522846) (lf 140752253452416) (lf 117110136316053)) (node (lf 11879702697) (lf 1117010364661170262) (lf 6936741473815424745508) (lf 11879702697)) (node (lf 119311441748167) (lf 7084360459103108497438) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040503) (lf 1044938479656304700) (lf 1040503) (lf 1040503))) (node (node (lf 120958896808084) (lf 878296495806578716) (lf 8191201123528620867598) (lf 120958896808084)) (node (lf 12953526441) (lf 92369580261406) (lf 999892583147356202) (lf 12953526441)) (node (lf 16846151899) (lf 9372080988917983051816) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118619838) (lf 990873291008933896) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 99517413531813) (lf 1144021519011135528) (lf 120960238911508) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 139650862661696) (lf 990910678565584966) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8265096213702441074752) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8191246156226359771144) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 666610819571810318) (lf 1597573)) (node (lf 11745419427) (lf 878300895061114926) (lf 118753161642010) (lf 11745419427)) (node (lf 12819226783) (lf 138555109113976) (lf 120960775471192) (lf 12819226783)) (node (lf 1108013067185733798) (lf 9298276015816687157320) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1155211) (lf 3457381) (lf 114360618942506) (lf 1155211)) (node (lf 11879686309) (lf 1026927930309902400) (lf 846773490995822624) (lf 11879686309)) (node (lf 128107668906121) (lf 7379535384781250838556) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638077617) (lf 114361222938638) (lf 15638077617) (lf 15638077617))) (node (node (lf 10671546503) (lf 15033983072) (lf 972855590743392270) (lf 10671546503)) (node (lf 101716973625493) (lf 1144039659006836836) (lf 846766897281597476) (lf 101716973625493)) (node (lf 66526426882121) (lf 8486276985408123666472) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302006923448) (lf 1112516666208354398) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 999903581552427150) (lf 1135014318951071772) (lf 81366008152084) (lf 999903581552427150)) (node (lf 1126003273486450858) (lf 126455112319016) (lf 1153035865628344368) (lf 1126003273486450858)) (node (lf 69825364418591) (lf 8486403088396713525292) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969537) (lf 972852292208558088) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 738671712144752660) (lf 2483200005)) (node (lf 89464347826474012186542088) (lf 1135002772938129454) (lf 1044928579017981978) (lf 89464347826474012186542088)) (node (lf 106115557171377) (lf 7822194189957278826520) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282196222757233557544) (lf 135799082385416) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 95668115988618) (lf 3539315) (lf 114361826902076) (lf 95668115988618)) (node (lf 61026049777679) (lf 1026930679290298440) (lf 1153024867290284064) (lf 61026049777679)) (node (lf 14430150867) (lf 9150539909450900865052) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 806241101328810020) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 783709907374686232) (lf 6936714440123032567822) (lf 101715094446217)) (node (lf 1515687) (lf 94568200896536) (lf 1044956070835716132) (lf 1515687)) (node (lf 136903762043093) (lf 7084387486198430908456) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020102025499227619388) (lf 120955675410440) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10625756967207516225560) (lf 1116979578335592478) (lf 6936714443421567451156) (lf 10625756967207516225560)) (node (lf 35738221912093) (lf 98967723868206) (lf 936857586761252924) (lf 35738221912093)) (node (lf 1144037465621446814) (lf 7084387489496965791790) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 9445471630853560107016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 13959790618) (lf 9597689991)) (node (lf 32438747504683) (lf 1035926879670681652) (lf 120959567183898) (lf 32438747504683)) (node (lf 1630279) (lf 7895918118056491204636) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 1153057303420731400) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 122059750473822) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 1035944475614822484) (lf 1044953867785797664) (lf 35737416622121)) (node (lf 134705007206549) (lf 6420241643651337650206) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 1112492473865175088) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236565) (lf 1026927927625547800) (lf 6936768483318561112078) (lf 18143888236565)) (node (lf 3825639449) (lf 98966515908636) (lf 990900781081739306) (lf 3825639449)) (node (lf 136904298930329) (lf 8412679160297501147176) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980549853) (lf 8559928836122088685576) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528894308389) (lf 954855489308098600) (lf 990888684977258516) (lf 55528894308389)) (node (lf 106115557138605) (lf 123157785346106) (lf 120958896422972) (lf 106115557138605)) (node (lf 1013431976714764496) (lf 9298023803242437673012) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244303) (lf 792708308590264328) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869319544422404) (lf 3490133) (lf 127552744914976) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 1026922978950807610) (lf 846766893925957664) (lf 1417261)) (node (lf 57730333745223) (lf 7379472334386467536924) (lf 57730333745223) (lf 57730333745223)) (node (lf 2072749) (lf 16577593484) (lf 2072749) (lf 2072749))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 127552744964200) (lf 6641530511650192507012)) (node (lf 12953460905) (lf 1144031962425442390) (lf 8560054952304818077732) (lf 12953460905)) (node (lf 122609976631495) (lf 7896107270340352737310) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 114362498310214) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 837755301926486044) (lf 936857583674245134) (lf 1302559)) (node (lf 16711622825) (lf 105563719991326) (lf 936852088397725744) (lf 16711622825)) (node (lf 139103053766869) (lf 7379481350381815316524) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 74768938385416) (lf 2105473) (lf 2105473))) (node (node (lf 125905424130181) (lf 878304193461829676) (lf 1153035863749296148) (lf 125905424130181)) (node (lf 4362592303) (lf 136352864600136) (lf 120959567511622) (lf 4362592303)) (node (lf 15638241507) (lf 9150593972437638709312) (lf 15638241507) (lf 15638241507)) (node (lf 3277083) (lf 120960238813192) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 765690011374141454) (lf 1597575)) (node (lf 15503515783) (lf 900815592314437678) (lf 140746078552090) (lf 15503515783)) (node (lf 35738356162593) (lf 6198817661073102192664) (lf 1044957174105440350) (lf 35738356162593)) (node (lf 57731273498697) (lf 9150593983432754987092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 85771370446980) (lf 3211625) (lf 1044928581434409002) (lf 85771370446980)) (node (lf 103915460010125) (lf 1116999922857476160) (lf 120958090608672) (lf 103915460010125)) (node (lf 1044953874296258696) (lf 8486340029205837201436) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 958547) (lf 114361222987796) (lf 958547) (lf 958547))) (node (node (lf 18143619751945) (lf 15436636262) (lf 765690004797390862) (lf 18143619751945)) (node (lf 134702322458773) (lf 1135033563021803622) (lf 8560181053094384680996) (lf 134702322458773)) (node (lf 53332287332377) (lf 6641611585233067819048) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523833403) (lf 140749501890670) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793629) (lf 783713205909569566) (lf 1044916484389945364) (lf 53328528793629)) (node (lf 35738222026797) (lf 95669054717996) (lf 972874283917967408) (lf 35738222026797)) (node (lf 12913288357932668993566) (lf 9371900847131911159852) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 17249050873) (lf 74774172925960) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 114359142547476) (lf 10000343173)) (node (lf 97318121808009) (lf 864790093830291508) (lf 114361020842010) (lf 97318121808009)) (node (lf 869299194305118384) (lf 7822320290746845429784) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608659625) (lf 806234502379896840) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10134659219) (lf 3424633) (lf 1044938477039059004) (lf 10134659219)) (node (lf 105015240155279) (lf 1117002671837872200) (lf 999907975236206624) (lf 105015240155279)) (node (lf 14698569875) (lf 9371909845535072895004) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 999897534573559844) (lf 1728691) (lf 1728691))) (node (node (lf 828746454143238280) (lf 837753102903230488) (lf 990882087504740366) (lf 828746454143238280)) (node (lf 1466535) (lf 105563317338136) (lf 999889284612472868) (lf 1466535)) (node (lf 123709622509721) (lf 7379562412976084877352) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249050875) (lf 1152998479548645384) (lf 17249050875) (lf 17249050875))) (node (node (lf 6644080675) (lf 1144021518340046878) (lf 8560027921910960783380) (lf 6644080675)) (node (lf 68723570810925) (lf 116559910174766) (lf 120960239239228) (lf 68723570810925)) (node (lf 53332690018337) (lf 7822320302841473335342) (lf 53332690018337) (lf 53332690018337)) (node (lf 3482023) (lf 7969759126551875895304) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 127552744914970) (lf 10134610055)) (node (lf 1342104577746755618) (lf 1135006071473012788) (lf 122059750096922) (lf 1342104577746755618)) (node (lf 1468229558448218118) (lf 6346436651858344083484) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1925347) (lf 12013633562) (lf 1925347) (lf 1925347))) (node (node (lf 117108257235091) (lf 3539327) (lf 120960775716952) (lf 117108257235091)) (node (lf 1369121227842879528) (lf 1135023667417153620) (lf 127558113624096) (lf 1369121227842879528)) (node (lf 1098999269653364884) (lf 7822194193255813709854) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 1112507867028193328) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478020867438799962132) (lf 1116999920173121560) (lf 990888684574605326) (lf 10478020867438799962132)) (node (lf 8120705081) (lf 116558702215196) (lf 1044949474168602666) (lf 8120705081)) (node (lf 9150593986187843240088) (lf 9371954888128416448552) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445872513900345000124) (lf 666607513789169672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274378863047984037892) (lf 1008913530189774888) (lf 7305757411287486660628) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 138550948364346) (lf 9445732868219250393148) (lf 139101174472877)) (node (lf 1153045214430691536) (lf 7896107285733515526202) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178773) (lf 990895281241817096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3490135) (lf 792723703766319140) (lf 110511187370119)) (node (lf 33538393350181) (lf 1135014320964337722) (lf 1044925280483049504) (lf 33538393350181)) (node (lf 5973286921) (lf 9150359765465805717532) (lf 5973286921) (lf 5973286921)) (node (lf 201219084509286) (lf 16577691788) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 666610812324053006) (lf 7822230220957683957892)) (node (lf 417827) (lf 1035951068926492768) (lf 7305703376888051138596) (lf 417827)) (node (lf 9076798002144061571222) (lf 9150593953745941037086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 108863664537670) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 52229017165847) (lf 954848892238331932) (lf 999913476015767566) (lf 52229017165847)) (node (lf 67624059232283) (lf 136350046027806) (lf 846773494351364144) (lf 67624059232283)) (node (lf 123709890928797) (lf 8486285994806401679404) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023808609) (lf 846751500763086856) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113757855906) (lf 954857688331354156) (lf 9445705824631253565460) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 123159664394326) (lf 1044953874765250648) (lf 4228341791)) (node (lf 134705812644005) (lf 9372062987713613070400) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359007) (lf 1153035862943989768) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256637a833506e6256429b8549144f2a3457287890f062bcca5a8af692b3289c1b983350dea25645648a890a7a2b343c4878315ba52d45704a2786da0dcc19a86f5147e292c29e8a4f0f121e0c52f89b5a96a298a4acc02100220db41bc80fd06e623c400c85070dae256457680cd136a150404894bf1c7526d617d835106720cd404c8a8d136a0e74187882f0f7a1fac09481a1031e26b24acc373066e0cd4478809b0132256454689b529c6082c1678a2692b32264478895915da0334010801106da0de407e870b06e6008c00c85410122539c542806f1ee618b454a94ef8bca180c33a81fca9cf22644788959066e1bd4a7394e58d6a184a534c7890f0653b43938b2c92b329a4010801106da0de407e8339066a0264a72819912b1539e19a833301360e6429e88f115da033436b8351066e026428394e729da29cca71820b059e28a2a76c2fb0f0606b45408129073a1fb418787c11069539e19a86f50edd2bb61bc8373066a1bd44a1894f0a7a29be4a894c10f0652d44b24a69804200441b6837901fa0dcc19a833301360834a7394e314d226d619a8333013629bc1cc872d0e4e2bdc3be8af292b30064008895915da26d4066854101222ae40378f70a9cb0084008836d06f203f400c94e512b22bb4066854109e2024455c94eb80de3dcca74c4731ed15396010801106da0de407e8373066a0ccc04d820d29ce538ca728a698a7a29a449f94c10e4e0e62534c0cd14d1539619c8335066612ac04d809914de0e64396818f0b7129a61bc83350666026c00c80110a8214f404894e5156229a43c183990e5a2b12a73c37906e600640088a8d128615040668091150a539603786271ee5538e36b82fb06f20dcc1a883f5073a0cc441c87c5105a0c3c18680cd03a6075c4a7893312aa14f433c94c0a8a70cc4a2987e8a9c3087430b54df8db21c42a6ed4d50ee148be04d8999137a28ec50a922f1501536e1f08170a45f05241d58257245d536635c834ea9af11d448454d5895602640128023003200442d98c49031d534e37494c6a9a3025c010801107b203f40b64f7181323d047b881871eb946de06491b6a97715142d94f4f812e3c8a44ccf4f0d2e2264a5d88f8a99f1f043f654bba9762482a62c5af0331530e18186f70e5a1b02a5dc8f12986004400c865529760244a6254cd867a1b02504ca0903aa074c5294a099412075c4f954cb952a07544fc54c986020c8aa63c301064d531604d80991ffa3d4415a8fbc9e9f22647a754c192a225843c48942a97b04e404854b987fa095ca58c71d070b0bf41c24b258f122c927a7d4b91e9d3eee24b808e9e9f5304a5e80190022022c47c8921123a192c32a8919292224247a78459296224427a7c09b01323d3c7dd82ab1f9952ee32586552975530e32586551232242403788e50aa20b2aa60c8f1297a24844728655297f01bc48454bda97a248432594baa97b195449054bb8aa224241658918a967075411a4899a9662264a5cc641124152ce49086551211226604d8099059252cc44c54b791b221eaa5ac7210edd52ce3258920913311bc168861b0cba0bac178891d11e208343788919120a23d41ad81d5046a204ca5885e30f8a244444c84590c1552c629b82cb88a62432164c2c906860b2aa57c663295b026c0e1826ea957034ca54c8610fcb22b43f254a7896e1372190c301064152961818727072d312e181839088931bd462541478df208642f586128283051c19c8140888b112419a84449a8b35246a0877f1a89528e1ba81450692093aa50c79d081e1dc2a4fc37504a15276022947aa937025c021809e887b10f421a834ea93313c4234549790c6228e31987bb8f76228a050c09705460114050485f9172217aa4ac04302ca027aa49c3730e2d5246225846aa91b1bd41bb871696532ca4581878315391386a4683450ee5136e26d86ab09c1523e35386b709b1523637b84ff0d6e1db2129c2150c2d0936126833704a531361bb87149893043408585b3095600b2623cc47189231342848c4ea91703bc26e548986f21c5a625c3790e29311e6228c4b0a1a311a622c5130a3a311205ac09901692796311862f13c9521e10e85e50c25521636d870ea907274c3128ab8a903026405980b5011e023408c841706ea50f2a32c47b28c951fe04b844b00c611a401684b3016a02cc089841728fb169c0c9547b812e0282a3cc8c9103151de14a80a0a8eb05ec02a80a8a8e700cc1178074a8e31eec4104811911e2042a37d44304b5206e465881aa8db0134055546b80aa51a615880aaa887510c40d5467807608a423a946580a601d2a31c2ad04b5518636c8712a8bf008c00a82910141517601d822b0be6077aa2dc247011d51661b8844690cf232443354579016232c3e45455866220b4a29c8d91071514611f808ea89f0154055544d8486023a072c41b0e420392a25c8c90fa551263e3944791921fc2053c0a7288b1fcca21c8cb0fa9203645c880ca8831b3c39c543f87ea0bf412b839f07091e4625a84e881cb1bdc2d487910ee1036e06d80e5005950f637c8215069d50ee20a872d072950e61b88142a86f1bdca1ac21d0c3150ce10a8612a863150ca164649842a19242308614a85f0d4c17d81d907620c32a16c11109fd50ae1a9839d085918262f1860883e312b425381e703e200b2380c6ed0e01) (ReplayFast.packedGroup 6 0x2ad21c0c1d708a6251c06691bf0c42184455c422780460c2400888990dea066438886db04061b7436c86c30d4e23c44ac82270702108456e877b297e2b82210c89911e2256437a81990e221b0c36d86d90dba008c184801104060e0411384ab0b0a1a9c271802108422c4c3bd8b17081e1dc4a6a80fd12aa539c50482f5088d1086255858509c61bd422984210ab22b043bd8ac5081e5372210c1d70612008400880fd29ce52fca71438189561614008830900422b3457d81d708a62ac42ac80fd29ce2542113c01106aa0c2417d86f30042141c1c0870b159a2bec58381d7076a0c3441787bd0fd6114c558855901fa530408380cd237e04a40958421044d1c2e1c083550a0e1e24a7c8b1303ae1c2ca60855908a62b02385c2fb020e03340d6831107075394094438189561614008830900422a2454a81d708a62a142ac80fd29ce53020ccc8f10612256437984e30dea22642558099004200442838333066a0ce41b9870b06f22bb42a9854d01fa2b540cc8a891522250c36b80cd020e0e0c53388b5154a0e043908771031e16ca1c0ca890dae12ac04d8585240646748e48381044d22d637984e309561d842c884010b62089c904438381360e64393872d15421dec552419989c6009401084ab0982004418480fd06720cd419986f314de041c5348acd096a1b5c06683830d6a0664539872729862c1c3be8b0a83331b5c1aa82fb0de602641fa839d044e0c3c886919f105a1f1443d87910b1e061c0cc89ae87070d5417d809b07321b0453985e107ea0e74113830f2396467c41683830f8a22d43514a69820e0cdc19a833306aa1bcc271809b035a1e0c5348e3b073253b48078ae0a9db06b408386f30dae033409494ed0fd21dc43e2858f10f61e4271dc1070de61ad4a7f8615096a033422b812909d62c86a5b87e894d31e0c0128021095613041aa8b210d6a53fc36b80cd1c76530c53454ffa9f21c845704e3b8f1206b41aa82fb0dae033409494ed0fd21c843e28b1d14fa20e410695049643009401084ab098212b401186c10bda1e24339892495ab25642718025004212ac576854d0982154c1bc870b06e60ccc47883550dea226425680230032141c590846d2a022b54a6089510f06259439086c10ce617b256ac33506660d5417d86f30136041ca7f8acd15aa38eca7c8783025a2b843f487210f8a0e6441c8a6d2a0b0fd419855019512250ca7fc4b50dae0334083812b0fd653d63de94ef90ea1322590caed0a9a154c1bc870b06e60cdc478830912b21bd444c8f711642123430b54e5a9f61faa7b8c023002253ba590c4e30042004418480fd06720cd40118203164229bc7b8900f866e0cd4a72876e9ee312ac04c85b10332403c3c18acd1ee226ba807cae1137a3dc60668f7096430084008830901fa2a244a18a95019a075c7b04aed86f20dcc19b83350612256427186f511e22264012802300320044048846915da1524a7f950100de540c5908a992a0e080ca7a8a94964301bc00c802508d20ce419b833509560264a8285b10332403ca838aff0f062c82a83c5e50c29403e18480230022080c807862d162e1e0c57d500f81323d5c7c3900f1f66061c0eb89b2a9eb075ca7a5505866e0cd430b8aff0f1252d458e55038c4e11647f85501950a2ac43c48783158252d456254ff94de250a576c95909c60064008837901220dcc47883090dea226401080fd0aba2bb447254fd90aa53ee468882ea9e70ce419a8099031d2bb601284e3003211a419a835505f61bcc283810715da2aa4544806f15aa38ec09687e90f8a20e419883fb07ea0fe45708a6d135616a4a74c72d0ee138ee19c8335013206840c789aa95ab08341058ad529c2288a576c4e30032009423480cd29d62422113c35505f608bc113945506212b263e288390661256637a88f1113200940108019002238ec388837906da25642a4853d0aa603f45648a4b129e11a45568091144f0334a75495991321bd471d871106e60cd44ac8541144d256644c86f51c761c444ac837906e60cd44788019002202445768537144d2bb637a871106da0de419c83350132008400880fd0aba2bb45278acd12a22ac4066810500de3dcca7489ae95db1bd438883790aba0db41b98339066a0264a798aed147e24ec3c1810514c653144d04aed8022008437a871106da0de407e837306720cd404c8aed1512250c54280cd020a01bca7d89a4a9d353a40cc4aed8022008437a871106da0de407e8339066a02643c18aed020a53f44d594c515c153f604c8105019a52d456289bd00de53ee0cc8f7329d313c4a7454f38042004407e84ab013253042c2810529e253e406694f3154226ec3c181990b5e2cb2a79c78929e62a12a7ccadd0f122a22a78ca5f0f1228fa71dc8f1113212ac00c80110db61b6436e86df1c76292c52985410a7a15140488a430b0a24ec037862d201138ee01186df00221b6c10186dd0db223c444c84ab0042006471d85410a7a1514048858501fa53c4a7bc94b15a22aa40eb806f29eb18b47d954f1a9e2075c4aa8ab5019a53ce0378f6ea9e3539c4aa89470c5a4cdaa73c0cd2375538e4b2877b12c138ee36c86a70dea23c45798e3b15ca1e243bd8a8d15ee52fe207876e9c771b6c57481d70dba2b2401186df0022080c01080190aae154c07e894f01222ab4066806f1ec1)) (q (ReplayFast.packedGroup 6 0x103c4b885c50ee52bfe04d80990412082c51b8419059d2bee1b186ed236d2ac60cc8a99924a1e1c4824a5f916620524b8c97111ea297ca7f88f894fb111c19b82c494bf06644728a5f02e529ce065893a94bf103c50383650dda141c47889251202082c36282fd075a1c7412b83fd070a210442187c50f7a22ec41d8707066218bc08389090a762442527c0990b520642503c09b12ef0c0c396839892e3239450381730332004401083d707ba03dc1e5839b081e53fc17a88f1088e53cc4b889a112ea066c45a497186ca1bb428382fb0d9627a44b8897712d2082c1fe8105066220e43e2882d11760c3c38380cd147f18bc4bf854712f5281e20785e106ce0bd422049f9820e04144d645e18136025c011801105ea3dc20b9c91502e606643bf85e120762cb22f0c1990f0a2494a7b85e093bb033c0a4919c8bc306643c5817313f229ba0b9c19902e6538c2f08933954a1e2c58545e1833205cc53789330a0e1c842f089dd12a22a44503862b0ce62bea503c2d906c61bb45038a4f0dca1d7c1cd83d107ce19cc539898715f60fd40d386c708561c1c42bc857117f230445f4a0787622bb22f0c19914de1c8413b809b0a0e1e2c4e785e1147e2254576839b074a529453348958dee186c312862b15322a542f2861306861dba2f0c3630e421bdc37684ab0a0e0c04372867329962a5431586c70e0e22f43de88950bea1784360876f0eda1c6620d84ed0b6505ce499819902e6281c55887850e320f641e4950113291c66a8194ff146e103c37b8b1306c605cc1cd8a5f29f20bec36581d3132a0c341e6882d14fa1f1412b83fd10821dbc38c83849563066450395031626141c499817307361bf457f8a5f15da18ac5588afb0abe1b9c52b4aff87b20f24a80898695631bdc30d862f0c4a18ac5588aff15f617942308610aa072cb45858779160d2cb63c2877f1659540604d89150f0a258453e81a929fe28dc12b928ca9ff026c04c82f1059153e60aa8b1302e609dc011801103fa0fbca7c84090dee1cb43b74a07833224cc0b98277004600441f083db03fa281ca7b94f98022008407b8a6929fe1dfc4a894f9149d53fe4b28a6329f303240e991ba94d3261c3bf8998940f00440108199126605cc1f083db01ee24bc4b589c713d3032449d417384ee025c0118011298a24543c2877f14d227a44e589ed0e42281c339875f02e608044f086e512d6271c1d581d9262529a648a87850efe53145348a7d150253de20794b494d324543c2877f14d253b42078925296b1bdca5a54ed84ee008c0088999165a0eac3398201162e07549894a699252025c0b98925140f008400887210ebe1b8c37280fc9267066437e84ab0042004449985870b0a157ca76816701fa281c53483670886103ca5fc9150efe24a2534c27700460044a718a690f16273c4a18aa50842269433981a30402532ca5f4a69a9c609dc011801113ba25445488b0b084226bc33981a104022bec0ea94be940f12ac2c294f714d219dc50354f7888a0d9c221840f122a53c63bf82f5142953b649984ab0b0a161c04b875d02d5539e0d189a4a9cb533c462432986020ca2499c1990a0e134c2688932a9c71dfc3c08a90a98b026c385c3030e1546de11c8707233f205445988c2a07719dc50a500f86020d9c1924a69a98a29a27b8c2a713e719d410149338956026c04b8f7102d61624a52900f236e40eca62844513e624cc8cf94dd85ea25b2499c2f5126527ce17a89f2a077025c0b58a4f12a2261c53980c9074e40ea8dbc09b294a025c0b5809906020c9419a833906ce063ca628951130e29cc54889af034e0e848db54c58f1627e633b89f8a01f12ac04b816b0b12008c0088277201e0c0419492098ce608028dbc1492425403e13b809b0956025c0b58589294a008c00881fd201e27745278951130e074ca6091b6a01f09dc011801103fa025c0b5877f0f16403c3a29209147e250c4bc919f835203248cf5209888a026ca52809702d648240e994c10d224c42a60c3bd074a25daa5fc09720c9482653191a38dee52fa8cfc0972069403e04b816b125e25ac4e381a9077a03248d14f718eba2c7271dc257241d2c761cd84ab0b1229bc1ee8a1116260f6452b4b1393ba1e144f44a5794be295c5764a5f949e1e1452f4aed86c61bb417d86cb03a62b56383830d159b53ec45e4a6f94d22c1c3c38a9094d31e143c58aa09423281c3c28a1094af186c312862b14ae1e1457d8f7115fd295e5898f711639289e0868a098836063a4dac10d032b10340c7419183220d140ca4421883610824acc6e50ebd251e3e188589277025c82148b5812e41ca44cc5cf0b091c2e20483908843026408c94c487030d9c3758301004600441c04199833224821c0c3db064619cc33b8200833323c444c80250032004437a895909c6066411383810a9a154436e8469148624ec048871100de0cdca81861714ad0e0644c819912b223c41c08227149e1bd42108711066a0dcc51f94f10f0626d2210c6f50d4e1b64a788a5f0ef652fc5314381844e291c2718025003200442ab8553012211a449d8a4300de540c52b838108a6294a1c0c6f50db6541c19b8710844f1bd436f836d0e2106664ac84e30dea23c444c80250046008400c80110612066438886a90db61b7410182270aae154c07e809108d253dc1c08955144e) (q (ReplayFast.packedGroup 6 0x271c19682fb11020c3c3e1c7c3106d22d61b18359138d20e64e98a4306c6139e17d830e865b163c37680990f220cac196810909ce269c2d4818f158a10344d944e78d921bb404c88ed031e10344f4862f0e0e22f43de882f061e23f215bc1730a7e15542a581990dda141c15b896b12fe25ec4c183630d9218bc38388bb0f8a21ec273858f0f222684084896889cf141c0b9854b056e25fc29f8983096a0664364896b06c61bb42aa897b0c5e1c1c45d87c510f6270c4b68995116a11643bc898f13321be4207877285f301ac09f42b7929605cc29f85550a96066428382f910720adc09c89ab09ce25d44fc89e1125e1a2449487810b2e273c542862f25c927e65468781125e2bda4bac9e11222243437680990d9212d426488730f8a21ec89389752429139e283858f0b96244427388f093c3067448244e79212139c48649ab82e606642a585550a7e0adc09c85071356172c4f488ed0b5227e44f08a8d0f022bda4fccae10f022a224f4c99d139e16a43c089ec93c3163c47685a909ce2b144d9c7811509139e1b184b50d921bb404b862f0e0e22ec3e2887b09ce11d479949ab813206444d28781137a24be37b89b2856f1bb404c8507056d20e64a581730a7e15542a581990dda02642838839056f24ec2e2819111e20d8c15b89ab134e1b243178707117a23444d684b529dd0ade04b82b7208a02640c0817d21f920e617c8021002205cc2a580ff06020dc437283db0646111401182f524110be64a581730a9612ac2c5890d033205cc49d88f106c604e429f85550dda141c36482f910721e1c54289e1151920e636483630dda2b045798aa10c5e12d43c0870713d222ec5278aff0f8a26ec41c887b021206741fc84eb066211d471e42f9833205cc49d88f10a7e1554283892f05f227a636483630dda2b1457b89e18c5e12d438384c9117a272e4688874925f05cc09c80250aaa14fc00c8469081e281c52788ed120205244978f849297252c47449c3896a1bb44b68459131e1be44d0896902121e442c78597133226ce390876c934302640c8810d0b52063c4cc840d0f0225e24bac109030e1e424b6c09909d6139c084858f032225a24a5c0970fd6173c4a5815720dd252e3f585cf012e415a497d4d724ad22d64ca878712f11fae45a809712d90ace04b83d902d505ce159817312511a7ea72812a864f2bb450a4173833205cc17cc779124905ce47289b30fd6262c0b987ed013223a417c85c5032223f406489e111d90be60b989b30fda23a43f5898b064e27a417c432793661fac4c5869f02e61fb42618547064e01bc52189e912f51fae0b989b30fda008400880f7136605cc01080110fda0e0407c469f83320d944d9817300420044283869f0fda1fac06380f701f204ac1ed83670a66110c20689f88fd705cc4d9850703320d9434f898b0fd604ac04c8019002224ec7a785c50122064429d89f88fd705cc4d9850703320d9434f87ed0132025c3f594f3032210342e2818f0886040c1cd83df125e04b44a5896d82ae416a4a5c50712ea25b40668a3f15d91fae1b2850711d203244d08105033604b234fc199136605cc3f587bd105e1a7c36484c306ca008400887ed01f2262c2618021002203e404c89c30b8a06444e58975129626824f0c19b056d272e17d80cd061e0e6ca6285e1298223d24e1c4c305f20bec4f480cd12d60c3c188839b03a65374222469f936605cc34f89c30fdb16043f649c38042006400880f912fe262c52380c901163d3a4c5c30107b60d9c37283248d3f0c9c0cc89b3056605cc2be87ed06ca1a7c4cc898b070227a4531469f8afa1a7c3f6c09729b51a7e1c085470fda1f0446283650dda141c34f897512f61b2c31787068d3f14cc2a3857d0fda1f0446287e90f8a21ec1b286ed013200840088507070203dc4f48a4b1486041c31787070d3e270c274858f03210c9e4d98173012e008400889d70afa24bc1c08171064d270e2838533070227e44d08a4b0b2e13a24b8c62b12e126ce48282b30332268e3c089289317031c37685070a8e14cc5628af70c5e01bc083812b0fda1f0446287070d8e25c63398b1692cb025c010801101f203f41f3817092ab025c0b6878112ca26640d388b4856705cc0cc82b312e1252e0cd893f81960ada497c92f004200441f083db064f25ac4e380f713d10be65238a7312e90ace39080190022293ca7b82b30d861b1c36486cb05f21d7c3398a9513c226cc4aa8ad114a606842a383e707a2024455a898b14ee01bc0a48f7685f3293c39086f70136008400885c50b0215f43b880f915a22a244a589ab12fe291c19a833d082a10640d0832714da288c0fc81491c7627fa15bc09921fe46b40c39196856753dc52787210dee1bb404d8507296a0fcc20a84190eda163c2e585a5127e24bc4e789cb138626741b289f905fa068415987c511760be438342b38ffe20e40c4833105660adc949493f8e421bdca5a876d0b4a172c20c841507e653dc52786ed0a0e0d8c49f89a30e0e22ec3e28839143224b449b894f041604241984a198e421bdc3b685a5149e27e41b1841907e61c8437b86ed0a0e1db42e589a30e0e22ec3e288390662082c47c49a388320be630d869b0cee0be249fc09b01320bf4533893f1432268c0d08ea71d1e0ad47594b2d8dee1dba558c8d9117525c637b81731562) (ReplayFast.packedGroup 6 0x1cda4d3c9a7139f025c8564853813204340c783f30322163c49489750dde1c6c3b48853138f236446b49a7804a008c0088019134e271c2e285c9127e21043be87871252248437b85a506f2522448887130cae192c32086550dbe23c4101891908d6247448488fd03ae116497f49c7934e270e47689b3813226ac922817b22c126ae04c817d0302444a4d3c099149e06442e4893f0efa24a24d1ca6f1539268637a83770e2126760c3814c9333059c2e2890511ca0dc4a1c8995868a111a4bcc3270e261c4432b81729043223c410825c92eb026408680e7031e23f4209840d120250ac482485d919621724b8c40d088e0ce40c74969882e0b144b2c349031d258643588b90fad25560548007029924fe04b90b49267026c04c82c89183009401180110032026443d81910b5e106c0c78c49122a06b4472487b91da069448a484191da06844724831827202323e0c8c11061176e06684e687032364420432d834a24b2165c1a1035a26ba129cb07035a2582072c2cb07020394258890881cb0b2c196817303320e043e082530bb603942aa89088bb702640c885db0fd716043e240e5812e1714072896502ee05b43e247c189561fb41b782f7088e21ec207840d0bb61f042dc853b12f5094e0b982cb065a06641c080250032141c49f858f01ca1fac5428abd15525264339878106be2ad456285a504a62ab455c81090c3a21d23f5c5c5012e15544b2816d12e103962e2809701ca15544b2816d0fd503965428abd134e1e040728ac48fd717144b289330fd625e44b480e512a924fe04c819111da0e042ed858105960cb4010801111d22434484855501f224fc47242cb865a0b2a3e2c7c511d121ee17b875d08891f164f088ec85970b2c33989188f83008400884450fd60f6c07f476f8c8a260a350c4b529e9094e37b864504a50cb61c0857d0a9605cc0cc832d125e265449781990042004449089290f0224143f6844507b625d4474432d870214cc2a3857d0a961b8c0b9819901360264283858f0ce619dc3b787210f820cb4072875f0736248448c8909122223d447688e511f2240437686290d8e041c1ff836504ae1c1c45d87c5108221ec35083848edf05cc1c08533033212ac2dc94f30ede265617b898b920a268c490476f924224a43c0876f1209260e10a861492eb03dc3f549718fd623a2191c6e106de0c041ed81f5064525b62fb86c09297042425a84ea9267025c2e289650fd624ca49dc6f70b4a1dc41a28504926705b44c843838706139a3dfc6f50ca61c4238cc6f529bd0e061c087bf07b60f7c0b982f706de1c6401180110ce6081445ac24b112b0d0c2234881892612ca43bc4f10b6520e626586c08d431a84274476f881a111a38cc17303320e041cd80210022141c32c87190d861b8c3ad86e50ab61efc1e783df07c203fc3b7842110ee296c41c8a788edf1fac3b748778c9e186c47e891911ea0bec0ec881490732b644db89dd13212056376835915a91c660b981990e321bdc40a471982e6066438c8815a97e24823b7ca6913211c6601284ad004605cc32786450bda1c843b7871929991efe0b981990f7d1c6639084ab125e1c643b747c18832084c16745e18cae089a1c0c1730702066637a83770db206621c0c38102e617843dfc9210f8224522f0c36f081e0bdc220438182e60c9c17b8444864f1efc59442b38dea0ddc0ccc6570e2105ce0cc81730f8220520b9c839033220543bf82b70e6a0acc0b984ab0136141ca7b89ed064e262c1c083db01ce52942228587150253b4a7843278efe27b42f08a6307360f7c19348758dda1b243c88707156221ea41cc199102a1e2c3bf82b7056620e4a7b897113d9178604d94a50bc120e63df89cf0e4222522f0c77f0136008c0088371088a110c207840b13da298c54094f1147617841d281d304ae07f49774815856624523e0c78b12091efea7189328f7b056c82d42b782e60adc0cc82b30f7a20dc41c8a6f2a06103c50394ff0dee2c4c1b183710dda12ac04c80230032141c22184470fd6063c16882f514220fbc18080ef069e1f0410482210ee61dbc2d986b509e2184430d86390e0e230c3df8815046a075448c483982661faa41bc9870f0a26523f5c7eb12751ef615b8199056629bca81840f1626025c283817107360f641ee8a1114ae0c3e37b86a70edd0ade0cc82b314de540c207817306e212ac283858509a22c7422142b382e6066404b8555056e0c3c0b685810f7a0acc54c482f8f0e28da3e0c6c50d922b723dec50711fa025c0b5839b11e2242454c862f07ba2bb447a432d882a281a187c099061e064429f85550a96141c06380e7065a1b243658a46865b22d4376832d13ae274c4ed899d096a0424a7787bd10fa22f427584730e0d0cb645a88fd065a0bec3768837062220bc41a87bd0f8222f443b8707099218bc25a8aac906f1bb40e981d7106e12d426488750f7a22f4383862f13f619d455a4837940619d4574432d85f61bb4554862f0e0e22f43de882f0622074c0eb89ff0cea2b42187c53f0aaa152c37680970a0e17140b8816d0736031c0738133116a0cb44eb8aa9148e18bc17d86cb0e0e2b34187432d916a1bb43648837110220e4317870711761f1443d832d09ce292a440c8370d9222d4376882d105e1f143de887b117a0cb4383862f155920de36488b513b6)))) (q (q (ReplayFast.packedGroup 6 0x273c492891511ca17142e4857d06e2111422383db068a03fc0a142cb9366094c01282cb058a24941f0879308890b2e12980250fda2492162c4ab0b6a25e42d84253804a2494165890508d6141c12982c529e60cb4210893f013212ac0c885b10232063c20983f30b1e186c386892912022484377871f06be1da438484f39562235a165c90501320b140c884ab04a60cb42d8846b09e204640c783430df60b2c30b854509e623e22a2c099058a06442558253065a16c423584f10596151449488f9123a239433e8543271211cc4844545835a2452279c09b01321e5a235c253058a53cc1968421013212ac0c885b10232063c20983f30b1e53cc48a8905125224040d581ad0dde1c7c47488e50ed2050c46f894712e910863bb832701ca100a196c025124a0b1404c819129e6094c19684210f4a24fa210c7771316100e37a9460865b1734072893e8597026c04c8968858b094c16282cb120a24fc01284ab065a26cc2dc89290f021bec4208921124a14fc15b432d937a26ec3c080e5136e1bd415b884085970b1449f8253095616d44d989af134a1e0c4de42c584a612ac4d5890510821ddc0128097138623b43e289250b920fe40b6817107aa1e8406380e901ce0e6c4808921121a23f41af86c9285653f42734253804a0264162878f0f322a8458381a504a6289c4dd42c5858a13cc527884112090b1649f8025124a03941628a4f0dee00944768925136620f42d282b7065a0b2c490432d8fd6177a165c4b11222145c48442c5927e1d8401282c50b862304550832d01ca20f44d242c591822a4215bc37928c1009620182c508422a4446082c5080610845488853056e1cd4255802500320264585846b0efa0644a79810d031e24fc2d8834706860b2a210c2b7013210843cd89b508d70b1420184ab135e16d44d9442188d60ada162c2b7058a1084235c371088e103c4784421856e0b1449f87890ef60cb42e184030e6a12ac4d289a3136652ec41e432d813204344e9818f08362a92162c2b710a6100c39a84ab004a006404c82c5032253cc086818f068e0d0c3b5840d0b620b2e3d985450d26051438a86ab0d521404309848908d50b164768403095606944d985b50f36241215bc403065a0b1421082cb0f36250c1968403058a1084165840f056e24fc22387850b860dcc41e89b69287100c48a492d83a64bb23cbd34b22c60ad49d842c5865a0adc201809b013224b420d818f06920b144a1895115ca28a44a78a9113a61e5c4cc85191605253e20188c10659250e196892d056e100c4ed894f1182026c04c841b031e0d2416289371286274c3cb89990a2625724edc92d065a0adc0d689db1332170c2958515127e2bbc3cb8a8c9333026c04c899893b7026c04c841b031e0d2416288f8925b100c25585b313850cb615b84030956026419685b1032226cc4d689af125a26f428a859127350cb61968403095625e44d5c5b5138526669a3915d056a4e7a4bcc099081a04640c7432d856e214c201873509560264165819129e616c437d8119065a1ecc34989ab0e290cb637d8025003224fc19389790e2e1aac28084870c8211aa15bc4030e6a12ac04c82b705960644a79832d0b621bec4cc893f12f20c9c4d5c6dd0b0a273a4ccc73509560cb420182b7059602640c885b110a61ecc2a084b2865b100c15b84f285970cb454882cb12a10cb64cc832d128526660d694e691eb1b7415944f39182241215bc4030e6a270c279879b10f624fc1b782b689e712ac04c85b50b6213cc0ca48f1880612ac49f89d30b6a26cc4d7877b137921ee207879b088d214e20184ab0132245442989ab138621ec47281a311ea23b420689d3031e13cc3cd85b090f7270c42984030e6a12ac47889990a7221ea4ccc4ab29aa103c2d848f1938626ac4298403133223c24e1c0990322270a47ac0990136068c47694f3081a10fc0c783dd079a0d2408c88f512020b1448888f90a2a095c9a3499986e2266407481429357100c39a89a7895616244e74999804a008c008801902223122478c4030e6a12ac43dc585271d214e2018099122a1cd425589050f12230443d81ad035624fc3d9819129e6239447485b1021a151442981428807100c4d38904907b02648ae879d82f64902201c9e913661e7449f89db134e12ac2228403088e0d1c20784090b7220f44cc88f11356172c49488e90ef2534449086dd0e2526ae22285df11d214cca6848f193c2111404d88f111f2240447483dd07b2059c2bf88f511fa243412b80cd238926660cd88e4907b276c25589e913661e742018447081e16e41a38345127e1cd429f8143107a05544e7858b09ae1c4c4908779125120f64f489b30f3a047422289a711e220f40bd924291e32664474483d8132457a201c79d127e0dbc0b9836706e60dc41a889e113d226cc4d589ed0bbe248447888f911ca23f437687790416100c0cd810505f624a419888e90b4a20f42bf89111126243428c887f0f2127b62e389ce93d3276c47649e1813602642058a7c8f3b269c48287af0f3a1ddc4ed809711da24a449089ab13661bbc203871b0d8a17243b488d711b6236446888cd108627840b894c511d224041d7838785fa05241c349e187361ce24eec2fd070d276e4d389db0f6224124edc9a713a624124ebc339066a063a4e9c09912e1216642c885b11aa) (ReplayFast.packedGroup 6 0x40652b832481f7040400980faa85f15ac4ed542d8cc60a1413753898c0217e49c4466f8cde12baa15c5ed0c0a117a9c4ca530b12161c3a28838a5df061c05451b7a8e21f9a8d6c53309b54676004845ea1fb1054396877492db17ec4b650458bca184a81dc0631ee30aec05a4f4f8d16180a753c68b1d4d3ace15d8a789147228c3fc4ea78c0619ea747c1c304e538f620889da9c77222c43641c983921b026b6c63503aa18c2626c8670f8d3126237847f08ce13c49de4c45808a0a5404e44b989720312594c73107292c961a78b1d8226045c0164b17a89602a2589c7f70fb202a2583c0bd02992c0e3ea80a895ff51bc0574af38dce137a577c1bd04b52ba602e802c95c313c42334add84de09c40dd837b0f6e1fd40a84ad98f8e219c22e4ad580b2022a568c04d28d12b1615a825a9583210c42a4abd817a054255cc60708bd2ad622f8ab18d022796457886e9297010411f808a9243013405448e3a93211fc9de48d980c602e2468c2430121233e0c3899d000e02a211ec23d048a0d3a465c0630165232604d805d0896299a45cc05729012056365881490eb143443a48b781362102459c6f3129522b6375948a89c31bdc27048a5812e51da449c52b1889216e4f294828c131bc4304460b8de2182a1c4c2fd071113a637984e88f231bcc3c847058dda1c12384c6ed0e111c0e37687028e0f1bb438344eb8de613aa3b4c6ef0ed11d9e3778766861b0bec186431185f60c42428c3031241199604d86649093216c424481790b6205a3f7c85b0fdd208e42888228ff721443fd47dd90a21f723dac8cb0f69202e465880a90ff224c43f47fd91261ff244bc8b3112d228646888ce9087234442147ff91b21ffa447c88f11c5220e45688828f6f22e43db488591722282435c8b910d520ee46488a48f73232444246a3916e1a8a198c83b066100363dc800c8f6b1ed400647b78f6e0032556c099032115163d68544856f1bd415b432d8f5a0cb24c1c6f913051dbe37c876e8fd712f43f547bf86ee1efa554c6f929c12a9637c950695431bdca504a9d8dea522254cc6f529092a5637a949295231bd46264a8d8df2521a139c09b04e509b604d826c88db112c23644678896119a05cc09901711db637b876c87330c0c1cc439786060e5a3bac6f70ee90e4e181839284e3026c1384275813609d2137c09b04dd130622684c08147025c051409d812e027238ac6f50e291c4637a87108e1f1bd438747738dee1dca062c30701891c4e37a8712864b0c0419246158df21852544c6f92869186637c86188c231be43084a858daa50ba540c6f92865184e37c86128c2f1be430b4469889611a22f6c44f0bd9072e18281ca8c931bec32440b7813202da059c0990165027e04b809e94fb1beca1848c18df650b227ec6fb09f9141637d850489ff1bec27f45038df6140a359c6b3118106663cf819881cb1ddc07241738eee05ca53cc28b295d29de04b949494e71a0c537c59d14db22ac445c8ad111529a642e87c894a715ac5294a678082070c0164a63857a0d3a457c88f115d296e3b1868294af011c100405980b2016c1a74a3f8c0e18c23e8c031024601ca04ac8510fa1024e049800f0129081e0298a3e83ff081c00a81fe94a715a43604a4f892e02324d3c9a720dd2666a3887f8907f0cc442d883e8fe7232c3f948079332201a525c36f087d291e0208243040d290e1188078947f049423c807294770c0ca1d4a3795262a9c3bf8a9e9433159c2c34a158e561dc2508cd6d1aba1dfc6b74a0785860d3a501c057007e022a4e9c40d13a6065a4ffc37112d204fa4fdc23117190e561818413072927e6092807293db41cc0ac905a93d30df45e849e197de2f943bf8bea8a031bec25b85350a01276e181839493a70ce421f49cf8df614024e1c8fd035d1fc63f880d311921f7a4ddc42305c126ae00789aa936b171426985869367007410049ab803a07f24a3c7f1128e06ca4d3c15920ad2696a23884a934705640ae919a933322b43e6498b821a20f24bcc4b117c525d606987e18f921f2e46587e080f722e43e5807980f6000403c4969868a10fa4aec2e50f9622e441447e391721f8a4a8c09911be16cc05984b70a6a017c2804665889e1994257494f835e1fc44a3c8c91001250e02b80b4927f015c01e808e9253108c0da4925817a0342490c727072524762578911889e1b02486c1c303f920661b8843e878f0f1c40c88c91095242623784b2920b0a24a4e4901808a070c14481fc909f22b442748fd915a201a47cc81911922092478c5670b9216d2472c09711c923b604c88e580ae02ca46fc6fb0dee16e246bc6fb0dee16c2460c33f0d7a184a3fbc8ad0fed1d0e3a1874f0d81214e1838305005920ae447882a9083198c257483d811e02341ba8142906f0dd40a247ed895216ca2d0c72b0dee1e642d0876c8fd7045427f47d38dee1054a7447718dee1dc23e2c30101ce0dac192439186060e423cbc0a900e61c5e3e988c90f8d1c364d18a6f164a2c0a1c8c413072115162ac832c88d722e43e54421906e2642196c6f506e6195438b42cb86320932129c6f50e2d009601289250596094c1f0842108890b2e165825308d60cb4210c42104a61e4c16289c288d7269c210c025124a0b2c12987a9065b274c47642cb84a60094008802113660b2c474819f0336)) (q (ReplayFast.packedGroup 6 0x5586037862f0a5a2bea329c6530495557e2d28aa10d6e2302aaec02d10a6085c1a74725896e14e44e747238e461c942574767880a1d9aaadc00f003a0812aacc2ad04b9555e20489daaaab0f64221555380c602d2aa8c71b0ecd176e367835d076a176aaa7c05d08d214fc046554d8f1e1064a5a54e58d92149409494e50e090fee3be83fb085d383e35386ab0b4a13fc1a287709c1b0f9c3e24d4f8a3a1c126a6ce0d1a9e353430e8d4a9c1b383c31586251c19383e70886211c1d215e3c3835f0e0a215c217554b8ace12baaa4c6072a89551e2f78632aa8b18cc3dd886e8e4f1c9c139554388361dd2a9ec5d1277d229602288a4aa771fb42d8841b165954e652f8832a9f3159c2d954d18086059404e5457806253429e2c4cb09a2520258bcb170f8d4f0e0de87b4a783048c0694b03817a2c0a9dfc7510b094ef60de81dea5570b7c056924da89620928f0c181015942de0aa949a809f42dc955804f23c2055c92641f98dd207e2527c139149d4ede39389daa6ef515c0ef4ad988f22b620c5c18b01654d362b78667095d42de85b8a77277d013e9df90b714ee013a4dac56702ca26d2988c349032d45ae3ee94e083f307e4a644fdd91ca105c4a14eeb831a2392774c2b1015911461218202809f42dc027803d23c24aac7748451276e3bac4658177117212349de81cf249922e602e9491117211a2775d2ab22d642dc027803d2a6a4ddc8f0924d017a05ec0a687f70fb202b415893c49dcf0174225848d29312c4e005825a91c70d64381463b856a513a228d0b7009e00f48f0924d017a11448b5947b04ee23944a18177055205343fc82a3052251c49888aef269911468f0924d255605ec02a80bd1625060e3ea87f30299013e0278182839f02f401c863a809f4934027800f1fba11d49db846f002e11fc9de949927824aac8f0811f007202f4a9b87f50fc611440694183a49a073c85b804f008a4c4400792ab23c23f7408f8039017a060c9e095370ff21fd4a38846b0fc601cc03c80d1001253e20c1d1e1017a073c0c193b7216e013c0229311001e4efc9558fdd023e00e4a9d87c900f208bc9e1463ba9be1f7ca23814c83074aac8f08fdd0072014ca68924d0f921fcc8f092ab2a6e18ea028c5890b0e1b8c39186c0809f49348f080bd25563f7408f803911c64f04a9b87f90fea511ca38846b0fc62004069845123c200e49558fdd023e034c26380d1039e54e40318ee71dd601cc03c8009009e0144a9e818329f308a40e9937729f202d2471d1e1017a073ca9c806308964efc7ee953b0f92550c23788e2aa87073ca9c91e1017a018c9558fdd023e00e403c953d27874f0ca9f93bd29be1f7ca23814d2a8305dc465553f8896122ca4c553da16e08bc1189311114a4ddaa9dc5672556478408f80390f96537c06993bd098613c42e285b10b0a16cc20d8751296954e69db95390c7718ec9e05539a5563f7423a91e100a600e4a6887c90fe64934a9bc0bd29fd18ee7ee805308ea4aac8f0803929a21f1c433845d09c61f243f987cb0c764932624c72d082b1054596463ba77e159c95591e1007202f4a6f93bd0b8a16cc0bb814c839f3f740e7800f002e45aca9c93b7249a478495580bd02f654a4490846f08fe1f549de87f3293226749e041cfaa6e54ec9db8fdd22d6493424093c308fe4ef4237804d2556478408f8039017a05ec49087d50fae1f643e587f30f6a11ac47e80d301a226740dd80710362130c18493c10446073c2dd8c4909e24c442ad863b040554de7ee916b255654dc8f0553b9fba45aca9cd2ab23c211d4a9bd529249954d614e947aaa670ad457f5531850651eaa97c053006211ec55c8c4d29a154b60bd80ad0d0254ae45787daaa5300c402694d10f8e512c054498b93160232a93c17b12415496a7680acaa4721ac3fa4b0380aa05ec3da8b02aa3b015c531823d2a3954862e28584aa3f0c240ed551d826e280aa8dc1190a05546609e8135069d24763a294811239298e0598a630169545e1b583248347068c0695515899e5202a89c1c305160802a88c1390931543e02b894aaa1b0dec0a54a078582281aa85c18b031a0d3a531c41714c55426020805728a1541e25e89ce95b3081c02984e515b154162b38584aa07030427b84c0aa0307b4016441f866a064a0c1c11f01a201e41aa830d105a20cc5648a5f030608d420f81aea9ff05f40a654fd8ba21612a7cc2a90576096c9a6487d80be01841a744e9896a13a426489cb10f953de20a872d07252c4e589814ca9eb04dc02c4813803a080a09dcac9102608e2099c13b02660d3aa79d443015953c623f89f8a9df06042df94e1036253b647e87d8a9d31f1ca2594e0a9bf1314a6f54bd807e52f2a73c067069d02a60bd80a8a9c702f406954e1830202a2a6fc12101a5537627684c0a9b7070c1408200a9af1d5c26b858aa9ab08bca3254d1823e01caa66c213058d532e13782730426531620882cca9830aac05554bf807a027aa5dc2a3295f011404e54a1853a028aa4ac7e30fe9524e36f836d0e25522e272845a9c0f181c703548986de092aa43c2b904dd52160c380aca90703dc37580f888b7181c22d54818cc2197c36054778dd20ca2a37c1d318c951860fe82010c020c92a1dc4e508b92b160de8ac4a86b294c3608661095d50ce56894318e2e01c252bc0270401) (q (ReplayFast.packedGroup 6 0x4f7c9e393bb0b9e4f629ddd3c727be12cc242849127764f84a9793e2a7bf4f7c08f80c700d64f440a084c516854f7e08f93c7006a130c92980bd2ad6055c8ba80d30fbe1f94a2387cd2a6e4f7cb5093d129e2073c02596a782ee02cab50d56f08de1214b509456aa6f055ca9b56a5823e538e0ab94e2ad471b7438756a180a64eea0efc00903bd5a7e3038bf4ad3b16a43b8569b8cc609bab4cc0752d2f1f1ca2594c0aa6706f4a99569580ae23b408b8942ad2711cc23e93bb2a9e4f42b48c53f11812146208885090b359d456688e28a73044429c814287db1dcc3e9840f07d90fee38d885907f55a3e38e8736ad1b27b485d568b8b2604bab44c6eb01de545ab43c6c70c565a161b18702ad070efc0ec830c9b130d946c456818d8a1c12b3fc4d30b0959f61c0882c847301bc11c4a918dba2a42b3dc20b046959e636884e6885f0d7c36283a30e3a216421756778cae5232b3ac6cb061959ce1b386e5299159c63d18373080559be2c085deacdb039c0b555c78d96571ab35c23f040159a636c870eaccf1c744ee566588321dca3b4c71b0ed1598e2088398acc345d40c393deacbf14342cd54f3a8f2097250dd4f31589263e312898e90af1b1442b482f9266286c4178a328e3f1c7c3b452678302499ab2ec6eb294d596e1b486e903ea531ab2ac6df2ca959662068442acaf0db4192565586da1c52b29c36d0dbe5322b28c1bd03b54616b28912902fa4612b28c18702f64b524d6c5910b2a26b24c5c44b089a56aa48ac917122a00b2280c11b08c6140208bc417011a023c08b898b026e084c1a7564f89a61572418c03f1061593610e82cc92c351ac02a89611571592e249956e94db1a145368598ac932a74a468092ac8f1f74448564587ba1112b21c0ad249a0b82b20c041062609040fe49bb84fe26eab1fc1692c4558f60468659011558ee0de94628eb71d6c36056398a6e529ab19c5672c6558de1a78a07071609b2b17c1232c5d58d6031802cac67171c2da5631837a097ab17c48300f158b656882b12c55589e0ad817b0846047cb13562ba49a0b7ab14c7632c05588e0229622ac4f06bc490d4ed12415896022829f28f5588e14f809caafb112cabe562186de111a558c607055a2ac2b0fc0bd0fe60542b0ec83b0d012c1e0ab8b06ac3718745cc561986d60c82b0bc1630139580eb0180aaac2b13c4adf561380ba023ab08c37d04bd583e02a8ab8ac1b010ca3d41a1829606841e255d9894e00b2141c2832bb1582e09c8092ac13155c54e56078ec62feab02c76314e526ce00789b2ac071f6cb00c8af0d0557fe00e8147292157f623d860708be57ee43788af0cfd535601994d495632ac422f55f98ec6340aafbc62f172d536e02094da91631a04411c823116157d624495f380ba5242af8c4b1180d1f8603b87e101a157be6268076abdb00f4a3d55eb80a611eca328c4d157157a63fc947104bd54960bd95250369579e1b48320abcb0c640fe55e3847607040fe55e18c0217e436046358dfa089c31a8631044617bc0ff4a73816602d40bb82a914e5577e17e83ff107d5776106860b8bc6182aa98c03d2a61576e1458e8eabb30aeca3d800f0169575e15280a2a2d755d402a916b10e155be2e584b2aa9f124c01e954f2add5756254866b0b15574e2e795d1890a12ca22fc05308bd573e2e384b2ab9b10a42e181b8ab97070c13655c9a8aa176a9dfc639151920f60468469022220f23c8c5670b924efa195c567116d04be0848790824f04bc1958126ab8f0d6438254e780ca539aae2c7630cfd570e08685b2ab83231c38355bf8ace16c2adec05308ea01caaddc027002a03f2adcc2352b6f467c38355b583860812264c4b5099156ce22584aeab63018c23455af821213a2ad6c371088556ae08889ceab530d1419a8144ab4f014ca1d55a596d22d7c2868b609027003c40955a384ce12baad0c17b0295567e02380fd2b3b009c101559b86162f362f98bccab3319641265597873e2f2aacac187124136565ae8b5f08a62d926c7c5cf096503ee0b380fa9b13149436487049b07155c15b4c758b5231ce20d8772894305a404e40ed842a023a06fc0ed01be00b21dec0890cb212821dbc3b7077a0eac6e943a798e60e84638839d18e90e8663983a1074e361258bc04d162e01d2639cc731b060ecc6c44d87ab2a36546c3839d1b1d5656aca8d8907523612acac3a3076a360a9f2c47527c9564e7fd847f27fd56260779588ab23043c085802c94cf12942558a66919f511ca2588ceab1f08ac18581e4ab1b17dc529558b822a00b2ac4c6eb298d2286089802c8e731c6caa887391142236aac3c7c30d45561602a80aeab0712042398fe891c71b2c471473d8e7a1f0c46a558187022332711c4732189387e02680749c3b011c07b4e1b817a056c4494c4785c24934a274893a90a147ea22899c8a1f311c449851f0a2a143c70f451f9c3a147c71148938a4a224c28c8e1aaaff0164048557d80c65262a96c2b12a59045e08b810d0119262e046808f1316084ca8c557b807a54d2abcc7630b3955de0b482990145208641087f8aaeb1394ab9c05508b955c63318272aadf122425945478a8e1262ab6c05308b955ae08f8157017a034c3ef944b2a4d55a60fe82010c96089a548c65b0a9a2a42ab3c4751fe9559610e8612aac7118428083490c29) (ReplayFast.packedGroup 6 0xc1413a55b986c656e2bbdd77b08fe11d49f74ff19fe211f423993ee9fe3505423893f49fd75e247f8847d08e63faa7f8d789200a11c47f85789890211fc23a93f0af0f3eb42388fa8a9b708fca6d4e4f9c9e39341a757858a4a1c1a3cbc04d0f2d5e0e013801501fd54aea958a5a88931b742a88448af031f5c4359574aeff123cb09577d8b0a20e62688838aef740042388fecaef300fcb4a5777a87a018c2258099007e214cb4a4117822e23b2b3fc5cf2cfd54162e39504aeeb16fcb8457738486010424788c901ba0242bb8c37d29e55dbe0b3858c9173123445c576d892e5132bb5c41104ca0b1abb4c0bf0325503e11895eaa7db4fb4a075767889e071401641b78b8210a40db53ed88e64fb2bb2c5050ab55c2e111970aaec704e42698564aec3199c137575f86ce0d3aa26c0412899564eac9847d09023fd2baec06329225d6eaa9821d1fcd5d661be9558aeaf1bec37b85b6aeab181c31957538f2652d2ba8d689064a5d3e372858cae9b084c125574b88161102492c159023e0c2c4925749884a4b42ba2c17d2e895d1ea3188f92e4d253e0be894f2a6d5d160ac81aeae87049408f91ecae8312dc4e7573f898a538ab9ec7b108895bd609096f4ae7717442c454dd881e1dca266c4cd29b9559e2699566ae731cbc1cb573782fa1672b9ac15906fa5b5ab99c4c525a5537606094dcae63281c1375729ae52128a2f6c1c50bd95cbe1be814eae5b108cb93572b855a36da14fc045053d5ca6278846cae4f0ab413d82e0ae4b169c2ee572389165242b90c8bb0e0d387609b8e1cae3f0f8c10148d18082125c468571d868a0d24163571b86fa2086410814aae330c041828202ae2f15542a78584853f0a7cb0b571583de0da41f18320ae27181cb774131807e04c405f80f8ae2304dc18a80faae1f0d0c0c9570d848208ec1a7570b892e52f2b84c4e50b355c1e086834e9c3b0c5c70e570383865c0ab82c02d017e281aac1c1132b055c0e14395e4ae0305f44944db784f636dab7fc37b02a55bf62d787b2ade7010412096f2ab6b0a1cada5567863203ea494c15912514f969f295671fd1213606887e310995bee1568682adf3511ca9b41b5885217040da56f78b8a159c0b48586adeb05740dc56f3862e07f23f8c11f2a6e055c05e87f0ade309ec0ac837d2ab22664b6b459b82fa166a6dbc42306fa0b84a7988249087108c1be8db68663210c1984fe791963f9caa956ef855a1a02b76c40d087d560e2098192a7d7560c9f584751ff5388e71190d8add7109c0da56e98132015c0208852adcf015c031849eaa0307eca804a578026295ab72c301060a0812b71c0990896018c4659553095e2a34b70c5ab08d95b7e54484870c25062e02f818aadbb112c24e890aabab0184531543d8df21bec031846c9143575433d4087810e554c15f82bd1196112c02b8099007e5a2c5018853026e5474b5f82458df211b2043d553057e232c02b8247048a2284043949108d21acc08c943c914309141239553057e0af4465844b00ae026442988b92d7e11b437c81471141544602b803f1406544404756db83fe556c17780b4adb3014cb5d56d782fa053ab6ac663057609c2a2dc057007e516ab69c30106060fbab68c113021a3872b67c1c32d9b09cc71e826eab6b011c18c95b4ad9712a433d45318dfe14c2b64c4ef0d815b1e03080b4ad8b1ba4a6456c38d4e1ad430156c18b16162426585dcad7f1bec08c834e9143015c04c823d010e2282b45c1311405563e08681429ee3015c7b843fb8efa0fea50dc0372b1d2546465895087db24bc1f6442f856a286a1dbc787085d0e861db83a0a9cb0d94a7254df8072537aa78c03529e1073e0ab81ce90b30d6442c56838d9a5a0a9f2c47f27c9559e2389566aad700c4ab5555586ce55526a7c6c91a9d205617d88149deb0a2c77a52b7851e4adab3ac40d2b5959ce284968aabc70d64b3a471f8082578a200c4010e3d577631095dcaabf14fcaaf54dd8ada5372aedc3db2ce5360e33195da8f431e846c1558986d65622706c6e51c191c9608887248fd71bec3f547bf8db61efab5ecc1917de1e1c60d4101820207fab5dc47315715ae63b1859ead6f102c16656b5855229e2b59c24301255ac63dc859ca933112ca4c566b808259aa9a6c09b269918fe2f2863f15015a4e24694bcabcb011caf256618fc62012006c7e50019548601e809ca8a3047c06853e1901251e412f53d18fbe511c0a853c78eba064c9ddc5672a414ade331838b04e1494e152947aa3cb16fc272859aa2eb0104a284a4f807e015c52750c391da250c7f3c417058d3bd60208243038617f41004ef3a186479477993bb1fce4f1c24993d1297e055492992b7039e05dc0bd88ed22e93bce02792b72cc24f449f0925327763f9c01e8ef51de61a24a5f96492d2a2fdc8ba817b16f2064425985c70b4e05bc5f9850d0a322fc40748b40acc34f8492993bb1fce00f477a8ef3278e55bcb4a966103222de29f0c04f27763f9c344969327c15abe30382b51b8920f601e805d0912553c41e56ad85220272b55c80d10394eee9dd92b6ad53037401653bba776430ab50c04d29c153a6031953ea8ff199436053d9895e24462268910a3cb479453b93d8a7774f649dd8a7723c94f8e02694e929e14f7ea3d84852aa651fc4658217082e0bac13182c6a777))))) (q (q (q (ReplayFast.packedGroup 6 0x6c227fc11909fd2c4e58980d2923b57a440146318bd2184a21dc763187508b648e906f001b0034043822d087629dc7fb459d8bf6563221dc22d2f590dfe13e8aee85ff181cb6c87632bf50a4e1b88144845b247411682931d66425a149c00d0b3a0a4c0218e6085271674006822d21aa0c64149803508ea115c04381670eba1a2c1f8849d0876436486e86072db20bfc43782f70bde1eec1bf86310dfe434a2cec59d123b22940068a771c25167686a804f006a11d4029800d013239dc73a9057134e0df46f590d70b3a434c09280730f8e219c48e4debadae1fd4435891dadb25f222cec56709a613349dd87571239166613e8ba0801b1674766800d0b3a384a006c59d1bd655142cc9577009e1a2c2ce8283001a05749799329244a5b641be961f10d155162ce800d24f505e60de81789d9b00348dc4e13801a4c926f5c087001a3eaa2cec8a50b33021c8378f33207e1a2ca9790d886ff021c79990d92db221bc457886910ba11ec3038e751cee0dfc2f786010bf2294c22a84c32a7a4374ae290d70ce64eea1bfc0871e66436423d860708ae127414b868f03fe437411382ff06fe3532276c36b2ea1131e2e284ed2a750dfe30b8611028e0cdc354810085ff0a5c3ae979b0cbe5b6c30882271c22384c6a6878705ee37aa116c00d210508960be859d2a6d0746436888b0b310036aa2800d0343010ca9a400d801a4b2400681a1007647bc08f95ef037f1a2ca03400d8342014c141803b14ee55dc027800d234e4a2c0de827d242a05e605e837d0f6e2074b18400daaee013c53b81a105060a74051947b02aa003cbe6800d238e09f41be9631103e1fdcb53814e801b014c23a803b023e0c2c49280bd03a21f7c3f287e1001a511c4338861044a08b417f81bd037e2af4583956d08aa3b341bf81792bbe131c25a86a2af9b00ec8cd811f2bde1a2c930561184fa58420e8c11f061602f43f081d10019068614180871f2a3ef414e80a328f6010c7b58ff702aa55dc0278f8104fa0c2c05e837d2c62207440f87e30fee213c0d09508aa8b5eb423a868b21b217cc303822f2a8a5b62006c00d2a115f2634590d8af5b021c79956d5806608bcaf5568b8016098222fd54508bd57be23d8053045e57bc55c561786c608d2b02c6e50651467634088a71152206c435919d04b557a63f98b06ab1f5204bcd4d6d8ec616f4272859e93330a14b6a489193322af2442c6811ada221445447fb8b361fec448551d81160cdcac75511aa320232a45c477291522c64588aeeaa1f2bbc30388b093eb27d40eb8a0aaa1300dc0ae830b01a1516e0888502a78f056c1be81bd04fa57a455e41e38616078a7b8c5bf1c41398614c96169c4313940be859b02b2221c44487f310d65eb40a64a638b7e13942588e20949f26640a542e78d7613fa15fc2bf219a11f486342bf88e611c487142bd9cc2397c1a7413d857650b2043c69112860bbcabd951d0d2204f4abd82e7027a250c15f82bd010e09dcabd8a4f210639dca8795192a11293e73380412f2504f64a182bf2af6516c0c5813d0d2239dc73a823c827b1a4402b80b328b6062c345817712860afc15e8f71010e09dcabd90d520de40fc73b8e75149e415c9e381cf14c6024c09e90d2a8b7015cabd868f0d2241bc86d90d721ba1704b024a4fa12e09f4027459d8fe6221c2ce42e7847e420a09ac7631829021e34881351286021c52782ef2a21021e4a1957b28b6021cb45951109320b9ab45d57b048e5476b458943057e39dc73a951ca8b7021c237945b1c455f1e01d9082826b1a4409a56e3898a17cc22a4135aaf6015cbe3950f008208fc14b97932a1204d409e8e7714c5542634582972a121264b719552af8f55ecbe382bb20761a2c142942d028e436486d90c50c0e2ebabe3d57b2106015c059817712860aa4abd905720de40fc84b8b0713322bba6d4d6190125369e85f815920ed34566d38d150c4a36a2be2c4931b1d5f0e3a287570ce24f62b71c23f2f8e1a2c02097932a1e0afc15e805701321264a1e88cb021a0d3c1b581ff151a19a423697c32dc612ec27f53c780ae02cc0c595110d1e02642b397c92f8a17149e3808b0a6a005c2d897cb895e198459657c98eba159c24c844b095e197c3308613073211b42d384f70b0a137435686eb2d7e10dc1f557c78d165442be2c057026a153c9e380b2af8712640a1844b06d612bc33481feae675ccc8d557c189a654f23adc10d03250b9e1738ba68e931d243ad57bf83ae2052a6cc6af29b15ef626780c101f15eee37384d92f731aec301569380ba5a4abdbc04d28ad32d66328cb50c4a32dabdac56710ed5ece5a8862116cd078618481e0af6301742448468af5f0d2419b81429c171d8c70557ad800e50eabd5c123098a30fabd4c17b1eb901b60ed800700da0342167c337059d5e9e003814a8acb0174246809113421592393c7272d995cbe0bd972eaf4b56cc24f42cf866a0b3abd1c80b03b558460de9610af4312a42c5579f8b9621da50cc5c714315e762478468af371d7433d5579830e55e2bccc75d114153d601f808f29ea024abcbd4930e261b6c101560b892e582abcad5d3263d54460439510af270c0418281fcac271224b095791845e4ef2bafc3012ebd5e3e092879690b31de442c578d821a04fa603c76113c21e043c18c06af175aac9de57898606) (ReplayFast.packedGroup 6 0x42d46ea8fd9023e4ea406391bf27420504262847f16822d0c9258157039e1fc459881772bde4eba8dfd16f2ba64ecc9c580a1261a50ec9da4dd5a72e487c8df93af27524a9c92595cf09264e840e7817702f6375290fc0c7107a42d28dfd21f237e219ca23938b2a324e842728471296611748b3800711da05dc0a6924aaa335f149d454b388e255d28dfd1bf243f0554a5f90b4a37f492c3ef80bd27524a9ca6f97c52741375647691669ba713449dd4da38242538a6d0c6632d9d339e049808f00b654624eec71d0e6e56044ee4ce384160b4ca594b0b842646fa57bd29506fa487a572c30106d20d3a0cbc40d032d18f631e9044937b0efc1d68dd2935f038ca6949ad935a2c2c5728597135d26b64d68af70b2626f2670cce11b42338c2cb8da499c3368c670859119cd368e2c985951b450e7e1cf83b9076237527f1cfe32f2b08a4bbbc23101613f8e7f1822b1f4d37e63c08df8917358d445c574d89125dda3f8c0310fe15b7e10e96de876f0fd41db563b84f258ea36bc3732fdd0c4636b831088a3010422855038ada540ab91c0632e45541e08a950681db087c07647e180621f8231ac61b0c6901462548050ae7731d4b3280b6ac9f173cb27571f8fae08c403d55a788f2569ab8dd7c92c755c5e23b8960ad6757d401e86452c2553cea7988ecac5705ec3cb55ef8afe15e44a8544582f6073aa1dc0332bdd381e23b8e06a7bb047c7d94831891a20c29edd4452a6d4f4e242957ca797125cb5953b9806608a403a45fb8bee17ea9bbc03326ee387a7f0cfe1009d4ac604b82910cc651ec2578015165209ca928c7270cf5478e2148ef29fc34f4c7f092b0a17b2b4438b8a429fc33f8453b90bca2df12446c74fe1a4a2478c9dc916f02f63f840e793ca9fc34ee48b791e324a23f846c749c393861f627f0c46f092654a47f053b9a3c650ec9e595d31b1e5f149dc84911fc24f6ca9793dca87749440ab80bd29be1f943e6943b29e705dc0e7543b91da02cc7f0804b29e1290e2408a42a683112c45b4e8f850e3a3a99ed17908e6461a99bd71f04014cc620c8b2ca653004c00d808ea63f007400a808ea4ff131482152298592104413948c18d7623028dfc4172d7d37e63bc877f1bf1422eb1580aa91030bbcba640b1816246fc99b8a77211502c693f932901624cf4440846f245254dc0ab80bd0fea1f8ca6f93311b1e4cda440c88124513ece0c08796910302c499e927f266e4ca4a9b817d0fea073c23593310b9e4c7c4408fb2a63f4ca4a2b80532f29313623c80532b4e31343e8531580ce18c2173d5b100c6524446580b502320b9cab251e5843a18c271dd43b1c764792984c7512e754bde2778570a2870ac41704be1854a12825edc09729a20594be14bd390560b82058d08b01624cdc48ec1692bad02c60588a77266d02c699b91bf262a5ff493f9341245202f4a7981770162450c5e992f705222474a3d4bd3856a0df405694450295247601e8fb32ffe54a2058c177245249fc04b818d016251ec00b803d2ffe3ecc0e7811f2662247419592f6923b17142b384af24524c5412a837d18962f4c59e854f2e2e150c39187912a7502c60c68177245202f498a97fd0ace09dc05880b505520a44b8d92f6816305dc914927f262a025c00f806100ae018c05884af0c2e3ecc98f811f17b64bdc1419309084624740d74bdba45249fc98a934104aa0df46258bdb177219f41568be126121ca45968699001953ce8df927f0ace025cbcf947b04ee60048a180b711ca02cc1548fb3003e012c257826725ee0df4a7987c72ffe515ac00d27f02f65ffc0e7952916f24cc47d9849326515ffe23795cf26515e7e93f91bf001e00f47d9811f0166450c0bd9529166611d40a093292f3e4c7abfec15d24fd5feea3d80152d995fe62e18bc0afef00f492957f5919612cc2d395b0afe7171c2b3875d02ce1622be1d7c30b115fc602b80b890970df4a79884b07895c1610c85eb0c29577e04c81c32e095706082852d2bbe5702bf7c7ad0c961c42bf6c55729251ebe3d78712992b0c34a9c823686230d5c06683108e1f190438782530d520cdc30943a78c962a621d0c3a707423254645839f191932561d883a519295fae02383190409043e086810f01655fa63bc8becafcf301c60544b98226038425c57e588e62582bf1c0b5082e02cabf0c4bd022a0312befc40f08121ccabeec057067e0cf41818d83058e02d2bedc0632921510ea218aeead3308a4b4c57d9867e0ccc12897d31d055a660269698afaf0024a2e57d5845e08ac72157d3860a0c0402282a303f95f4615a8ec4ac6b02641828307089658d2be7c5f31d6d114618283010bfa1142036c00900d95e263319788af9b518cbe4c2ad11f323e416f4e9b823e2cd2748ce9b055a0ac47484ed19df608ac75c4e9b9d360aac76857ad82ce1d74ba8c5670b155b6e1479571860a0c0cab84a47854217f452356d78846241ab69c22904f22e12763c27f04f23b1ab18c33f067a0c1418182cd04d957a633195e8ac3f0c0c18095fb97962f441d48becabd30c14181829104e52ba604b8ae8ab1b06f40f1c03703c52ba601e8ae8aa8b0c1418182852ae12ba6182830708962ba2766ccab07523252759c5550289058e0b1949a9cc30a9404e4e1382d21d7415296d29bd703e41b580fe8bf717eca1a4c3b9002)) (q (ReplayFast.packedGroup 6 0x303c17a95cb188a0eac8494c0f80221f143748c0e919f039c09f401185ee0bd439c8011002a011c46740118bde1ce452b89b318c2004430d968906d60c041009767005633142aa8143063e332e2aa87b1096256b42ef85dd09320d1ca819434998b1ce42f782010382004466295ad068e332c073947b02d5332e2f789b314ae5d9c1009689060231146a88ccb2e9e34ea6a8c61b028d34ee6658a530b0d332eb4697b2998b1ce4b448301087a1a943e287a7188a31be2c68e7e98c3332c66247bd8f7a410a62fcd3b18c231bc1d68c5e9a7716dc8748ce107860eac69d4d4d8b6e2b0463f8ca1075a3f82665c62d0c522e62662cbf70c562e3a65fccc51a9932ee19286ab018900462f787390022008c17a82008e730daca6486a90d4a586407395db2ca65b1430d8c3b060232fcbaf843d081e1ce417b8613197632746f18cc71c5638b471783ab0ef23bca64ecc9d181d32ee65d8ef319961884b0d4ccb982618ac6b487791ad53316662861f0c5a18a46b34cc5998a188c3138d62998b35843178e2a8e730bdcb0c80e706d6532435480eb2bb6594cb62861b2d12184c17a809d1a2a1ce445090ba997f0d0c63e4739997e18743158738997f36ac63f83af1b1932ee65d83ad078631843158ca0997732ec1d58c6f0c56333a65dcde50c4234ea64ec625172931f634795ac98bb27b462bcccb193a0eb463e4c3b88120dacad6868f087d1ce66358d17078635a2202cc3b18ae189c3128cb11b8e38647018d991c2e101433e86cf0e71315e5fa862f182530ee5cc8b970c4634946318d511aa6343c202867d0d8a1ce61e1873896c313944894ac195822d8465d859719892d862ca8593197d2b0662c8c570b223172534c0610165238e53e94910a09233e1b58325027e1ba4b35473daa025b12381c0eb2d510f461e8929680ef08bc2f980770ca729a422a442d86ee194a1e8c04f07a24dec2168d8f26f10f46216937908de013c24983d11f951b2e0ab864982f6233c61d442d8d96455c381804f214a4dec324842d26e91c0e365915726f6429453b923b29e6473a365d0a526f629dc91d9445239d1406238916a87a34dec852803500d614047f086cb26ea0f4456c937d22de4de2365d0a50a023f8401a864922ae06043cb8125023e4de48e785cf0d3b134c0b294d10cee1632324ca771196574c91d91cf02ee073c9bc45018a024dd434e8649090a0196abe80648d3b159c2e38ed71daa2f6a324d3790a024dd48e7923b2a52073caa091568a0301ac852842d87a21a249be43d19f960f44438809529aa028497e43d1adb24dfa1dec1811dd10c8e04483750cb20bbc12840f596d203d45b286c72d0e1c143818b510c3618a430e8b5d16ce0c8c28383bd166214ac28c8b6316c212c42308498877b141c1e88b630a262d8423087248647141c5b48b5f2b4a3624230864916621aecad540f596d203d45ab95c711c6141c30d8323077a2d7cad28d4f1b1214845b18b3116ba0f445a8862516ce17942308610877b10b45ae862f0c460ef45a8442d839a186c5ab842d16ce18945a881f316a607345ab86cb0ce62dac1df873d2bc510b628393bf0bca2d54ab18b610cea19cc289851916a62dac5b18b31077e12c4af184a3106601ac0448a5f16a2082c169823286472da407a8b5711c6186c1918b510c4a2d9c2f2842d0dce180a216cb6901ea2d5c471832316a218945b3862f16ba186cae3850716be56946a7846116c60f96258849886472da407a8b5711c6186cae3850706462d7c6a78d890a422d8c5988b5d07a312c404484a28647186c1918b5d0c460ef631f8b668647141c47588e906465eec59886690a56582a191c089049a084634884a281eb2da437495812b7e546430d83692cb62204a6483230e0a0844ac489af01ea140459842118a0e0da45b488eb11d22d7cad28d4f1b1214845b18b3116ba12c404483bd01ba03ac1278463042200b2191c39b16aa1a743628b6b06460f441f28b5b16b24c345a982d5287e2b04216450191d623a4296851916ba2d8428086032bdf179c016558196d207d45a895bf16d223ac474861b0c5e18945ae8b670bca57bcab18b610ce619a45b586c50e0a141cac0851309b6582e5b18573095d57be5b488eb11d22d7c36487050a0e56942308aa52a0e087ca8055198dd22d445b495bf0c361894a8c55bf8e061b143398b6aab0323ac47480ef01c62cc4a80852d0a322d742808b60aa332d9c2f28602a8871ca43b6541382ce5e629efc2432c15499e10982cc94131a4402748778ea21632032c5c50ace13c4a4c88772b7e0194504476b8ed6105c2da5185a4ea52ec8344503919602cc02f8502a22f461490b9267222d0796331827083bb00cc038400583ca00140ee53d98e625b329dad3b3260a5ddc7d753b3a7664e941149008a76708ac1178fd28397179c0e553af8b4e546a9d4c6bb0d6a15c29d0c0332f214e5e2e185c128254e2e08693738b52064a986c3f507ee2ee23f5c7eb005a119408d8502a4e73bcc939837d26e54a9e10c85eb0395492e316921f83ae02c28eec343066a09228dfca7725c5459e15594c104f2510a85ac7450cd61d5c9ec4fd980864f7a6eacdd523ba42d453b93a89bab37547ec939722ce120490f51679baa3f648df9167249654a4953521f8d124eca069c0bd02b6034a8dfd2a7272e) (q (ReplayFast.packedGroup 6 0x119604d82b9038e576413a4435810e1192174c5dd2ea2177a140c739119e0a0428382e92926142421a8b688a13233c39c968916bd10d6140851d086a1ce44678b62886b0a041b596890e72233c5ba831f0cb60374075819f060231a447497670d16332a174c7b116ea0a04174836b2d121ce4467831f0cb6067c283814500fe10d41e180110a121c0c0e08695114114264bf851d130d0ba60cf80eb0a0e0dac0a2808900fe0ba4b448739119e1ec428442e986021bd4b2a8651087a191c0e082e9080914261b5831f0cb60c0465b899119861c0c28481c1197a1bec21e465b8a0e26044c589850a1a14244c987af131113a656085b721e10a0617b82f12d12004439c88cf039a0a0437e82d1181d0a065ba831f01d6067c1b58301050213a437a96550ca2196c3898647087a05140e0840500fe0ba6174822089d3233c39c8b6885032dd446783c30e72067c61d968906d615542a18559196e13a469d86a10da61b3c6648ccf03f231fc14087a72b590a066618cbd19a21644650840d081616dc1408c8704ae4272350c8cf0e72067c2ac85551986150c65e84e91a7633442c89689196e031c350840d2b5e316a350c7391876233c0cf8559194213a469d8cd10aaa330c2a18cbd0b225a2465b80c72b5a1ddc20086a111b513a639c8c3b119e067c2ac8ca113262644b448cb70a8632f42aa8cc3018e0d0c0e095ad0e061ddc030819518b60424b39859310fe23742008cd10f26333c36784e896eb233c1e1836b027e0dac19286e9033e233cb0c8739002230eca6d80870286065424b8465a17e119483b48cf81ce05ac452961890e70dac467473985ea055443980110d161ce2276c15509da1ef2439cc45013a03acb0c4405838208021e1cc45293658621d5cf8106fa3ef20cfc01118765a241b5840529921f14439819f039a0bdc17882f505a245d44d986d717520eac33983c287572d745af852116d1067e4398c3b05ea0bc41b5840529921f1462281cd05ee00441689689028a141c62a86950d2e59d45d485570dae36545dc819f16e20eac5ba4bb997560eac5eb4ba9981e31ac5dc8c6d18062ea41d58bd498db2ec41d58bdc97732ee41d58b9e98d72e141d58b8a98af082cadc4c55ad12108439c8c0f96a22d7c5aa8b691807082cb0b83630d9256da5ffd079045a41b2232d02f20be119484f48a19d0a5d7a439c36b080a53243e28c4500221a2c85f44058dd2228443980eb05ea039c04e8011080a42fc2028697009d101637286e9114221cc07582f501ce0274b448c3b2d1a1012439d68906d658645ff8c450f7a3652202c87308091ef63de90ba91431ba417b82f506d62284b0c89b31999228637496890dca0bd407388a090e7315c2298c7919320eb465c43c387862f7c1d58bb287870f0c1d78ba2825f132443989cb296e22f40978cf919f61de4380412f8b2e04ba11ec23d29e92ffe09f823f22ea26cc14a816a93db269c027485b98162ffc2cb8b7c833f067c83742818502572a39ccda720bd11961be817b18a9004630d801108431eb411344059966325c1d68c7680230bdc39c861b18765a2460782f500221ba43e28c4510b61014347967508ca31b4339869113da56b4b46840f18061084637854318d6319a637c36b0dd20c9406e84a3093201fc225873c98075a34a0c85430b6e2b0487a49ed8dfe300c4f68ef298db19cc2c64c6b8a865a345b3cc5f0c4a2d9a633c5b715823f82601ccb50a3a33043128c6688cb186c2f28c6d2b59101642d873900221ba43e28c3b05e20bd460782f72d120c04232876118de300cad687770f4e1012601cc63188a0bd4ae58347086a300c9c4968c98c7318c311862f18d531be008861b0bca31f4636c3430c25119642d873900221ba43e2836b064a07ec0f68c3b05e20bd460782f70c365a2463785e508ca31f41a1840d081e48bc63644658df2087cbaf861500ba11942ad95a898df31bc207879b2b59300e60186232bed300e64e8cc71806318e6318625195d331e6f086251a71327668786251b2d300e1d58ef30dfe4d3c12b8bbc90b71ce400886e90f8a0dac19280dd18760bc460782f72d120c0442d8c69180531be5fd86230c5e35aa634c07f1d65300e3d895ad068659d430d8c03028a017463489cf097619cc2c586910bbd31a620783470f6217e433486730d222a9452985de9823162c2ef4c03827214fc60185e517b1300e3098bd9816e119c0344aa589821ccc360485b8f6256b42078343068e0dac374832501ba1ce461d830117b2155429f885b2a02129425389110ce61cca42dc61b10b611a45524bd98f620dac37487c50e725a240a291750962177c2ee85670ce6162a008cc3b0e720bd460782f70022186cb448301123226cc52b8c9d01d6039c18f82012ece311401581c11a7630445ec87b12b5a332c30d8cbf22ea5c14ad4853f08d12f666018bd90efe186c6378c690c4a051c6634c6f85ea31bc77983ab175931be21e87a718dd34ee37b840f2ebd327617a873905ee26cc1b58c9d199b45d409f4cc58efe1e147184c9d86d604fc1b582f50e720bdc008861b008259ac0a18555091a5c14a3d816b193a13b4b468cc699631e14a11423386c608cc8cf870498db0374bb3870308961852607c2f118762f7417a8bb1181e095c5e24c61996231b43138ccc981f303c5b48c3b0e72) (ReplayFast.packedGroup 6 0x1da60f487099092235439d45a98b520a02365c3630a0e155438287090d921b143178e048d4b10042c782808d2b421c85682792135196e03486e90dad19462c78ce1081e1dc230ad05b2086055c83941f9808207e22efd44b0fbd156e206840b2fe10e1e1c381948a871e143bd8dac895b12b4aec450989561294016443d887a35f20bfcb9f17662e8c5d88b71176a2e14362877902fd10d62068435031d13ce69e82571a6513b66be8d77087b114c6bc4435810e111a219c03d09411086255858a8597294c55241f9847610120e0d757063d01a600883d707b20f6cb6580692f3211942c4406980220f641eb81c12a4200441ed83d700d234ec21a830106d65b2c0fc840d2d7e16c40c941f980220f6c1eb80691a7610d40fc82cb087a5d7c2198420887b1bec2748e80886b0dac00883db07ae01a43d897ed086a050c2ef816306321a4434484b1049619ec318843c886b00441ed83d700d234ec0e085bb2d96047409c853f086a103447685b92bda416c83990e920861b2c81544358aaa070409c806900220f5c1b5975f03d61a9417b8435298d11961b580ef0a96050a210c01107b610841e483d92bae13ca21ac0411366023a18fc6f50df613a47528f1909da11920e0c36b027e03bc00883d728260c640b18069063e09240e08687088e102c95b8f37215a426cb69908683830704008836b027e0f5c077941302c643aa0e0c06900220dac09f8319063e09241ed83d701de0c7406e81450602186c21081c1068e186cb65867b0c62520465f85430981070600883db07ae186c210806906d604fc077941302c6051469d975f03d6111c37d855b0d1a070218fc36b027e03bc00883d72826058c0348d3b07b610c4345869105ee5d7c21086fb0df2436465f8eb303831274a1e843480d300441eb836b00d20c7c18c81c12cd604fa279c50920b50e1e1a595d4863f01a400883d707b25624bcc95d701071a4486a406980d200441ed83d707120f641e4839b06d60c7c210808309e65e6409f80eb01ba0c6430a819500c20e1a30ac34303d64ed45a88b9b17222e645c98b8b16de1b243c283ff0292277228ecf2d216208bc83f450988ca13b487744f381060dac077813e810701a400883d7010656240e08041040113b627684f302922d8c3c28b6a89e72f7c3c28bd689db2df43c28b8088cb2da45ee814916fd118e3c28b68887b32fc8754435832a0b2c284408380220f5c1b5834307b2111c3468082875f12b433d438786860d2c1c34389894e19ea1c3c0992aba02d218fc36b06861a1c22342cbad9616d2041d5d72f324352034c3430596020c03442cb86d60b2cac480ef047604fa165c01107ae0bdc1a183d9013a0dacbcc84470d1a43520fcc68921a907ae3d8844680d30bdc008836b088e04fc34382ca802300441b58069068610fa0f4c3ff070d06162ca84070ed101fe1d7968e80fb1b242794069830a186c210818503d659b40cf84ed002201a430d836b0496527c041807d011207d40f4807f03da18a44c98991005907b64c68919005901fe4bd897d005901a60c281eb2cda13b432d81eb2cda0e24b4480112e7a16340c2861b033e13b4232840d068e10f469d8c3b06d607e428e90450c2a07b403f80b700d2118c6338b67086907b61b586e9064a5b140fd81ed2d120c0439e831f2ece12942538543154918564c8898f12d514760c2861b03d659b427690450d290e2600887a70889061600881850a3a0e240f5966d09da5a242c9cb5f0d922da228ec7a308890e2600881850c2a14740f5966d09da11942068d3b18765a245b1859316b20e245af46158f52111228ec4ed03d659b45b4438989e62db20c2d68903d659b430a8011088a1a1c346858d280d05fe38e82fd0dda082c1b1968511760e044e38ac90ed255440bf818524220ab41c444f38a3a1dfc279464796d62db43bc8b688c330b4c5a844359942333c1d68c7e83d7067c0089689012e18643238e0d0f8a039c43984450d561b7cb0c9439008217449dd94fd094a194421a81eb28f51ce68cf823786c6082c11b46a186c6338a34cc2d318ad194602e807f2ec9191e30c8a770c8d1866328861929351a566318c608cb72d945b4862b16a1194630c8647a976586230cc0e702dd1856008973c8bd7186c30a8cbe8b272d8c5a7859516d913ce38084f3080113b6008973d02aa0044b44844509da21dcb46431f863e037407583010e065d9c25284a713162a92276d0b72c320dac09f804102aa027c2764509a1d213a642d84e9170616445bd44e98b261654600446586d6004421f443d80220dac205843e886b0dac381802d2c32010409f43c38bd6051c2458618850310340c9419f86d6037465d4011919e067cb4482812bb600442aa87b1042312c417440118d160bdc17882f506d60a04a6486c316ea5a24b6295db2ca6233c1e18739033e00441688c3b0422150c09c85090d321e6c24e9553032a13a2108c68b06d60a04a6486a516ea037407588cf07861ce40cf801118760c04108843d028a021c03f819508ca10d2108c68b05e20bd41b5828129921aac46783c30e72067c0088c3b2cea084421a95ad04e2103c25485b514fa2b0487842118d1608440cf45098b1a59d428385432b5a103c6338c5d18be191c2848c9b075a31ea323cccf190232240ea8c568a1316dc5608cb11a99)))) (q (q (ReplayFast.packedGroup 6 0x3aec3438f0f067a1ae4596805701323c3421084351d960ab42188e74886b3c3c19e833306025b6c220804f084a0c2c5208dd906561d8c7844431867e0cf41998e132bd200f422382e9058e287442941e3863e3b740fd8f0d08420cfc19e80a505620b347828f0d0d0e1144bc48f0f1d763b2c0de9463103a206c40688a714b61a0c78481e3098613147818497277619cc33b84ec83c75e2476581bd018e1ab435f830103c6075c6b88db10cee13746da85c50ef636ca0f1c1e3009e384c73a44219d3e108478241fb83f63c2a210ca771ce90c7e18f8edc87e701541c3c2b121150c7e786831f0d0e3c2c1c38ecb2bd239d21c3c6870d661ddc356833f067a0ccc181830104aa0ab41638d1f1a42341c69686770cea34c469586cd07521c7430f861d0e6e349469788d30f5a1c542ac854d0f82348c61285db1a4d0c7e35c833f067a0ccc5968f0d1dba3c3c1c382c71d960ab41988d071d760a84220831f009d0e1e7878edd067a0ccc18183012db655c4220804f0cee10941b5cd351a6e0ea46a34331867e0cf412a82ad2c760b1c6838d3328f219dc4128d310efa0b7218fc4251a450ba621284291d510b2e0ca81f4857b0154845423d91f6422c025885280b70b44199833d08823c7402d8eee846724ac108c781124507ee1828301044608ac75d804113e607f20facb99172e18745ca4195af2a0cfc19e83330682393c1158e3e825f1af435697d30c0503ae62184b1189d01fe776805b1e2501a65e7839d17bd016e212961e80b316bc20d81190ee21adc282401181d60dac00880590632050c03f806907ae0f6418094af00b60d1c9c4861480b70dac00883d907ae0164a5780eb063201a40fd812f00fe0f6c18081430c2a16342a7808f19ce016c35240eb86d6004402c8319028601a40fd812f00fe0f5c1ec83c907b60c0407585390a9e05fc047819500b634ec2db8ac103ea10c418f8ce683eb52bc223840b215e2d5430c8b52838311342c484de81d70dac104836b0022016418c81430a0e0734097806b00fe196c1eb83d907b603aa0bfc0870ab6111a075cb5516a22dac2c98b6916c62d4c169820b0f0a08ca02cc0690dd205fc301801107920f5c034836b041207941ec94d302c604e406e80eb2b1204bc03f83db0d621aec22786b50bca179c21a8059081e10c40e0805d2b5616dc2c6869503e9070600883d907b601fc2c6802d058a238c4d690e880b30c04baf8059044105fe034812f0c9a4c7c180836b00220f241ec806929a603ac1ed83d70cb601fc097958902721934104826d0382111c20683f310f6027430d83db07ae0f240bf83d907b6163434a41f58b1a194487441cb8e6624420e0c431010e08f40ca86f7038104be034836b025d01fe034836b0f6201fc097c1f501eb0bdc32788b480ff1ec4232801107b20f6c03f8555042101fe210836b00220f6c1ec83d708ca1ec410486cb01d6058c18c80dd079207940348669066203d403f86e9060204bc223887b068610340e582bd0c0618e434482e90a7e04e45528bd90a110af6223840d0686082435d85e50bee1a542c580b70ace1a6cb4885cf08ce0af415f8b79222e05246ee850d1bbd04be36580eb00d21194210836b00220f6c3d882090632031c16583310cb61ba41808431047a16a47a7868b0d225d7c3c985070a7e17942f383870442539c9f58bf917f62fd45f88bf30d8a1894097442186d600443d886cb063201a437483470d623d3c22342cb80220b2c1b585211d661b2c3d880690ed210823c9c68b2d862cb23b4c34b08620c6410486e906023d3c2f285e70442539c345869127d62e3a384c779173910860088431063201a4374975f0d623d3a165c36b0a42051429f8eb30d9603ac00883d707b211943d88209013a0c6403f844710f60d1c1a1840d05964adc34a42cb81ba01a4374801107b20f241ed83012f421084165844f0bca179c5ec87028a4300441ed83d908ca1ec4365813904221b2c09c80eb00220f6c23287b1066203d41e4808f00b6015c69d81950a410af68279051057a09e421890528a432e2c5b78b9b17222e3c5ce81490a421de493646cb86d61ec407a806900220f5c1ec830129a604fc0a181fb013a155430a85cf011e016c36586cf8bfa1a6a365c4310b521a9615e8e6502ae3972198c33100fe119432d801107920f6c1cd8bfd178a305c5ee86cf0e3a1c24a5c45a98862339a198c36b0f62082207ac36b0f62082400883d916aa01fc3d884650cb600441ec83c907b603d211ec143047a051207ac39b16a22d7c5b5859316d22d641b194b9108a22fc19880f516ba1de4258855516da1684608407f80220f5c1ec807f16a5082620582f1088d01fe00883d707b62ecc32d801107ae2ec400883d707922e8c03f801107ae2e1438e86cf00220e6c3b4820886630d8c290862f0e0d08263d8846500220f5c1ed839b066208245da43ff8ef22ed2198c01107ae16a45b842098e3a1b3c3bc944111a6233445f89c72d0a1b2c20086a50c5e163c66e84b10bb901fe232865b00220f5c1e48d111b3a362c1b1871d0412367c3bc807e8413119400883c907ae362c17e865b1b3a1bb41cd8d3b2abe16a41048d9b19be0ffc0f48109066101fe232801107920f5c6c5871d0cb6367436287b107b60e6c1b5807f11a6233445f83810d9607a40a2843519bd) (q (ReplayFast.packedGroup 6 0x78e042805b1d8e3b5413e8ec48103186c199868d067a1ae4596808500b609dcab8833f058e1acc0e6824b06060c0422383eb0ce602040f1846481030c0404081d503b2347a0f1c61b0d660214199833f039a092c356868d0e220cf402d82772ae20b1c4a197d503e90216348805b0d721ab419f833d06660d04042868b0d1e55143598f0d165a1c447878ecb1e163aec13e8e75009e55ec0b18e47049e3aac74f813f045e047c6148c2d185619f43c08c2505e2309a042c1cd010a39d2097c0632b62190c236407f8c42487a02dc05b0d2201fa040c3330d5a1c446958dbd1b9a373c6e587810c4a3c7203fc07f00b655ec73a407f80fe39d402d868b0d66016c35e86ad067e0ccc0408711025e07347a7824f0d220a7478585f31a2904be02d80858d22028475d40818d1e016a03fc69100b7078c344807f00b63c6c3468f1f06661ab4388833d0d722cb40f980810d7a0cfc04289432fba0b1c760824b0c0655c4b6d822b0bd619dc22084b10491021603f805b1dfe078c3448f1b0d1a0ccc35687110d6607cc19f8e5104a208c423d812f09620212097ccbf0cea343a042c07f00b607cc0f186891e3639441188333067e09443468f1f0d5a1c4419e86b9165a1acc04086bd04ea02d400781f11d82180c2f98d151ab2358c33b8cc480ff078c34486b3010257d4bed84b104ea554a02dc333067a078c34684470d121ab438886b303e6020419f8303025e003c05a82c71b0655c4b6d824b0cea19dc02d8cbf059600fc35686bf068212c42498085139e1374287807e825f0ccc19e81e30d1a111c34486ad0e221ae459681f30102026435e833f025e250c02b97dd058e180c42995712db6246c33b81fb1e3a17cc761412f86660cf40f1868d088e1a2435687110d722cb435981f3067e09440f88195025e12c417481f506661ab43888eb11e3a10a46a2412f83e6078c3448333067e09440f88195067a1a3422386ad0e221acc1818301025e0c1433a86731a2e346468783eb1b0e188c77743058d7a0cfc198412f83c61a2419986ad0d1a1c4435e833f2bd204bc2f583051e390cc62f58e82863f1a2424f42e986660cfc0f1868904a212c423786ad0d1a1c4419e86b9165a07cc33a86732ae2344c68d854305d10c1619e86b903c61a34596868903e63b3c19880b083e307c4b8c42e99da63c747808ab11ca909d6199833f03c61a2412886ad0d1a1c4419e86b9165a07cc18182c72bd2360cab896db032a19dc2208e8b04933514508877d0f0e1e2471341fb85d22a7c5518779154d07ce040833f067a39ac0f989432bd20b1a0f9c1e3010239ac19f8e4303f61a24af480a11dc63f9c75b97d503e507ee34480a12f9e3b8a0f9ced904ea11ec22f408181020cfc19e82cd03c61ae435683330d121a34bc486b31dc62cb46ea871108ca0c12040c33f067a0b340f186b90d5a0ccc12481f30c3607ec040868d165a1c441828f1e8103078c040824903e60c7cafa81fb067e0cf416683f31ce2186c35683330c0e34b46bf868d0cea1c446e5862b1ba10fce12481f303f60cfc19e82cd07e6078c124831f2bea07cc30d8081067e0cf416686b90d1a5e24be98b2d1e023b2475c8ed106610fce3038bc283f70cfc19e82cd03f50c7e12481f30c36020419f833d059a078c35c86ad06660c7c71c868d2f1208c459687111d3a119469984311a5e12c43bf8d28863f09240f98081067e0cf4166831f04625e242328b86863f09240f9861b067e0cf416681e30d721ab41998e5105621a3459687111caa0c1621884b117822f143bf8bc68493078c34486b283e7078c0f986891d3107eebc48e9083e707cc0f181fb0d1239320fdc1f303c61a240268f1b070e5f640ca41f383c657d40f9868903f508f62ab871283f70cfc19e82cd1e363a6477d80b12f123b3cb1d94710fb651aa0f9c08100820c7c0f8c6752f2502060f1833f0666088c12481fb04a257d41f9823d03c60924199833f03f60944afa824b00820cf416686ad060a0c1c0f984b101020224249962503e21c54232843508a23c4448a8bc50a562ce2228c6071ce109d677286071db107ce11e8333067e07ec128824b04920cf416681e308a209d40f9963108cb3a4477297d11d2509d6afa80412dca0a1c748827488a309240f186ad0d1a2684218423d83c60924199833f03f60944afa824b04460cf416686ad06061a346c189a1047a0fcc13a8e91086310c42288d771b8e19d430e8dc288a3187c3118d810cea3732218cdc51afe374433a86291b9509d619f833d059a3b947498ed91d8a11ccb57423d86660cf40f1868d088207ec35689a10d722cb4181833f0496360c12482512bea010411182cd0962020411e8ee51baa3a4c7718ed91d8a0c9c30382b5086108f6199833d08821ae4596833f059a3a4413a8435047a3c7c778842513c108f63038f011d2a0c9c11e4435945e10c6518885287e73b8c13acf1b1d320fcc77d41fb8d12078a0f8c30506060c1cb1881f104e9078e0fd81e28493191435941e39dba3c340f182231d2e0ac4845804d00aa391c77b8ae91ce907ee0f1833f066610c40fd82488863026476e8f0d067e0cf402b84311cea57a401e82c711f6214a218c2a9055a5e24765431f80825c620f1cedd063e078c723822908433aec0fdc0a11ce9078e782831f1dba07ec0f18e9708a2) (ReplayFast.packedGroup 6 0x17f474285f90c023a0c529802302d61622011cae90ce617f474286011d06292c2fc8a530046161426794810d2216240b38ac10d1a41dc85f90b10846438c87c8a99088a170c3868a93095d008e2fe905f0bfa008c8668ae91496171c87890770b762b0415f90e32e1205f471088871c7642fc3f9800702ce0c64150875d2dfe0fba011c5fd1d0a17e43008e831496294c01186692b65008e5258ae90bfa2b048718099205e417c3fd846f09123cec01a80230b8e43c483b81872f1d008e2fe8ae90ff6122479d803508de292c74285f90c023a0c52980470cea19cc5928099205e008c0fe82230d2242c42c990f68ff700642fe8a4b1d0a17e43008e8314a62ba422588b7213e11a4a4884e30cea2c8418c90bf0ff619cc592c58501e616223fdd05f0b76171c87890770ff65cd2590c023008e18fc0fe4ae98bfa4362560c5fd0ce63a1474185f90c0243648758a532cfd22665298898954b0cdc192871e94fb0154b5d4a678a7611b2525c5fd21d51e8e3d184ea948315bcaf04a39898a47ba517c44f2bdd2846148947a93e7275cb2c48d586ea23524f2c0cd12d527761b782f710f51a8631586a0935b0f6c3d3836705e25d2a4c8c1c3050e59024c7ca390f0e28d24c6d6f3004e38724c3c40d081602da4c2c6c50f0a1c12176c40b05da111a36bc6d103a60c34a9c86d687070d5c06486d107820e0a1ecc3d9201d225e3d682b283f7104c0fd483383de579a179c36f05e610fa36bc2d32cf51b5636d86d68beb0d6c2f181d70daa0c3441988970be9211e2b3858882bf599c0af87fd108d25fea73846c92f71b74275487d90fa02e24b5c3572cf1256606780cb1279248636a81d719292466258864d093123e6a3a85df29c523d64eb96ec91d34d34a3f413b87ee082c1ad813a91c7043414048dd884a09ecba348db80765e2cb1d48d99286084c861456380761da22aec55d11ea158a46ac21308a1234e150958e83c30784bd048cf8ad6162a42dc3192f06216a10fc6171552087c05a44678df61be423348a1851e198c45b88a12f3522fe7138e290f0e37ea45ac50d099122862b484ab0bf50a3614684a090ff0d9c1b7820290cb005ca3d485b85425faa39fc73f0e96244242bc7470eb22442424c169051a028a422c1c705825a6a3e2d1dd14951f0637283248cb709e432d47af845200cc2c947a98e2e2b423c9c5c12af11da62f993bc89ff16ac27f46458c8a2a02304c20f0cfa182239bc0e72c31044608888e28e2b0fdc42b4713884a09fc17043d387a60e64331867a83d31c740f44183ab2a061c05e81828bcf179c70f46cb8cce0e3c74746c78182011c0b38319099e03fa358c05714cd194e3f9814e8bef15b42574551951a5a6a292d7e3058d078625494d72a29025690a80950d12486a04ec6631b0629e4a5d85fd082207ec33d4095a09a154413b80952bda3dda04ac5252422154482685f7209a194c01a84810a4a484411886c7241e154413b86cb241a17cc358809d002a5a6c15492190eba025422a84c3242a173c2c6409590c621944158811012a0b8c03a841d001207841f846b18d624132365c6cb2099194e82692170aa2149490886530bef484c13f85f68ca700d42408525242208c4365920d0be6058c8cb84c50ca658ba365d63f24311b1e29292110aa2413413d921304ee09e490680450942486235ec2312c591ab615887630d091a96bf181928aa3154490d852524221a94907904d01424834115803b0be61ab49de46a58d4a4134331829128be19ec051827303f60e2c39346a58aa2413405096c30d4a483c148866301465fec358c16924311a963528f77209a028490685ef0aa2486c292921127421ab640494792c764872352d04d0cea57b2341c6070cb70ab4458465185225a6a327c2ad2339186615194d08bef028490645e78e2e02aa2dbc8f92c7516a614895ec8b27013470f871728d1154634492148a8756440a1453980ba12348ba45258d224852290c8af14b513ce25195b085cf5fd417344ed808e577a197c1a7019614943c38857065e5392275c3730e211196398955688bf105c5924451882e5c1a220c6d1076a0c3221ac54d2d4510c62a496a288431b741bc85510e250fce36e85370e250cc62b785b0860b0f9c4ac42e9807e0232096c107025908f61bc823c85971b7cb2b42bb8dbe0db4a6342758d8e14b4383411b8236562a127c6dd0a921c4a095c107096a03342758b210255091e36e963883f70f549db41f384f655620f8c03d048e5dfa0f1c0432d5906c615d88d8832b1214a484085924206c2040c7630449016e042808100b63b8c3448edc80b7020402d82772ae2065413c8ecf0d123b2a0cac195010202c43448eba832b02840ca86891ce9065674180818102078c0ca805b04ee55c475a80a11cd1078e0428e6b01423ada0cac33d010a016c13b9571067e186c0408421058e1acc0ca8e8703c657d44a18e711cb2181c02a96bb13ca5bba0f1c61b010210840ca8e87055a399c3468e8b06661ab4388833d0d722cb4042805b04ee55c419f82c706060c041288e3503fe08c433984f31a5e1de469841958c360ccc356868d0e220cf435c8b2d010a016c13b9571067e0b1c18195ed04a202847608ec3032a0ab42798d2f0ec61bfc3bf8ebf1d7a172c6944081810a016c13b957103c6020476e82791d95))) (q (ReplayFast.packedGroup 6 0xfdc379835305f6075c1058441105a2b2408181091372106c9b940cf8776055415c87891496070411e8a51019e2b3a11ec95908962e0c11e85572c121b0c36d96770c36190455184c5019e29349f74aa388962b4c5248aab13b22b5c1a9977b03ae08340358c9494971e1c20e8b2714ba03240678b2114962b6a4acc959149203244a641c18382152426d4a9396a22a9c551877b15252f0621080f69773129422685890b161b742a484dc96c30aecb1182ca960b1b945604a37960a28da456c54b11590c76227844d14760c74a614b2f96c21e1c3c08b2e97531bdc390805b12212c165d48b0d0f022c125d4c78b0f062caa5c1c44b0caa154c1f24b818832499a5a9c02b002e192c32b933695d32d4c15c4a4d889a112c5288a6514b2291422c8ae914992dfe00f8c750165265e15c84a5002e11340148589132e162c3c389930a921084a4986dd16f703dc26e41c1894a1b740e0419b8292066c04a4b7585ea11125b8c017005203dc2a580fe8c23113c22586109427284c48f4b6f93d62b0c58a924b14c12da6147827296cf102c1634a89889e112c54449f593ea074c0ea8a5486ff0dfc5614b5196a22cbc3c18b0896a31e243be8b0c964f2d44593878b16112d9637184d884eb0d9413a4b6196561df45934b59883652d25aac2b916a21e1c3be8c7516552d4e3c3892296a31e1c3c48b049643257c3c38944963749341714983889e112c587898313c52ba629e85a509f92b0637b8721122111061a984408c3b18744914a9b8ef2248a50ecabf15861de4563498f931e287247cc8f913d5284e56088f2941b126424e855501152746227802b002e55a436d860290cb219458f4995941e283431289c091f327443c389e690cb2c6c3c38a9a90132a1c55f878715851fee25384a506e65f7c221437f80de258a15cc37f05721a2486e42b986fe0ae46ea869121b90ae615c837f1e7e00d487c8865281e43ea15cc37f08964344404869106fe0ae4851801710123a3474587fb21ce2ba481980551baa53043eb886b21f65aec5a942b986fe20247468e8b0ff6439c47c84a7094a113c015844d04de09cc20882b9132a0e3c87787491213173cbbe42b98926005c00f82b92a2114ae283844d0896248c295851311ce56ac48947fb9012242450984b3092a0dfc87c844f089643ec30887fa94270dfc2388507089a112c40485c721ea13f427284b1155d24261bf90ee91f30dfc877837f21ba0dfc5a890e70b9e24242528a13089e11341bf8e8d1d161d245908b5121ce173c2c284c302ce412c01c906307ba112c868907b002e2d5479f8ae9092640cc5598a87035a23e25aac039023e538c3ef886721f65b645a9c68921f12d461bf8a131642418c0b3904b017a055422590d120f6073ca6f817702f61f9481987cd05360a844768dd5211e519c79f4b219426113c226837f1d1a3a2c3a484a50b122c842e790dc96430dfc509844f089a3a347458749094a162422590e721ba171c27e844b06fe43442e38b6121e92ba62499694958318944914117802e007c08b45b9894a16d42dc853f13152656779837f132a3752509ca131baa1a444044a139de60dfc1688995888a5b5c83d486586fe112c8684809a1ba0dfe1bf92d1002e54d492986e9132a37521bfc37f120e1ba600b947b013e54d4b22437f8dd2007c225886504ee0a7414882a3054a37547798423258a3e845099283252a00d423a8229061606f4b4c81db2262202405a947905520dfa503c46b29e127de37583288dd3005c37492531de51ba6af694bf140e3754b2296d72bda0a8c34494bf140e3754227928314264ba418589f70c061ba447f4a7f8afe03a4525c54b09b5284e8df91b293ef031c11585f313ee5c544f14a07802e54d24fbc30b0be629524cad6d71de5226644c89f7077e29fa44cc3a50752284a42fc44b27d65b7242dc2310b251fee303891e8e0b281c43e469fa96259f44b54519820e0d9428c869f0e091c3619c89948cdf0174bce45358b7216d429989ce85cf3b341ce83b5194508960b3885a804717f487585fd21ee0b9c2fc85fd0eba3a143008e8314a619bc87885ef004614d4823905f0e1a438c41c85852a7a16ec112470d817a1c342c4815520ee54dca4a94de8e1b16ec3868225a1f21d8c11290768e1b174c86c466f8bfa417c2fe90770bfa3a1474185ef0c0217e401182e70a6a57842b689110e1a05dc0bd902f013219bc86c90eb0b8e541425b94f88e1b17f47428e830bde18042fc802305ce14d4af0904721d61d7442f84cb039e438a29ad0eb0a6a1d1c33090471d0a3a0c52987330ff643c4386905e8ff71d8487b90d90d96427c82387470ff61adc01c86912a0a42c426e82ad113211542378065219a11d4be28f3a9133580443145358e8e1adc823872d20be43ac38690f110be13742e290d9066214d4ab7485faa0a43623fdc4c3098a4eec871470da0ee055c05e8e851d0654dc3fa87e329be438c38684c311324362386d0772a6e1fcc44387f510be00e47428e8308aa1fc486c846f1e761a34020969521ee43e43c9902e85cf19cc2fe90d90bfa43ac2fe90bf0046411c83b815d007217bc38685bb0b9e174c2e390e321f243c426284270ff640bc173845510c223f4b7a42e788de0b9c15f47fb8bfa008c82390e3024206040d988030f96537c00394ee8e1b) (q (ReplayFast.packedGroup 6 0x112c54a853d15d6041c4c18459025612048f54107802e007c2258223012253aa081c71b05721dec0b086ef094a005c01486cd020615141968b830caa01fc4a98541044e2b3c2c28ae714a203f425a80cd0312480a081c2b90ef605841b987610dde129400b801f0896040c0ce81a7159e108436e83f312a613ac44b8ae70b6219044ef8091020e2c04037836108b20834aee8e451fde226c3b2883e834f016c0b083730ec200ac00b844b01fe03e452481a70aae5824104967713165e5c3208a2513b22b2c56b867d03ae116499041a781fe292400b801f034e07340ec81d71402276417a8657011a09320d3c0ff06e629240d3853d1596005c01480fd0212113c015844b0382276417b86570ede2b5c30f8459016247ac10289592c8a26020e0c94d149200ac00b801f0896088c037820301223ea492584590c822b5a0d3c94d0056005c00f844b2cee5e5c4ec809103ae01bcbc3419d956603fc555410385721dec02d816106e61d84377844d0896130c2298ab3033a186c32086571576275410680f9148a0bec1aa81d7034e2abc29e89cf13164ebc081894913520c442039454834f075c1aa820d05721dec2298ab30d9a1c6c25a81a70f86205c186823507360b44b9e40f98dea129c252801700525fb436f89110e6610241e4955501f20b2a0d3c5e30dde226c351860905f60bf45108a4514d60bc41e4974a833b114c3668a952c12089c283853d1292291455780cd033a21e4264419d86ae114c3e1968313ca27f41cd8b7483130bec2f985f12b0e0c420b0c76100b20ae454980ff151604245c18a9708a62a1a02cc2b9083a01643b0877d15262cbc5c180ff02122b0c56f8453162904ee226844b0b4a14ec27e41298c72184202cc059124d03fe00b844d0052108436e824f0a9203fc1b68b7a81df089c58a802b002e11bc2298adf0dba0acc1018b6e819f1904308407f8caa10d202cc2b9089e112c3c480cf15d20164077898916a250dc998810916021a9c3968afd056629d44ef807f07460d6c10686210caa2acc361842112a601bc4908a5106da03cc1928b53298d01660678ae9027601640948c75170604240afcac71632114c571405985721e24227844b16a228ac02c83f715ce1bcc0af87bf0bc2195cb3b89a10ede2bf452886dd16020bec1a98acf041e114c559855912a6041cae4415f93be01fc1ad820b05ae186c320864b0caa2c0457e8ab30d861164210860b12a6226c40b823882772ba415c878901de28ac4d8815f13be04ec03fc07f15fa042633a810882770b5c15c8b51089e113430d86410caa2c0455986f10d86108436e8953298604140378a7505fa04ea03fc5ef13be00ac00b82270c22080c528807f1601057e1fb82b90f12113c22587bf0bc2195cb3b89a10ede2bf452886dd16020bec1a98acf0de2083c2298ab30ab2057c4a940ef95d203bc13b81090711057e2ed810528a904a622686dd0a9203fc4cb84d882131efc32589d081df033c574802b002e113400f8029170604244cb896f12fa19d40f6845301de2602084cae91706242c07f88f7121e114c33a891a81ff11342bf80ef8dba152426c40cf85721e243c38017005205541dd80cf018e05840948b2f01de03dc4af831d034e29ec1fa841481df0ae43c4816102522c9c597841d018e0eec3c3844b047a26e40ce80ff07f203bc3928a5d07062bc417d83532cf229ec3798109105a53ec39687d315921ffc42a93310b1e062421582af131d03fe0ce80c70776055400b802901fe0c7453d83f50292057a094c155002e00a4094842101fe524cbf685590d862aca094c0c702aa0ae42278017089a00a407b948301f2524c28385490a9a14dc5a889530aba2b9ca61864106ba069c4ef86f3020e29d4580820d02520bf41fa945282c3055400b802902c207041138bc08383058406383bb05721e1c20e844f089a2c9c597861110ca11040e0850709aa152c29994c312be2bc453d835d034e041c09487e9070207a41f2444185722c9c59780c707761e1c227844d09ae530c53d83f5070603bc4af81a7082b057c0a483e596aa26e21c1c0c70776055400b802914ba03dc1a99679105a0e040f489b9047b106c9c541c18de20ae45978b27083a1e1c22684d9291e1bac707933114ba2bc44c782fb06a659e41fb820f105a2b2408489b908365a720b0c15505721e1c20e84a5002e00a4225858b01fe03e41138b270c2221940b08ff107ca20220b0c155002e112c2aa853f10122bc422c809f2191033e0aa84a5019e233439d82b9164e1e1c1c18161082a29720b0c2b9164e2cbc20e83bb0f0e113c226844b05f60d4cb3c882d02c22c84392854b15e2137437986a70dce4cc4588898f07ee070447c876f06ea219411e820f159105861dd83532cf220d43fe81a702c10e0e22084db235a2974283854b15e2257c0d3810707051cee2c5873a919b033c0aa8bb90e77005c04f90428d872b3c325845315f9033e0aa80cf15d22ee45b086148883113437584de882b055415c8b27094a005c226858b0dd613742e7854b12be069c04f906e819f0eec0aa82b90f0e1074252844f089a112c06785890b162ee45978a5d05f60d4c36880c916421c942a58af109ba1bcc35386e726622c444c783f7038223e43b7837510ca083c11e8ac9119a1cec38e841514f508f608181428383) (ReplayFast.packedGroup 6 0x530cbb5819c85fb033c17dc79b12550bbe4938687019d0bb638e83f507460e1202cc059089a112c08c89cf0a0a1734b7e420d924e1a3c067420b889e112c105820d11f650dc48f42d3802e007c7dd413b8ad204ea159c4a92a750abe20c82c684eb00d4ade426f810e2362132c27b2eb1093e36488b4847b11342fb409d8512027211cc3652f0908de1dd832e846b025c420422185825b1a10cc47b1561067e1dc89bc820b048408241858ef60612085c10b033d083e10c83c283d7084c19141e98b8a5ed20ecc6d90f4507561e6846483a712ec27f419b881e5d4a067c735019d01b61778b8080030004036417984fa05e20c4c5692d8104ee35b84c6825700c4a28412988fe5eaa086c05d2ee5041e0198924820b00e4b9f40f982ae253a07ac27f143503be49380cf8572033c077802b002e007c01489230f0a2452077c05901ea12c407783710aaa177407c82f510f607ac20685b881f303bc07a844b0aaa24641c440ef81de24ac08380f5019e0164086844501f259141e588e71206066c47540f980b2033c07a810d03b221ec1b389dd094e00ac13780f90252141c0828a7b141e28d412b8188825312c400b801f0896126cb1e8498820b016406780f5021a1114253802b03b209bc07c887b06ce005c4ee81fd07360d4409d81070962112c09481030c22127433d806b2d862a842c7812b046a04140e98a31142e189457641d3802e00a407e86c505a6074c57d862514b1041649a8995140a2804082887483a71b5c16981d30c4a46d44ad80cd15ad04ae49889cd138227144e489d907fa095c066869e825303d43268388821b27742588017003e112c16882f505e2022c24d849d124623cc47d88f70a0e186c32686c518ae075448d410781de24ac63a88ee81f3103c4bb40f5819e016407782b9094a113c226801f0896016c07c836f05ee27743b782ed0e1a111c5958a1d164628f4206840902561bb43628623041e26fc05c8a8301ea057c375853514ca14141ac8af92b82145c4b3854b222d03d61b7860101e903e60678059020e07a4479890b0252103c37b805b0056005c00f823706e2557c104887b04420b441a7808f021a248c36280f90a0e152c11a862f047252dc1b1972084732bec23a891311de22cc48740f9889603e434b93e4846f04a449186c506c618bc11b820b047221ec222836711ce14b4ab0870705a622f4a7d839b11fe23dc4b583dd019223aa11cc2d12ac2239a11bc6c5046e0b44178893914620834ab042378c5e0d8c362887b088a0d9c1cd81d9142e24e4296870715da22f44f894fb07ba25ac064897283b321ec19b8b7f2d6d041e02d80cf00b203bc15c81d91656057c58c8a1d13de1b1411b8209147a082c11c8a650dd6041c0958967088e0b44ab042398c52112c0eb823912ce1c9453f8af91336145c1e08814847318a413a806f0e7108de58c8b2b0c5227bc015801706e20d9c43f896714ca09d4037924b03ae230c32e8a5f151208dc51e41d9819e0164227844b03b20cdc2f5823900b2033c222839b03b20dc4227844b066e17ac1b3892311e6246c48588ff11ce14b4bdf423980b20d9c1a884a700560bd4178843704de53dc47988f711f623fc44c86d683b3005c00f844b041221ec17a808f02c2076442f892311e6246c47b88fb1216186c36281d527ca141c34c41d9881e537459685cb2b9e523a067c0cf01ff03fc0e5c109170605820e0c9f513c627240ec89c082c3246c4858453121d033e02c80ef0572129400b8029019e058418481c1161a2fec2a2832d00fe259c2a0858515c603f406685b12356170490041c19216103c32a830f09d5058602c8373021207040778a6502c2195411340cf80b20dcc084846f019e07040b0c10900b61bd402c80ef094e12940af8a650dba05840e541c180b2070443d40cf88de01641b98209021203bc11c84c308a6057c516840f10f62774067844305ea278c587839b14160d5431386d6847311bc02c83730412042407782390842057c5698a25081e21ec4ee80cf08860bd44ec8ad7073628041aa86210dad08e602c83730412016c37a80ef047a13ac44b89110472186c3fd8967127224c41cd887b06aa1b5c17a8934847b11bc08486a70dba468c0af423986ae01641b982090212016c37a80ef09d6225c488861b0c821fec1cd88f304722c64516887b0dae0bd4505423986ae01bc49082358416083451841ed830e02520f4c0ef1255070617a838880b3016448341a784ca312a0cec6e70cf506265078a5d0056005c4f381fd05a624b2077c0ef124e2a6c15c416186ce10241e484428257129c25283470812072a083c44d115903e600b801f089603e2081c44b0962151a07cc08f1fd503be0b08761094a005c01480f901de15141968b830caa01fc4b185411612089c56f858515ea16c453080fd0b22033490040ef821203e458a816106e61d842528017003e112c561845301de2b7c0d386410cae10841f98b09163e27ac048837f15ea16c42c884591fdd03e6084805b02c20dcc3b082b908961dec0818afd01fe2e0c07c8ad3156e041c2ab96090412262c3208a2d15d62c3c33e850b08b24fca083c10914aa2e0c55b80ff15a6005c00f80290896255c07e8523019a041c3208657161e02444f1806f1eda3da429e845915d5041e07f8ad312ae03341ab8ab70a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b840c240cb8056130c064802903961582015c507029200a42a9853b0aaa00ac1ae835f12bd00ae02c802b01961b8448d40cb8292032415c805901961e043398b108197016c02c8ac101d22c62015c44f002e007c225802b0c361274045876f0c3a247a015c6d302920164077802b019a257c33b8707126a22f4a7d8a84805703bc06385ef00b200ac00b811714ba257c37280cb132619dc1f387c106520da410041178292032415c8781025a032415c81490f02045a096c05b00b224f45828966822f03240148059019624ac47588ff0e42160418240ef80b601640778923022e0704560411781920ae40a48781125503be49186d30292016438388bd29f6272c542824f0cee2812074c67300b1032601487a500b102262be80ee80530324483808900b200ac00b801f005224540748751057103a602c81a90f160672044c059002e022433b947a811306ac04481a9122d022615c808900b21e7c4914089835603a415c808900b6016415c8e650e7d03a637e812c8113016404480c9022e03a47068917120e1ddc02c835f034a243c47f8d4f11de1b2445e81fb29f6240c1ce84e7018e1d4c0ba41ab80b21b640d58923122e0ae4064878b120d070637288fe83571d2c02c41498192241a096c0c900b22ea451b4089825a016c0158029002e007c48a814903520ae4064890711d606ac02c84a5089e11343a18ac111ae24ac0448eae8353032448380590f0606165d4892a8293032448380590e9e1b6415c878b124504b6b4688ea81df11345b240c980b2061448786e3035223ac0648017013e129c252844f0056113422580ef07b60f3c1ef890311ee09cc0e08ac1025a1c340ec8447068e102c20686c10e9223ec29a88ef291e137c12b850502922dc4274923483b30cec42b41c1835201640648017013e0ccc19e84470eaa39f2077c44f089a11140e081d70d820ccc07741d786760d1c21f40c980b21e9c06441c18e825a32064c05900b6075c3718ac1125607ac17b82f500b601640eb86e31582076415c80170352113c015844d00521dfc49186f502121084b3885372ad21b0419895db038203dc473808911fe23ac06491bc83d7245c0ecc1a900b200ac00b844d05ea0bdc0eb857d0dc6137c26c8b712412576a0d4c05903ae0f840ec858302e103a607481a883b301643d386e883af061448741a98dc611342c184de83370dc4228418580b2066c0c2419d8db2248a0c2c92b00b219cc261812d0352245c0e58923033a088c00b801f0896246c0b0862b0962061447d81d70c12247c3218a0c83af061447d84c3025a072c491819d1236016444d88170d4223dc17a83df2e790616261812d0396248c0ce891b0c561b24111805905e2102c4d6945911fe06144738311159a08e20d4c2b900b21dfc491810903b219540b0412d8f4e0162044c0890259067626188f300b2066c49582f70f4e066433982b9124605843bf8659122e12c434d40ef867a10fa02cc059033a06a41698017003e022c047855901de18442a784a529fa124c50994068353016400b801f033a023c077844b0d0e1a3424c419d81de1a1c346885e8113163c2c880891225061647988ff03ae246a096c59511dd044608882b1055a4532088d15b056a4d1202cc059124d033eb12816e80b3033c34680588207273c08c85b48113113422581190a0901b610980b480b30bbc08880890896126403680590ec2033c252802b002e007c01481030f66245408b8a910a82161448985b10b224b72081c06d120e0bbc088808911ce112c24e806b0932033c3bb84a70f5614ec08189231226243c36282370a3223ac06380cd11fe5c54b2d867a82230164177844f08961dbc02d8110824f0b242088d828223005c00f844b123e242c42f808d024e044446a88fb0cfa4fb2088c91f0ec2113400f844b11de16e4088891308b2165c9f4412788961bec37a8913124611643118efc80db016438d8761019e1ddc177844f08961dbc02d84a50056005c00f802906de1eb43d8812710be023448f890b1246245436286230a561c0445d89c7030a01b447788fb1616235448985b10b223c5a093c0cf0f621eb41b780590e361ddc177844f08961dbc02d820d0056005c00f8029093a1264044806b0a0e247c491891511ce0d944c288bb118a271ca67818500da23bc47d840d1616244c2c8812d080206a4481843f079a23aa036c67d0ecd016606782fb00b2033c036892b0f32045c483802b002e007c0148915034a289c47740898896022208bc02b002e007c014830e8113022424e406d80b224ac06782ef08961e543cc806d022e1274044849900d6141c0158017003e00a44918907122a23ec473835f0e2a26141cd83b9076a231447b88ff299e07bc1b48321018e049a08bc06d019e1e643ca82ef089e112c3b7820d0056005c00f8029022e023448f890b1246241c48a88fb0c4614ac9c9871505aa0e6c1dd83b511ee23ac47f81ef0e6d045e177885e80b30bbc02c892b003e02d402d86f7022e217a02cc20d05de0bf400f80b5042602cc067802b002e00a422581eb093a1264035850712561e543cc82af00b2157c12a819d1b06092c1a882ed061a0c3e4838915035a239a186c30d151e2bc41db8a70861b04b44a28941076e257a176c0cf0eee1fa43f78381118e5a0454f82ed14f50676253844f089a) (ReplayFast.packedGroup 6 0x5eb6d801683cf015c05997e30132010419c834d021e0c8c0f38ad4802301041a4833704761c7c0088ad487ff2ec41ff8bb28bf71cc425f86c0823712f408d45f786ce07fa2fac231214d16562ca8bf88be30fac027411b823614122f6c585164a59722f5ca5301fd0fee113948d03fd0d4e1a983fa8bcf340c680877919fd178e27d95c28bc315b452045db93c2301cbf3878b183117365b58b630f122d6a231c46316d50ea65d98ba107522e8a2dccbd717ca0e8c60445b7805250e22d6d7e1005916966568cab0ef232a2173c2e71916324c1d18c8c81b35af406c97e917d5165e5cd8709173116565fb877917f5164645f8df91c4a1df46fb42458df609122c0cc072d790e7e1cf83a52b2d0e7e5e483b117a101a6afd806907460ed45e4420583860a2c102419f873e361c0cf8dd7074a376a1cfc41d073e361a2bfc04d0bcd15f63ac86c08abb018c53397da8ab30a44bfd454d8a9a35022aac0632e525f6a2a7c425082915366ae877d1abd152e13e803b037a1da41be93e0815f001c05745478d4a02ca2a2d0d921a61bfc86e4543900620043f9944b12a914fe02e88308a7b202ca2e453b866e10fa26cc4d91e750cc614783308a6f130c2f784548a6b1704b7545338c021b02296c3290dd61d5c2c5452b94ee474a292c6e72f72137228fc44516ed07b60c081ec8a330154bc092ee8a2f0a842224511ad864ea42b886ab0c05136626c822b1e5114362f980f4882b1054a604149858605243af44ff9fc60f42276c4ff009d137e26f84ed1ff513fe1c59749253513b626f8fcf04563eaa274c4bf0189135626a8f4689cf09ec13f92f289bf5e549c9822f26011366bca851c89ab09fc7a644c981424352263c717289d12d629280b4895f1d04a7e44a78f22129626b9514894315a4af044658eba059c150831907de0fc4204839888bf0a84bcd44598c4a1e32228c3c90cf610443ab82cd24ce0cdc080444f851629e46c181f92989113615482b514f2426a225c0132b390f9633083e48887197c2f64441897613f221bc5d110ed10ae05e815b01ad0fe605e83f8839307243934421817a07aa192c5690b0908060e18289007a090c10089010bfe0c945528335059a5d844ed95ca882b1f6c1558bd2881f0b441cd8423088a34fa206c6070471101e14880a28803181c12743fd81424c120bcc03700aa05e20fdd535002a0a7433181fb2ff50fe601b93c287a70f541e943f7807a0fd6929816f013d07ae02a81ea87e70a44331945f24a10f9e0de937687cb15bc12f43e3888a0e2c5f143db869a0d1c0c788de8797047c82043c98cc60a3cbcd43618b8a159c46b825f06c61a1c1b043c3823e442a1e0c7f32a6d0eee15a8db6876f00f45f043b388465bd21cbc2ad10950e3e32f82d687170d546ea842707a10c4601e80971dd629dc02b8943058e533419b82170622022a1c4d15322c658ec8c9438591ca250c7ee971d03250e0e04b82b883c319c40f04381869a0d1c0c7975686ff4f142c242f38ab60bca1b6c03702f10d96156963b1046296a1b1c7571ba50d8609d948086bf1d740b4884686bb0d9c190435b80aa459a1acc5b52d7e16c21abc03500763eb21aac42323c50d460bd926e849f0154127433d82b60252198c38f04e50cbe1618570802f005c450432d802e23a2195c0172f950c8e00b8b1c863b005c22f411b802e046a188c0170a8508d600b8234861f005cac8430d802e1c0a17ec0170e790bee00b87ea85ef005c95842f5802e13b2177c0170bf50bb600b96e885af005ca1a40df802e037a16ac01706550b4e00b88528587005c39142b9802e552a14cc0172ab909c600b934c84bf005c25740db802e036a016c0170059095e1c582c304e1093e15a8ab4847309ec327423784ca0252119c01700ae070c1458a792de613b2108c27d15890836af38da88417009c05f973083f71c9c35386b51d4d07be15a950e83d7147c977418786fa061ca4287d50fe6206c0a9800b04b1076620b89650599072e9ec8272838b293c12f41c18e620e5a0d5c0172bda025c2b395a3128506a6132837d112106763f18002830b0a64250418382b6060a0b0c27d2b19057ea85887c82931aac2b8412d855a08a413c85b6822f08040ff81c50dd61b02084c76309c629b207fc017116d03be9cc84c523ad03a607480ef1bee14446f940ef8a4e145c6f840e99bda37a42898de681b31df43c08c1681ab15fc2be83f08007036400180d4819b40441158fb48197005c04d85c7095e199446b8050819316b450a4089890a56c202cc231045e4c1a015c3e3059500a619c8968801b2ffc86d800d2189007e34396c2802f00a4064801f0396007c00b80e8803f00ac014808900b1005e015844b005212c424c8017003e126cb1e898b00d6196430d81491246244c48780cb11e61b2428680cd04160b5c57d40cd80b2016c56086e52a9a00a425880c90056112c24c966f0c86196430d89190292285c5188a2d138a25cc1d985f48057032401480ff0056243c02d80590dc62b04065c149019208cc15c402b8292032415c802b0196042406640cb805212c426181608057130c01580590052032c3d080e981d20582065c02b0052032c29e80ef01d2130c0a480c90572246c0af84530f022afa077c0c900520164226844b0e4224ea074c14901920ae4066c21100b2)) (q (ReplayFast.packedGroup 6 0x206c144829f046e4a42127c69f012e57b453b8095107a093c960912d25ae1464972872d8ace1b62127c69f297e29dc41e8169007a02841278a110e5a5f9430391230472447a396d2790e824a2234fd07720e211f483b901b0d3e3c9c34887d320d11a7e80d907120ee1a4483482b112c241b402e95f5091211a4aff872d007e1cdc164868d20f61c3c34f473781360b5417d472d8c0a406c83482b1206a131401c879f20ca1b0c6df868d048e41ec34fc6ff1b8d193e23e84811e69182e1be8f24870f01343278ad0840316f43054185a59241bc53b92cd258e449c8d38185253608043968f9484034b34893929b2e2e4ae41588097007a0e1c93d963f009e0a8c04a8e1b2596080415c82c925165ce439b4387856200dc115874125160a34027827f06160e1c16f80092f46209a0c2d1a7259a4b1cabd8f95009a120c091818500621f44b1f87c9009e1f2c04a84c501a5061696392cd2af63e540918483009a49ec01b822f00ea1f1ca2580ab05520ad49458185002a50b20c2c185009e1a7c04a47d3846200d42c9472d8462120c39647c38d1a40323e0cf9d014224743e081cba8be0a440e582348d3351c413240778d2246847c792a322424a7401c86990906013426280a100ee49d23e0cf451ebe3e447c5874b1f191eb65ac85b08f57131401c90810be608ac22a88630f7618dc37f87a58d1a43423cfc5f30456525c22a479ba1aa1a44856424f849e4a6434892b88e03431434890a6849f093c38092a30e02028423991a122424a7493a8039098a1e6cb074701814255ec34892cd1f2a469c963870124f5093e15f879f215242c481086072c1e21bc457824f215e1a3433f87631ba9093e2b380ff049e42423cfc79f0d2243623cfc6910f3d1e8eb07948b20591e7e30382bf204e40fc86984992c1e131401c886910ba11542f99083052e1a3c2a283fb1c22093c0a38aa9285a425a3cdc8690be6217422a479981320d823cad30f25e25cac911476fa87a39ca186c09b03860c344864769915e1bca3b3c20d176d1d2e2f9874a8e6305ec774410d84862324480810d2fc219ba332c1af2cc20342136c0990082070c16089910639080614494d100ba58fc2b381c304e20804398866508da5594309826d0686276a188d63f040106ae0d583108ecb015c059818d016a5334a8e82c68ebf4e0c9f893550e824c6a3abd081214e43343a090948e971d2c108474fa63a1d049ab474bad5605823a0c22b0e811d26018897500f10a7e959829f235d1cc602280970512070c398802c8e87479412f410183860a2c33183c90cf61d5c0804741837a09e4be6473fae3a151a39ec2310e591cee89e812d229d143628682b105564dc239cc739024a048c8d84739a3fa047c96c473784f60df46b94733ad961612398d4d12fc11cbe02281c314f217fc09392530ccf199ca30472d8062164a392d0bb04fe421a391d123012a099488f441b84f2106a033c2910039005e14783c9002e2114822401d8cc600740338273298a5a6a383c663052219ea329cd8314f203fc208942e8a9718e4b9142058516360c53c9513040a21142088ae4838b0df40bd86530faa02a4004800703890c5e3ea87f310365a2c0a541c98e8a07220f0c16503c253420f4c5670e0e07a4be084d30a950bd60238a79040a0c5c17a471d8ace1c741c1472182ba14d238ec5c506c604ec46b94808a972d649dd4323845e152a107c063119613d42a3846908da083c191471ba7620ad49a5471784fa10ba291cae507e1106e0bd842e81af02f401b830b02b626743fa87e301ae148c06843db820e46dcb08418f853a2e8a032c09709e2159c1ed81e90e0e019412f89d7083625fc0c783490c610f0e09283c28e2b0c2c61847098ec21c1e2e296148e071b8ca5341b98b7605540dc4701824650ea37ec3492e1d1bde3ab85848d3f02f40ad830b0fc11a6634f869902464682379c2b514b51a0e0f686828ddb1cbc37646f180ce41120cec19d103913d603184f509e2151a377c29d2a6a028c021816e8ddb1cc412f455b8cf61d4c34d42f380ae0bcc2ad808a8dd3460c89d914d0be608ac46d46e780ae02642d48eeb128652fc1fb82c7299a280c10b80da8dcb100484841a982b606a2370d5752a46267236fc0412e1a022a36ec24314ad1b66336825e8a1b454c156919288972044286410b8216112a36bc2ab05624282305c60b29091b4e331828f29951b3651c93fa8d930aac158936c8d8b29e4361c1272c991a962f681fe8b5b11a4aff85ac8a2b145429495728c131824a8946a3806a4f8a350c03d11711a7e0928699a53a3f4408f91d4876716fc1d946839e8a05f47a1467d8b7e5c022a1c1590b7e150c4944667866e0b32281d51b0a051366bca84d88cbb047c07c4659849a2e122adc55b10311956aa4948a8c9f1c5c3e8464182425d0c7fa4013804e004a317c1812d4253b429a4629891656c2312d4430eda1cac12f4623934a0f1230fc04d06d91876185903e83cb43f4b3281e48c235654305d6472af1091612296c908d9182653c85ff824e499a2fdc7730eda0cd43538710819b5e5406640cb8ace032a119c2ed04650c0e13c868280cb122c032411b860617ea009c01302350fee54c83fa895f15ac25741cb8952072a198c6670661110e2fc844287a7134cbb7434d80b642d211dc3d313b5) (q (ReplayFast.packedGroup 6 0xdc262847d0be65ec422a84e310c2220c29785c308631a346ea43edaa5a413a1c6c471074a02c4858946b0e461f54878881b0ace0e321c3c81b070d0e968b59717080242bc16a9090871b03fc1c3d63b213d0c5e2e3884685d300fcbd895f500ba1224b0982e92b9e0c364608a8084c35ec4afa84892bfe573c17d41b78d2202ba0cec4772c1d045e09084c5022d02be03b902721a6067485480af1e6606ce026826115a102be0db902721520ac4057830d1dea425c0d98319148d06ce15881b2861b434c813830d207d06de85490d3204e420c0db8f33046f01345688125006608a4a1841b7a10642a405790d3204e0c5c11b8ee90faa1f6440d88fd2c76425c1c390c5091e017416a82e921ae04740db8184870f08dc77487d5103658ec84b87d710d61f6c415885d00760ac423894b321ae159c4dd804f02ce1d741e485370b150c5e869903f204e42a4158830d847e415a14dc0ab04c3281c3eb423f82f604142ef80ac833b01dc34580ae822f0574185819d042102be8138e7521a639dc86c811708fa08fc05790a905622584862826105360b2434d8751212e415c0d9817b0542059c18c846516e6263438f83ef2da20e34a6c429b80ba01044648d8314f20a2c05f84110bfe0c3436f4261a1a60984813423fa1b2434c23e90271e6600d40928797046f05ec82b41b3809e415c4f6817b06fa0c5c05640af822e409c11b829700ba010411f90d31296047414d830d212e0ad434790dd0b8602bc02795e5028e0fb2057c42720ae269c0bd837d0366200c40087f3289602bc0a5429ba1a6098681f944520ad096e0ae84c510c62184a3887e529be000c005825b074a098211bd0d921a611f481390c52c1e015443887dd080202acb5a909683e32b44092971e80f701ec3eb4117a1b2409c869908308fa17cc01d81f1022e42a41158741212e0b5486b8181077a16fc3ea87db0fb221743dd888b08aa597c31b41f1a1b2434c23e90831e66128c092822f1682528c5c74117a10600ec86c85f321a611f48138117009e0a6c0f8805d046e425c15a83870d1e151421e860507db434c86e85c30a8a059c3ae8e75204e39dc82b817b08620fb221ec88511610fb686e90d70bba06441f695f88863159c423858b08da10c42529725136e0ae21c3d0d3207e131422a88610fca093e0829056846f434c813868f07920b5486e854520ae2a642ee81910b8605ec67f41f1a1b2434c23e9027218a583c437868f0f76151451f4117822e425c108881f0fee415c4d3972e822f434c34782d521ba151486b85c3084e06043b1878d2d62238203bc07701ae1a2496440d780ee1f0423c868903e24b1c06b8f9508fe0e1a086c22924f5035e0f8912725360ac406b94d102ca09dc3f792cb012a07b4a4287d51036045c93d810d2c7e4a2c11b804e822f10bc0f1928a81af093c89381f125360ac48d381172596035cb1f87e881af4b2c963803d24f62f8402780d70129045e963824f00ba00f40f887d1224e4a6c1588eab1d5a025c15c866f2be613dc2568243021a58fc94582c9009e09ec1f282a305de045c21e44ad85aa4a9cbf084ac849f07c496387d1224e4a6c15887a929a21fbc965819103da093c67547ef9d563ab43f5c09703c20ae23d4c1f1224e4a6c158803d234e1ea49658be10fd3013c70d80948f53469c96384c5007a07c43e8912725360ac433795f309ee18343d4927b021a58fc94582c9009e09ec1518d768f53449c94d82b11d563ab404b82d505ae0b246df86eb17c21ea46d747d188de123c1c341f18d2e07c47ca92c714ee469c0a08123098a29dc8d39577009e229493d830b053a1f4461887d393ee30da23cc4790f811b8e50c88470dc6529c2d944798d1211e2389c039098a02f4a5584548dc3015405e86e11fc20db49474479a24e4b1c95c868b25360ac423c803d17c251ac3ed882b0e2511e67ca8479070d1f4693d891d009e09f40fd928a8e27013c94d868725a213b4389972724f63bd49454387a536449c7ca838714ee469a3e0c68920dd1eb615a90908f530c2c02745b38f5a16ca39ec2011e491c8ebc0946a8d3f42bc3d7908887cf42ac3d79084830b1a1c86e4077830a01dc96f907325a611f496f912b07ce3e6434f81a10fa64a7a34fd2df225646ac39e863b8d224a7a1f3c09725be52fc01e83e7257a0174244883d0a330234aff80da87cf583c4b08871253e1f74a98863b25190a7e87590df09063cda127c291059101de0c2869f00ee093c14f92d708fe3e7214fc48108fa3e5a144c47b08ee3e5a127c46f297e29dcae78155012a20f412792c1225a46bc21092e4849f29dc41e8095297e05a423795cf2af6093c144912508ee44a2144c2b1051211dc8d492d51c364ab2144d1a5257e386c954424fa53a11dc94c40778d3e093c14f912d1f3a01dc063828880ef44b47ce804d25ae46bc03b87d10f524a8a14fc24f0d3e0a7ca68816503420f9c89082a3052244743a0911e87cf09dc1f386bd05460a447c587411f190f9e13b8f8f230a0a442f9822f07ce4a1214fc077053e448489490ff1e8a00d4262812314861f2440d885d08aa17cc88e963f0ca61c8a14fc29f0fa61f0214fd29d1f1e468402680310fa213143e487c710ba512c22a80ab0be60aa415a927514f24a1203bc2d100ed0a26a6881a125462b443d787d50162) (ReplayFast.packedGroup 6 0x8dc158835705363f121abc279085e05ec7c3429b852253447b9823f1f0d06767ea86a3036e4eac16a871a80f701ec14d83570e8206747df829129a23db416a9003077a4f6c7c143579fa20d5c240822f0f3a2c5a14dcfad26065e5401a84810b25067624087ae80f7067414d83a5056201ec48e8a7708fa17cc1f6842304fe0e34bd49642874b016c01d85f308fa0e94026822f036e1a8ca788b17056a1f240bb817b10ba115426292450ace171cbab82d517b647121d2c3a502c63d94a228f7c874b0f441c68a771ec90af62f9847d07190a6e14d82b100f60e9415e891d1f4d0af621182bd2c850e960bd8f78857b09dca6883a485373e940db86a3056a4c1c16a92ec80f70494bca8ad1090601ea0cec24d09be128cac98b8e82f304a404b803d17c20a6caf6826114ee284413b819d01620af49f893cd24d247ec0bc9366857b0af421e87d528d63ba40bd9258887b1f2c40d963b2396041491b42bda3b25114923419d887a067422482b104560af43af4449a3aa0f443a59346833b0674158971704561d04955817b246106761e8819d23a21d2c9a1419d833a21a440d8211238a5114916443d887a4c0cbf2931a887b10f4b8b8794887b4884a2291b485370a6c9ff843d14ee47ca21ed393056208fc930429b807a2f84027829b271a4c8c1588448853700f45f0804f087a0ac414d8449845609fc4dd908b104e002429e429b94ee0a6a21ec04f260217cc23e852b071b00ec090815d0616131422a94a900050a7e0bd80bd0cc904a6abd829d29a20a7c348814123023d448bd913b094644242f981290a4a10f214fc6912af60a74a6881410946112414f91ed0c82564c5a0429fa9a2119c019804d053e120ca39838d0f9205ec42e96e32335119e25181411ff63dac09084c52b2617cc61f85251881112614e94d105364c8a21ed1811ea245ec251822f090604946a594a31881106e23f952887db3dfca228f66874b3de4a228f60871b5d0c2418796853f3fec8f992612b2654a214dd1b9288a48920f8c1210e2902ae9ac81c524b5020e05590d50d1202ac875902b015e113486f8077010642b4b8b90c905360a7c0f88f368537435424495f50d8611f45de41b7809a0a6a057c0ab00ee02bc86a902b215a06dc100c68921d506de86a82b1210e08ac82d817b1dd21f6c41582e308521a3487740af810602ae03b80af036e08040558691071a1a24817438d9e4240848148125090608c403c87cf111e0e3481683a50d1a40ca1c6cf212052120c810823100f21f1c43396d9204a159c2e382d5203e0b241568b39170e178c41b40ab84021a440558f3521560ac456887db10560e341f643e796e6274c5dd438d84620e32055c68904021a4405583e7024a1a8c85790bd21e10f9e79d8f2d1e720ef43ed888f074a1a3479f43a58b7e0e92055c5c705aa0b24344868d01563cd485590e321ce0ac45688231078310a458d40ab8d1a0f0402694f10f8e512c56887ad01550f067968f3f05625fe217dc5c30a610856a9583bc84031a243488041040240a472d9021205e11f410a97b12bea017424481470d861cdc80f82ad143e0f9a10ad02f205211f48128215205a1e8c436888b2eea406210ac60708fa171c16a901f2e2608e445390230f961d74423901902ce041480b42018d220804855821521c6431c15f8960842b57d4302952d20b10806348804104025ec4afa81470d86085417d8025155a0ac44cf834383020f0210ac48908ce0174afa97b10b8e13dc10a802506860ac420d8a2884031a4415f843d04010e9621486ff0ec61e32100c68d0402429c86690cb21a20ef42df84290dfe1d8c3ed888f0f1908061d2971704010e961d290b0887b0afc34885c705aa0b24346843d214e433486882b10852170c37f8dbb1b822a54af8443d887a0ac4b8b97f921f110f637290b08837146c2948527144624dc2248a3287cf051c01682fb097a08521a1c02512660ac450f42158b8e159c0a386b304be18c42f4833706860854028957f01b65eba100c72321e106de0578077036e1a4410090290d123c8480e90210452093481787410906407c5c782d5096240b42df8b9284031a441008f3507ce193c1f6c68921c50806344869107da049412682010066106c23f8fb30d3d106e12685c72b9e1a3423787af0a3a37542e18b92840302c483f820104620ac416a82c9170d0fb63448f2d05623ca479d87411e560b543468f390e7a3cfa1e0c17b20b908063519088838b05640e241b7815e01dc0db8689040240a4810901d205e0f04bd895f5091257fc302847d00761e7c26290170cb600fc39b901e878340bc1159029204a11dc181901f0be6195416a902c8403080487190ab210a08ac3a0909907da431cbd895f509120b54aff90e10e6e0ef482c803f0faa0f0482043ed856251ac3ed882b071b0b8c214868d21cd08061c6843d007e11e410080b1219a5ec4afa84892bfe1cdc82f841b213d08061c6843d08f200fc10097b12bea1224aff86050e6e0fb43a0952d20a108061c6843d08f20ac43ab82d52196415410087a488f300fc02d8e6d004a429cbd895f5091257fc17d8567057212941a69504887b10f482390b1056208fc82f443d887a0ac423c822b095a57d4302847d0be618ccb0e889c895b40f415f87aa88f340dc11f904e887b40e483f90a70242)))) (q (q (ReplayFast.packedGroup 6 0x1956026809d1f6627e49d6969726dd192604e93a68c830274a0446378d465082280c09d284214049fb4631884609ec6234515813a436a1a8c423013a49bc1a8851527ed182616880a50592108c7c48fc705370aac14d45e9835e200c3e581048253027409490488a3f0b445be85d306aa147a2f1c15724dd177e28384db098a30722c9c09d21d9162e2df94208a5f159c2974563814a15660c8853d166515162e386e28a870274a2290608253027429d812120c204a4879453d82f60604938453b82ae4182297c5c7062e1d5424185b28a5705c4b468b5a8a4b05ec2a144fd89fa516cbde4515a8ea1f5c3ec886b11fa24a428a81ae8a37201c0d745198b8625e45f244bd8b7e5012256c2ab1671120e50c8703062d06de15581b688ef0274a5f8165249251148ed43fd813a3ff4351940c862311c423e93f885fb04840928f22847f0134a7841b38a0e1ce40908f74813b141c052809d00ed045e94492a924f21d2c96040afa97e010c04b96b30912017428c409d8a0e029417e8525022e027417e8311056211dc0d980af0a0e029426d83fc822f02bc052809d05920bf418882b108ee141c256807b022e58fc34384ed0905027617e8311056211dc0d98291013a57b47b7823f1f09027617e8507014a01ec04e8116895b497411f91ee87fb12b48e48f6f107a02848f4835b23750c460d980af0a0e029404183110a4a3f4c01e925307f90c460528507010611dc0d980af0a364e3c7e784bd0622045a28dc0a50a0e020c14881b3015e57b4344851a88ef02bc05282fd0086058c29582c908ee0ff4158852f0a7605ec5b988f517761a341aa453b814a0b24158852f249e108c29bcbbb0a631a34222452f814a013c92e852988460a6a1fec3d12692490ca3d83fd056a0df40bd815904ee06f45778aff0a52207a23bc507014a11da295c2fd008628420cecba5033a2e7a256c5070242131425645298fee5e9a293c11101590c36b59830c8a4b028408b44ad977e12b45a1451b80f63f4a25ec07b271d12b6bd782cd068a0cd40a14483888a2eea23bc619022d09860bd8260836711dc23f8035015e141c0528125036606dc3cb82a9056a05ec921811714f248b223cd79b094a504a057c2fd114a1a440578477024a02942838117264a00cc23f879702f6497223bc0a50a0e01da1d1cb4109622d1a057c2fd114a02bc0d080a50a0e01dc08b957b1ede51147c240af814a141c05742fd814a0e8a08dc0470136198c1458d8314f2070c30484110bfe17e430082cd2e0607f41a5833704360bf408d825e88cf5b0c1f944498cc60a2c6c18a790386532c2088666861b122402e97b12bea584c186808c887b5e545c343dd8cc61562179c3dd05e507ee05081fa885f55ec373442180624f02183c28b1b4100860e3948680270084009420b860e082a0f3c34103cd102e283850f2a0e03f21f6c2a90afd0f0e497876d0e5616121d2c70f18090e8e2838082871b286426780ca87134a8c93a96d525310b6e0f692ca815701dc041811701550b3e211827f05b502ae055807b0d12496c7fa817b2a4e1f5453b87f3160e47b2055c07b007a02acb598495297e1a5cae78155222e064416782b116e6284416442cf94ee47549cd938308424902055c03d17c2496c0bd9323009e02ac9c682b1084609fcb2140ab807a54c4a3d82770155045e03b811701050676b5b840b0a75045e03d81170d120672146c033009a08a4a19419d8d1629dc0a0828d06ae067448e804f06162ceca3b832107e60b3c0888b38833b06747b54357ae8619047b542bd987230d41d18c32833b11fc0ce428d9f56489420d91b882f304940908f60822f01ec344807b007a55ec0bc828d022e07165f0804e822f0444164809709ce108c0e2811705363a849198ea3085e07840c082b924bd0a6e1cd817b16e623d45dd4117873604441648bbb11ea2dcc0bd9233022e466a0e2d2f3038a4892146d301268a2f840278a77022e474a0bcd57b007a29dc146804f0536108c15889a302f2466ca9286870b8647da0bcc4230562048411f817903020b5492f429b851a013c98091d3007604840ae830b0d0e48fc276829e84c3060492f407b814201ea11bc0350902216a0cecf6b23365d0c01a962a82f3270c77441298b7e192203dc12900f605e4126819d0162458c7ab91870452049423f80790f92206c1c4829129a2050459a419d82f209340ce915d1ea644f4115873b05aa0a44a6881410786064488b8c1e833b05e4126819d046e08ac53b8141166a04940908f40846f06740bc8f4b024a120c2f98237220a0e3448e83d0846f120c11794d104ee01e43e4880b0522158c8a4419d82f23d1c89a81252f2a120c03c87cf1056067448e9136833b108cb9682e5226609dc16a94d12282440432e911082f300f40bc80b1230e29dc88c910d020a1f9ca388a11071105e601e809702f252fcaf68a7704c205a413b819d22ba44f48bc85f3267a0a6a0cec19d046e0d5c88382bd22d10d5e23b85f30537181c1158633113e227440588672fae2ae211bd159220a0f4423b85f30719067689a9139226e11f43038239142244ca0bcd15b22f644ec2f9847d17c2013c13f838d0dd2442414894d080f704a40bc807b01620674802939d009a08a40198ad10faa1f5c40d846b2c7601c49b3811f052253448fd419d833a) (ReplayFast.packedGroup 6 0x199601c866527ba1204333c689016119967d283bd0faa1fcca9b8f788cbb0274052932f01564cca32dc03908ea4f7232ac22b1a19105e20b9311059911a6234800f1cc1192615986410b61191604e939e8adf08a416741038d6e15bc32081030b6119062b7872904bd18de8fd811f200902be057883c832b1a4414886630ca2019c91481948c633cac11b909e8bf709341868d5f0bf624bca6e8d5b1aba1e1c6a04609a15207b477443c7ac0a51dc33d425d878e09722f4d52f2daa46e22efd27b25725b5496645d78562311a28fc51f24a911ee23d84008b6b0aac3184593a1b642a4568946b1e66162e77390c4829b29f486c40a795ba053415480a68ac71214570450d827200fc2e784d30d1a14342b296932bea1aa4322450d85aa1a340094449814a143438d412788e6100204dc0410136049c0e184490da64ca210dc5cf07a5049e53c81c3024e00b410d82cc8a3b559cb818213026511960b384650eba233a0cad64d03290f4e3ae83d28033526400c851c8ab34e8c6ea81812d71150e2e080808a7b0d8ca40452589025eda28fcf811dce497a28ecae129324c5415c44bda01640247d78fd30e823f02209c68d009d06c68be84ab097a50240d8822d845a4f9a0d8d0d5119605dc92e81a123de073c9644147810e3ff41168fe8827b50f44cc813d0362104c0c98339023225fc345814689fb09f484144bd8956147486a84fd007a4b249c784db0d9a5fdc21795ed297e013c2eb84bd05e6108c6f7451da1aa13f49c7851ba59250240b185a9085e013c9ad94052de2497227ec4fd25923fdc092814109b61b345a144fd9fee43549c792c902c6013c211812508fe0284992827f045201e43e7882b09f914568fa91b923ce47cc18191c68a0330742db8ca489fb08a417244d98246469a256c7cb10362c4a0efc229006611ac40681df277112ae8bd8477a7f610ec23b84ab2aee434a255d323258e021c7fa804f21a60a0c53b935924b60f6c8f64477914a434a21dd0d301424fec869938d28024c8c21d9359025a3fd453b97f723da013c9e3925a8877434c9fd9323258e4e342d4829105aa53440a08357087609fc424804e88774c8c9c68ff504524ff4a008c23049a477434387730876500a17ac5fd0db9081602382f500be081220dc1910a3d0ff67de9527246506d63398b94810b5a843ec88fd030217040da8085023e475a1a8c2db23dd060e8d3818325950cf6bca900504563eb2009c493027200fc26985cf2ec6593c113801301f90c9e0f692e4862311142768ba4861b136428e42e98b8210a467a40a980aa497405e815702f602a458187d503761fcca86827285b75014a9b925c858b02f40ab95a0836b06040da426184c20b6a14dc15d067908fe3c785b0838343ac2f99086825317cc1158d5481d35ce40e0825e813b0274074812925c106de7d08123236504a60948097013a03a496781b70ace097c2e380a505aa1a441af929305925ce404a92a5256a0aac1be827b0cda35ca0dbc12914ee03a404e92e70a0e46c401c81b71f3e11fc39c81ed0f2d06de074809d23624b3c094803d297e20f404a8be102aa284405092c3250211c437041b3a97e059441e4129813a03a483c411b858a0c9a074c129036e03a408d8163034206cc324817b013a402c9eb8125047e0564211851a81d304a453b80e8836f04a408d81b72af6058c32094bf015e055404e864906a24f5a0dbca7702510526211829a8237164c074c0e90236145416a856702525fcc2e3809d029216d451d80a50592418485990a1218205ec36b837d19d1052605282d502525fcc04e88f50722029416490612166428486086d71085046e348851481d304a40db8689025206dc17481a102c603a425484ab014a0c34188816508ee046c14885110cf61a340a44311813a058c0f185df024a11fc01a8654861b0c340db42e9825206dc34482e881d303a40948689036d03a6094809d0a7a02940c882e90622106c07483fc88ef027431b85de81d306840b18043012e141c0b294d10b1219c43a896692f4a56cc222838b09fa03a2188c129036e141c3468a770bb10c36021850706190ba609481b7013a14f4052819105d21a3423b42e9825206dc04e853d014a0644283868d096217645bc831108fe11f4174901088ef43ec2e18b7c88370274a5f816507fb162c5be41b7813a436c1fe81632af606da186d4bf061a059428041b7813a498ca06804f0a4a4e52094c477025202740d99205013a1314ab5900a8367027493741298252150c0b48477083602742ac82d50d22177c0d991cd036e476a0d9c09d0a8611dc09481690836156416a86910bbe141c0a081b3095a158c2f1c4c32ad5177e7eb86091fc9158e3c884450716131461e44ad814a0b2492484ad2471156623b809d0366141c0a08562883702748fa926308363ff223bc543025211dcbfb816e88ef150c01e957b012e029423b95ed14220b24396812902aa150c0b48559013a02940c8853d16e6147c15585bf26dd156604e91f524c6013c090817b084617a22a1c09d0a86412229dc53b209104a604e8507025252fc0a085590bbe178c90245df8bbe48122acc09d0252196ca5f81b30a0e050405285450ab1196e04e91f5288a498a094c5070a2a04a42a285928bbf04842ef45458ace1a342a2432f865e097a31bc09d0c6d)) (q (ReplayFast.packedGroup 6 0xc2c158827f017a224c965856700ca4ae4a3587d50f9610ac2eb84c32a7a13b20c1c187294202540b4804f2af63e5404e92c7053a5344967805b039a02940c180650d16177a0c3c29d29a255ec0c38ffd23ea1a3c019811f2822028c0aa8169009e498c1858427053d061e14e94d12af61a3c0c38f6b23ee52840aa8169009e466c317817b23e21c5c2b38235238d020616287d50f96206c1088080830f55ec0c394a102d2013c11b82c587fa0ad4108946d103e3e041d587f7058908de0b481fa830f1f5440d87cb2af62474027821103f602067de81072465004e0c38013046e028486a90db013a434c3298a791b0610440e1828b1cee39d43ae851d06620fb482b903f10720c949dd85bb0ba241bc86b808121b908de050809d21a6435473b8e75014a425c22190a905920f9c027875d05420fb422685c5046e0c9401186612f35113683790db056a029486b818103222dca1f3c0a508860b24050909721b60ad422690d7073642a405283e720dd11360509097088642a413d839b013a434c86a8363046e4364011868721ba1134799804d0a9d113624b824327be51349e59517102508de04e90d321b608dc79981270b15110e05090970d16436405090d5013a434c34790dd21b60ad409390c50a723ccc026946d2c0654ac38490d6882f501420acee727cd05260bd80a505920df40a587f70fb210540a49394882b02942934013830e0284009413b827608f2192c839064a20e4af0873288031bcc97143af82c6481a1bfc09d25b2401c9e791fd24d6589c9cf419780f601da0b9c7db115e0ac452d4013813a0294009810181064392009c01321da1134348868d0d1242b487790eb046e3cdc839810121d23b9cbf290c8820310a43b191e10b821f6c41588af111e0b8c22c86ac80271a440098101032e029434686891baa026c8589091024e0394853401382021a440cb801300b61a3434497e502e643e204dc4930a1a026a0b9c0550562029401190771d0a113c214909f188e09ecb0190bf0ec6117c878805d827614f2009c1970562040402084930d22173c052868d0d12004c868907b003257d402e90f50d860ebc0c08191133e16b2009c6890d1a04042498691032e029400982d507760b24866906d085205cc3ed8ee902f641520b9c2d5212a0ac4052882b115e0b8cb7d96ef0ec2189cb1989711b71004e344868d0202124c3488197014a0394836801321960ef404d87db0ed24252072c6890d1a010424985cf2bea0174bd883af01ca16b41bf863f02e50ebe02e84d3027252f42b286a915010396aff97e102d616b428480e50b110dfe10d875d05420ebc2d641018d22065c0808f2d0d1a1a2479f837f2ba63cc21f6c6bb0d5217e4469437f9e76181c53e812710de18c445782d50d5a3ce20cbc6910d1a040479e90790926173c05290fb07da1a2420090f306fe17040c084450e1a53740cb85e7054213ac36d897b0e65100687b90b31d123a1c052856705aa0eeca8282c90dae433c26584730a7a287c12f43eda1f63a242e7875d01ca11141bf856706990dfe83c90b30852029487985c103020ba420b8a790dae36ea080c1010d2242cc344810121ee120401a823106fe198c14583ed29590dfe87b82310dae15fa080c5cf014a040401182cd082a1a247418e850d1a1a4420082a108be5b2c1bf4415814a040401182cd0ea21d74348868908030134858909f21f242fc212827b08290b36331828b295a360c0e1869108a1040605284010cc60a2ca568d832ae2104434886c50bfe0b34221834b066e040430085ea8803186c03584010c621a44848440188021a4411b82b5009a42bcb1484308803186c1dd8691046e11ec85343bb890a00620c3c187077617a4843868905aa02c483e865d08023ca232ec09d210a423477381272101100604e9085211a421c24095d3080242022f4c18707761974b2586890d2202c42f49305267208dc7d745e98d1202c42e586912c9602944da82d506be0b242f4930b25023ed48e093172c4e48aa2f4c0a50bd23e947d38f8b1ef20ac429445e9890208dc93a91b52a5248821ddc187013a0294841932b1d764c8c99289b500ca4c6493d83bb2af63eac2f4868b01610eee93d8ebb2106027499180a5264a019498c80550b8a0d7c02789b523724cac98094690faa1f5c3f9881b244a02f4162826506f64bcc148866304e606ec01c87b6830f0eec992809d26464c9c995908324f6199498082b1077a1f543ec87f31116199c8dc92250f26061a333d27b2a6e4892332d32724f64cac841957b1f561a3c99685c10c2248921ddc3bb21121a44846906520fe0ef43ec888b0d1a413c3c9908e87771a4405283bb260a4cd499c82b10cca3ebcbfb85a924fa4c4c16483e78302108c1f34665a672199c98243bb87764cfc985865d2ba6247499093170cca3ed42d492810b6a4be2332c65d2ba64c8453b91c10cb64a021ddc3bb24ea0eec3328689016208dc7c542398c0e08e47d1466583661a2493c92752fca02c21ddc0a50cca5fdc2d481910d1a0e2c22283bb03022dda1ddd307244e3f841dd92f48ccb19947d893070ccf08dc33346658cba199434b469d8ec617046fd46978b9e1a7c34b869d23311a7e53b91b48d2f0ac41de87d911161e4c0c3868d2385061e021816502c6134ca6896ad086e09dc97d81871de5) (q (ReplayFast.packedGroup 6 0xa349cc403380ba0404b5087d708d6004c019804d004203d402a846f09224f74a39920280ab03d4054805d02025a843ec888b11fa06042c78081003200840568055014e375409385c1010a1c842ac815507a2138c23441278cb64e1207ac0a900ba0404b5087d91116020400c80210342490c3c98430815b1a448eb40a980ba0404b5087db1056020400c802100260ac414680ad0ade047c07a816301510406040805d00320084009810104520ac41468ad1023e1f6c41582d10d1a0b8c21483af071504060408149020201ac0108013039a05343448691276a09349d281270be61204a4c85630de2352a0a6c0210d224e8a0a4c1010042004c2378491090a1ebc3488127a74a5b549c2410180420174009809d0d221a349cc941904520ac41e08ad081531a34903408180421a24053809d282e017400c802100260734052942501022844a2f80430ca2065490282a927ee131c29240a78d220082040c06b014a0b249d3824d0d9210f202ed2e100ba18ec010405d80262b443ea881b2c764a3401086890026008400c80a50f5e11bc03b803325be503c95e95ff032900660108691013a029400c8100804b0f1c6844019804200640548127010239b402d90ad004a159c12f868d00b9020601080190152049c34480a700260734158808121761c9487584230d7a3cdc7738c4721910206010801901521a241dd8080824f1a24839906920ee0eecbf2906c815300640538021015241a48359075024e1a3483d4127802609fc158842503da590a054c019014e008405490ad215e173c0c08055088a0e2c6ea85c10ec633d46398dfa81530064053802101523f8405680f58d1a3bca056c173077902a600c82b1002609fc21183432c85015634680208033029c010801321da42cc83c90c10b9e09fc2118055090a1a343448019088a43ec87b90f30b8217cc6c886751be9015601090ed216641e405390c10846004c13f81cd219e015405490f3030253843ea87d7101611aca338f3d015a1a2487b850d0be603d482440ad814a0b2415386d719ae274c6ba40a9a1da0b542da90a0814f008400980a721da41e410d904920c214ec01d80bd0152433c58181eb037a43cc16a90a08153574c87640a78042029c83990690152574c83640a980421a24bf29076814f008405390ad043640e482980a9214e02b4857868905aa42c40939090815b150c21840a9890a1a2421880190a8642ba053c02105621a3405385cb0b9e43bc10a90e8814f0084ae882b10042004c05390c928d61f6c415868d21de10a4171822b0401029e1588021043602041a180ad0faa1f5c3f9886b0d1a1a24053952b20c654dc82540a7a19629f487840818042004c0e6868905aa1d5ca3597e5070e1f52010c0130152029c86a90db004242a404e90d30b261f5440d963b0101029e86d90d7004218243ec888b0fb620ac3ea87f320ae42a4158809d21a6435483787932a6e437481f85d107a626ec0274021804241ba040c2d5212d008686d80a50102431482b817b0d1e43740a68149212e198c01080a721ae06440f2868b0ec6436430b86071a09029e0a490970cc6053434790dd20ae05ec86a809d21a639dc73a83630ace029c02784270306134c26681c92775060e4f6804f21aa0734052903f02d614b41858c8d13e6314a053d0d5013a434c2e28149212e198c0a6905702f6020486280550eba0f4c423903f02aa00dc05e80a68293415c0bd8081218a015486d809d21a643540e681bd056a2bfcac284fd0faa013c0a490d70b8a0f4c1fc903e829b415c0bd8081218a015486d8277050a54cc84b4149a1b61a3c86e8793111221ac345814c81030524027809d21a6436c86a905713da060c16a8ee703d2020481f41838306061e34790dc8307435c86d809d21a618bc2a18f330a7e40fa0a4d0d5013a434c86d875d0d1e437482b8149207e0f4c0f485bb0a7e435c3088f328293436c04e90d321aa150c86b8ee72776178c79940a9802605240c187d708d64b24054957b1fee01340d091ef023e077411781be8307052496480a92af63fdca93925c815305249649409013a4fec9c781831fee02a41de946b082d02a60a4938f03063fdca0482b1259202749fd87d50fb61fcc40d882b2c764d6c14886631376013c0b191ef06a200dc054841483070524a0482b1259208a41468ad1023e1f6c8f7882b02c60b3c0274149830e101c0a48183123a4b3c94d928b009e1d040de88dd259a1a1c968419d888a32320a4c183123a013c0a481d924c648fc0de88dd0e82499434392608293056453b8148830f061c0b4804f02ca05540c1809d033a07640a4926324b6466c91f871701020d6c0f6806b0a3d05260ec817b02921c5c05e91f483b30294164936102224d142949232833b061c0b4804f02ca060c052829103b247d48e982b104fe108c0ce41d9839a05a40b282112bd20a440c3804f03060274052830b03b2498c92d923f04fe108c11b85d704c2019492a41d982d2013c1858037039a059410886630522061c0c180a502f608dc0ec8cd9053e33bc27683b90ea233c20ecc09d271a57a405281d90322194403281bb16064e0214fc44511ea1d4433d8cf1003e0eb4aab8cec846f09fc2118cd911ea3612108d4772c0a1c1a0c3c169009e05940aa8183013a02949678eab234e4b1c94d8095006e) (ReplayFast.packedGroup 6 0x954164915b224e035c027917d01ea442401c9115002605748c182ad04f6108c132837d10965bc4bb880bd103e0974185917f0fbe1fdc39a913b0b8a4eec0a582a30986068c6bd40f58026035c0279183018a449c8ad89b5222a5bc48bf40dd8026409a06bc01322fa247481340c5802655ec81340ad898a0bea055c077281102a627a8628814f058c37740a58036003c07b409d80ee0274ae78431002645843bb8763014a45742e791210b820644889817d0a86340c88284d30785029600980a5015e4082052c01322c2141c3b1877722b2029488980d700264584272850702fa11c467b84e119f90296009916122b2139428387630eee31cca8d84711c110276be288ed1286573c25981770552174c6ea809d287a3b6c7708edf1ada1484446409d80b65de425985d31baa573cbe2809d253a47549cd854324810276be284b30ba61a24b24805b2d2a00f4ae7973b1baa42c437f847d1c321d8c8574077802201dc04e801322be0154856409d802601dc043957b205501de0088fd30d223fda02ec0632fc6232caa98663052208d4a2f82c105ee09cc051833104764114b70851080ab10bc026c5a90709004603b8011013a013402a940726b61d04264932480ab013402a805705a2250c13797e32e3a0b1c10e95f500ba029c5d7868d014a181c3a740a78cea0b444a180572fc60b1c10e95f5066e09bc34680a50e9e181c5cb8c0d0c5618b46098bf50926094a052c0b126d6509c1b2941f085e43aa02ec943042e0cfc1a580572fc623b404c80410dbe00b402e82a10db21b7c25f810b018a1784bb4405d808207f40fc866901ba13a412f404d80aa02642d4866300ba5b6c1478257108a029447689430d1a097c06480a71b06013413683cf0dea0ffc78a40a785a243ac84381c121de08ac5d68b850ce6522421680d880bb198c02a80a71b06026402e40a780aa16a486a908721d6250c15485f304560b7c41388251016219ca2e80052176002418596bb20865d3486440558026462c05391510e8244fc02a82a3205501560098054814f004c053409d80260274344917c814f16a4815409d80ee004434480130362125c02b976d264a027411180a52e364d6a052c5a921a9027649f90d4810b004c8154077802201dc04e8fc1055a0b84413881b2c7602147d7409d9fee0b440428faf013a3cda042c0a11e6d01de0528fdf00ee0a840424077814a3f7c00882d11f5e3fdc03b82a51e6d02967fb84250f85027614880778d124ecc32c4011802201dc7fb868d1f3210a48064085a93a3cda03bc2772bda435434690ef085241ca02ec8ed1652097a026c9910d9602640208057038600b453c8d830cc60bb4476868d04be0c746248f15097e15c42d186f50bb500460098277009a004402ad5ed2055004613b95ed00ae026473e8e7f21aa1a2447689432fc6004413782130cc6097c02a970d02261ac202ad0d505a2070412594890d1a0ddc5f390ef0ce6032406c401180ae09dcaf690d52fc639fc4a188ed0d1239f404c82d100aa2e3434690ef00221a540e08663172a097c33986d50192165a008c0410022066c045405580ae57b4344894321d608ac84380410116584c8648aa90c0e2fa41b8868d02fd01367fb827705a23cdc344949d097a4ed412680a328be2e34331823503aa09ca019c64904bd0086254865f0cc219acbbe4019827614f412f4013809a00cc00c80210026073404e80a5123a29dc02a85bb0b9e174c2e380ab279e47f4a0d941d02ba060431790072af6106c322405580421a44010801900661a3448e844500aa0064019891d009a008404b80a50d1a0e2c02e81910ace0e0409d825f00b614f202ec0210d12004c0e680a5003200cc04082c917762ddc00981cd0032008401986890102112402e824d009a05ec5c6822b045e3df202ec013039a006401080330d12020448e804d014a57b4abd82c90d1a19d41c5844500b9015600c8033123a01340108013039a027405280ab279e0154abd85a9036619149b485b527e5015600980190066247405281cd015629dc010869106fd013602680550066008400980770032247453b86890d224a8c1e8874b2341013603b8055002606f4010804d2c7609e440e9471101a1f6ca2e8ad10d123e7202ac0330042029400981cd00ee02ac00c804d123a29dcae9868901023e3402a96d5252101de01980210032004c0e680770d124a4c040c91d0522198ca2f865104e6119c71e4077806600640268013123a29dc7cf92b52362187c04a404d806600640108013039a0274052957b0b525fdc53b82c9009a4b6495a9293254a46c424982ab06161d9a026c033004200640d995ed04ee29dcbfb85a92af6004c0e680a50156592c3448055009a4a14bf2929080ab045c8d2404d958a51c43ed82b503de0c9cac2403380320084009804d00aa00ccaf6957b0b52592caa78277253e4a3496e92e1257a2b14181881b25be229c3498400806701540198f9880ab00640108013014a1a44346868900aa57b4a5f85a92fee591433a82c9071601765f38bbb0be6112202ac0210d121a343488033002607348058fd3201a4ed4158842905c620947c2944b0e61013601980190026027405290012bda55ec2d497f704ee4e649b293c9282e58ec03b9479084620948a1403380ba004c04e8081006603d48fc811f014e))))) (q (q (q (ReplayFast.packedGroup 6 0x444a1c2c0131e850e06009911486ff004c8b1435b802645b21a8c01322950d3e00991508687004c8a6433f80264092198c01322690c9e0098f4c864b004c899431b802644da189c0131e8d0bee009910085eb004c7a242ef80264482172c01320610b7e009902e85b3004c79042cf802640ca162c01320410b060098e5a856b004c8c742b18026407a155c013221d0a7e0099108851b004c816428580264642137c01322c909b6009919484cb004c8aa4261802644ba12ec013231108de009918c842b004c8c1420b802645c20fec013224507be009912a83db004c89341eb802645220ecc013223d075600991028393004c8bf41c780263d520e2c01322b106fe00991248367004c7a041a380263d220cdc013232506560098f568313004c8964183802644ea0c0c013203905fe009914482f7004c88e41738026451a0a9c013227d05360098f5a8287004c8bd4131802645f208bc0131d2d0446009917681a3004c7a840c38026396205dc01322b500ee01d90d5007641bc01d90570076436c01d81170186013c0688111028603140b581310846055405d8825100239dc86b823302fa420c29a90dd0d0e43640a4c22b05c904c6062827f210639dc11940bb8f72219ca2380c500ae0264061803b010e04440b5803f022e050c068804f02aa39dc86b823302fa53fcbe390830176002c0168149087604e407e96530262203c47e97010a6a16ec86e97630abe1a1c237848d09c6436422d90c4826304e401d80c500ae5174098970b21b105262df867d2eea166c40190c509c6202c337945d21b1050e16a80d18076034484b41318376547cadd40c38222045c068803b212e030c81f816721a9030e0628e771cea055403580c70186420c0558127818a0a3c42290db010e41bc16a83c921ae415c2f79537017a150c3fc87f521ba1eec3f1868729be4364822843b0456049c24697da824f43648628e232ea9030e14788450cc6015c04c8041038605b44c886cb005a58dc1f6845f018614ca088c0d10076031402b809900d6044473a8e77212e049c14788450286052409890830082070c4c886cb005a58dc06195e1079202aa0a4c03b0201050e09380c50076044481f80d1212e39dc73a80870132131486a843b05aa1d741e4843703120bbc34d4131839a049c062803b01a2425c331828f04ae211473b80871cea045c63c8131069e050c652870d0d0e4364a44822b18c9050e062803b010e41bc06b82d918ca1a1c125413198f2031401d8e77010e41bc19c8131194a035c16c87530a463192098c3392ebe0dbca378c8e824f01ac0558131018a021c01d906f022e013c21180d1212e044416a8437024e420c77a869a82630314043803b20de045c0278423022240fc0ae843b024213142804127809e40fc18581cd21ae41bc0ae90db21ba11142e08763191a329c65685a10a590446088803b20de031401d80d1024e02ec84b82d5004e39dc86b90570262511c4008143009e27b40be811700760314043867d0a6a10ec21b90dc8287198c1479711041504c60be866329fe054c4f6837b16d1049e068803b212e00ec73b80c5007e015c04c802d038e37ac16981312fc60d3a08bc03b01f3031404390a881a300ec06280872152044401d8e7520de39dc86d80d12106045c07c953d0f2212bc254856921ae415caf096f108be013a07cc117007603448418111018a021c83780d720ae1a6c062906f1cea015c04c93df11a20d8481f811d01f2435a08bc03b01a2420c06290db010e41bc088843b022e049c34d40f7a0ae0314043843b20de40fc07b810502421f8c40295cc824f09543c890d720ae5bc40be804f039e119481f41178d0e0314043843b0076034484190db0222045c0628087007641bc06b85fd0486010473b8e7500ae026413b827b05ea07fc027976706320c6c189875d2f32117c529903f290216141ec8121098a13042ee8c3d09f2050a08bc03b20ae0314043906f01ae0ab408b903f020a2f4c3f341178076415c837825508ca5cac02740d18222031401d90db055a021c83782792c7651e4412811721ae1e440684117807609e4089c1bd2c762074406945d21b20d940c2411180764352068c0d705c100ee03580ab014200ec99580c50b524bcc043930124f65fdc0278113244a5bc4993403b818a5fdc02785a9010e00ec9a2811714ee474c9e3923e807701ac05580c52fee013c01d92cf084616a49b094bf02aa57b413b8a77022647d4931940d06160df4311973480770314af682772fee013c08881bd2c7620743f1880d28ba045c53b81130076469c8cd96f123e100ee01d80c5297e0554af682772fee013c01e8057010e0c2c0ed8223011624fc08e800301a2131405e843b092e498208bc06b015504462d481170222471a08bc0c514ee146a088c0c50b5248cc94594bf2fee013c063816f02264d74a9b81110ff2112c9af411380ae026401e82d3010e1e4438e81aa822316a494585430d0e4d8a080d06f01ef415c0ab903e81af42a421490dc818b004c8138013222a004c8be803d038a004c062912701ae45ec8be80a101ee16a48a640f7802605648ad913b04fe108c1cd825506fa03dc8848121006e0c2c05e884d078903de009816523060b240888c850e16320a07ac42302d62d6a06bc013204e004c01e80d71422453206bc013018a) (ReplayFast.packedGroup 6 0x31406a803b01321714088856707ca197c46b8e751071038e06880c51cee0bb406a803b0132000c02790d5099613441f682d681ab0344001804f03620edc06880c5010e10ec0d880d5207e42a486d812101ee431407188a9100a222482b81012eea435c16a90972e2657340c290d881ef03dc06880c51cee021c21d81b101aa00ec001804f2be656c400b94a7212e1bac06880c521b6021c854903f0132015c001804f20ae04143f394712c76420c0208a470b5903de06880c5010e10ec06a903f024206c402b8003009e11bc07c9083054203dc24790570202073c389817702fa17bc05c90d7079207e415788f10d3503de06880c5010e42a406a84990d0e03dc86e40f981a2031486d80872152035481f843b0362000c02780e3103a58ec84b8101024d038e3f1824e81ab0344001804f01aa031402b8099007e0b4c01d8087036229dc26b84cf1cee42a486d94810222435c07180f921060a3c089909681c71d7426784d702ce026416982a10632234c07183f10f621b3a06ac0c500ae026401f82d3010e00ec13b81b1086639dc23c80e301f21b3c3d8831901a903e60d884cf09ae0264169948108f2044407185dd0f621a1c06a8603062a26bc51740e3899e135c04c82d32902044423c875d02ce16242b58a530b3a28bc34d80e3017e0fbc1f884092b0610e4382839881a33fdc001804f123a3cca048c3ed08f21b1c30082d68007000c0488fab01423cca048c0030156034407c842301420104062803b0986015c1cd8143028e04ac237903f21b6057401c8653212e0ab40a8824301220474256882705c1054623780c50132015c2d68e22825704ac0a3c0a1018a021c1cd865300c904ae1cd86530286028401d84c3207e00e40ae90db1cee03e421180c505da015c043839b212e0ab409584a90cbe198441c843b024212b412d8803104e229c22a815121b25bd4ae681af0b7616fc86e817721ae5fc43f6876b058e12dc10b814682a31a0431082dc8257028486d80f9018a04440954147808217f412182032d121bac46884dc8287028473b803b01f2028406282ed094a08cc088909721b604ae86b96f120ad045ea1e8ef881f3028407c40d1818a015c043930101a24bcc273908314ee46e491289a306fa02f499582ad2d4e2082068c5a921050196854827b212d000e03281b100ca0344062803b010e000c53b94bf007a160ca3d82f303560e6c0e6803b13ee0314034809900ae045cbf88411034d045e1c8958304d200b2001c00301f2108c4d380c50076021c21d84cf09ae015c04c803f05a639dca40811121ae16fc1cd825f0af215cc82b8ca702fa00a41408c588223026415c4003818a021c8548111018a021c16a843b0076130c81f815d0616048400187e3100a0ecc86b41118736073401d89f7018a021c1538111073640fc85490d3061607c421185b71b0903467fe80d1013239247238f8102b2045c7e7827f084604ac7de96f1072e3fe418585671ed6097c0f08f328257045c7c0815900ca3fd40e6839b05aa3fe40958fe927ca3dc2095cf8101a20b547fc817d1fea16fc07f812b049a137c0a181d309e5050e628857519a504ae06880ff05aa3fe47e78687025e3ffc2ee844503a60ba208bc0d1028e40ec068809907363ef41d580e904fa063c799406581560194269803b1e6602ac53b8065815607341cd8065022e04ac7e7842302865814190832906ce27dc7c08339066a1a9c9dd89db03263fe4108817d075633ca0a1c06502563f3c211827f022e3dac185815d01560e6c7c08ffd072e3ef414882d51b0a3fe4014817d05023362095c11700ca03441418fbd1ed64f1c7c04117873605ac0328f6b0616057405581cd16ae3dac0ae839b2ca65814190832906ce27dc19a86a70b1a17142e88fff0ee2109c2d24065818a015c04c806505a600f473a4065818a02ac1cd81cd007627dc0438065297e1a8401e85a92bda0bcc08b830b1796108c91f93c72689045e0628099010e474c8fa919b238e1454b78836123e10196032815d207d0196055839b02d603141cd81cd007627dc02b8087022e0a9c16a861d00ca15dc2b98c910256323417381a51652314a095c0290a8d045e062808702220e6c0e6803b13ee1874638411184fe42a2032d30909da0672022c0dd02620a7c022815d017501160988045018a034414f8039070201943fa87e32d4a041408384c30286013cb7b8169039206440be8b4e80cb0a7c03280bb923a013a032d53703922af41be82d50685011606280d1053e047c01c818300ca050c262847f01ba58fc022804f07020a6c05e96a50e261d243ef85ef0446511ca89815106fa0d0a032c183018a034414f811f022e0374b1f804f07020a6c05d8065022209d43e487f3157a0df4482834281770a7c1c080bd009e0a6c04b80c501a2047c0e481912a6e05f43fa94470fc62004095974508460ed41ce83b10176311414a8ce51842336c18794a486eb54dc0be85c1128d0776b1d82ad28f220942b740718616057401b827f0452047c003800303b61f9400487cd00e1001e08f880f10221f943e79509000e0772187c04503860c3c439813f06ea24321f3c06314e5004e00984aa8363004c0d843d9802613521e3c0131eb10f0e009915e8783004c7a543bd802643fa1dcc01322090ebe0099172875b004c88d43878026)) (q (ReplayFast.packedGroup 6 0x3a6c8ef402f800a55ec02a4009800a02840b197f724a6003c0178571016a02cc15485a30b561a443448009006e01169d39385260a4e94b6a8fd2806f028434884b32b321a24346846f02ee00449da8037008a019e03b900a808b014c5c980750f9e20ac1718429035a50a499d943b284d00de8f48fed27ea495c08f8a4328922c1a008c0a100173e6493e92df25c25b5495e4009800a028402e8007aeb611b2002c005000e02840bf4007800a001c01b800500160f1c0048261023e073400880c704220ebc1ae96192c0a579c190832904ca0cd4353827d07260af414e826f0452108c6134007800a085400480c700160f1c130811f000e0ebc0228285046e019c12e814108fe16fc1d14007800a5284137800b078e52ec0bf822900220c240048031018e0e6c003821101c60992033c75d042a173c2c683ad09861fc2022c005046e00240638005042a0d7c2e78544806f05a411b4011800a00441d7891d046d004600280a102fe00241cd830b002209bc14e81fb0b320992008c005014205fc00583c704520b44004830b042a02145c4400b8012001410a95ed297e55ec2d4827705460a940aa826f04ca05fc1d78037061606f402280670022002c1bd819b0456076c407884f078a1094346826c80cf107400295ed054a0ebc00482a302fe0c2c2d48265297e055413b80670bde0584407884f078a0df41d64067800a085400495ed05460a94abd826f008a0ebc0bf959b0d12066a022c17f297e57b4063947713ee5c541068493092a09740cd84c502510046005819b179a19e4034400b8d120852004c005046e29dc1554005808a1a4406e80050016002448e81528017001404d8067055a002a004c01100ce011400280dd01360b2403d95ed0012002e48e834e801308a413c80851a0d001604180dd013601ecaf6801100ce0b24002831b06a209e404e400585920014156827b00120ef40bd82290616341caf38d708013108c6ba87c513fe341c6178229023e0bea002c03503b20754192811f02ba08a413f830b000e01c400281db08a6002400587e081bb01eca4e40c3812e026400c409b81360044033807b2bda011406e80a10186054c114868d03de0d6c2118445010a3432061c04500f6028404d86630022019caf694d105aa1a34108844503ca03b4344824d2f2a346c6848d0d1a3a1b441da835506a5026e008806700f657b402280dd0136028407282d50d1a111406181e5071603dc3448197049a5e542e7854d020b35243bd8d4681ef198c076c7452ff503961ad827f02a5026e0f7806700f65344397809a81bb037448e81ee81bb004403380450d1a0284331807b123a028ca2f8153056a532c139822908520f345c640c39de609fc0b940af8d125e5204dc1fd04fe05ea008c06700f6026ca688010813701ecaf6809b05e902761568b9e8137019c03d95ed01360c9c211804501861a3422280a1032a093418983d90ca9026e022868900f657b40d98067013658fc008409b80f657b40ca8067008a0934189822b002205a40cb85cf06be0bd41c281c70322055c3418c50810701ecb06406780ce02841984067808a1a240e68045013601ecaf683c1049a0dfc11780830be612040e28067013a12140cb83c2813b57fca4885511a95026e04d891d0785026e17781eb00f657b41e083d101360ee41ed8386813701eca6883c2810757b4b6a83c080f7026c035807b002201143448045013629dc03d80af05460a441528197092608343468445010605ec0ec8189060606fa041c2c901060e2c5dd82ad064a0d4418581d480f7026c035804505de0f0c04e8495092601ea04dc29105920a8c1528045013605ec198831b064a108c156853681370a44152804501360f441a887410d12082a04dc29101360f04061837f03d60c8c1c340c38d12011204dc045013608ac11486890329026e1518291054a011404d82ad03b2108c344824d0a622e3204dc29105920a8c0228b87010b1a241264045826207b453b804481070e2c5e5401d80a600d4211895d00e9006604280f701ba041416f82e50106006402084930d22026c34682c505620b2416782ad01ca115c30384731b8a03b430b4019823a227407b80dd05ca020c2e7810505be030c16082d92ba6120400e833f0d1e0a5c30382cf05fe57f431a828d0ec2046c2b38018823b0b94041810505be0374433883b023a0b64ae996d9067d047606e82e50106041416f80f70d22026c34682c505620b3cb8980e581ca0cfa00ec0f701ba0b94041810505be1204162868d059e047419f83bb090a0a343b1801d05620b241568a1f0c4a372200ec6c505160074a48411d820a0b7c172823101ee037424096d90c0e086443782b10f76551c1664113acd25a8ca8240f9900e081a07bc0dd0d2203dc08282de81ef0b140428181045617cc07b833f08e60374172860706060ac431982d5113a0a34346883b01f103de04280f72ba60372082c68901b903e633f8763059d03de04182e481c709f4b2840d5815648948cd9233023e0c2c038827d18620a7491f40d1815658441ed8323103e3a7c8f987f706c25cd48f840c5809e02ac0b791ef24ba4d6ca5d83db264902ae001804f01a25fdc07180d501a20314043803b0006013c05584d3020203dc86d90a92106415c81f90d7024e54dc84b87f928e258ea07bc0ab01a2) (q (ReplayFast.packedGroup 6 0xe00192c914ee0002001c0090002000c012926303ba4894a5d816524b90096004800300d60b4412a839b06fa0284012805b0f8a075c385802f04522e2a017c00100124cacb7893270fd64c92012c00906fa108c5e8800904aa0e6c04b80e8803f342c3858d0c800302840004015817a00e49e880d28003007c0048015004a025493d928b053600e4b08830b04fa0db440e87e3101a10ac00084c300763e52012d1a7002b007c004839b012e0314038801500ea0a7404d807d001200940098005003e005403a9535001e131401796a7039d00be04d8009003e005403a829d012e0e6c06280712466489406a827d0fa5009604d8009003e005403a829d00f6025c1cd80c500e2000c035802f13461a3c012871d010648cc912926504fa109c61a409b8012007c00a8075053a01ec001806b005e0e6c06289a3012e58640a0868f0e3a00940419233244a499413e830b084e3612041c08326564cb42a19326810702f400181070fbe511ca7f80d126b901ee004801f002a01ec03a407da38e466c8dc837d04fa03a4619407b800a54d400782f1016901d60019301268a48fc1ed91d280e3000c0358357023e00968e3919b01a246e200ac009003e139c001842305a20e6c0628025002a20cc1ae9619171a2cfc114811f23710056004801f07360314168842309ce009433b8009003e0e6c00a809701d201a200ac00300d60e6c16889ff088a1f1400182d100d6005434384df1d3500961cd8311174a1d441ae870b0751007e004839b000a198c14882830142084401280710846517c1f983dd0e4e007c222831117960efc5f6407180064c0491f938f23a60b5408393912df21f7a012c0090736084400282830522198c2d4929b234e3e5493d8071061609fc012824d0f8a1a1c2768d8480e3043494d4037866e12d200ac01523a500be7508ebb1d3e391c75583db1d950026004803700e2013c0508661012e0b0c03a802f0cf60a7434484ff049a104c22292af07162e3203ac009006e01c403a804e80e3198415287470cf601c403ac0a10d125b0a038c7470cc20a9433d80052fee058c04b83e503623fdc03d854b2d862294038403780121ad435386b90d6e1abc04b82d6802b46e48e3812d23e9002600480bb0d220014004891d07ba29dc00a803d00ae5f143b28084802b1a2400280a10012247427f824d0d1a111400a8fe107a23bcc1ee8a77012e01cc03e825f010a003c031806100be027c03a857b0aea0cd42a6813f0b82020c01b40858e7e02d203ec4ff049a0f44779844500fa173c0a084b12eba00dc041838b1fd634fa03ec4a9096619ac12484350b090056002891d14ee028404b83830b8e159cae7868d0d1219acacc858500663bcc22284ff048e25442d78248801300243318015001601f434883d101424c4c9eb93510e824f52041d2b524ee4acc181928680fb1a2400a4073aa861dd4008c419016d002e00280150012198c929800f016a002c2a386912e39002e0048005002a494c00780b30cc602d4b3197e32fee058c050865f0b1e002c34493d32aca136c23685a70b5e1a447f394cd0cd21a3419b8253276a2e2c5ce81f517222e6403e8b9280170024002801524a6003c0598663016a598cbf197f702c60a9405084a9012e002c34884b5299a0cdcbc6868d0d1219ac195820907d60aec03993a700220334042842901060922042d20b1d364052005c015000a494c00780b50012198cb318691000a494c00780b501665f8cbfb8163054a028433184a9012e12d4a6683372f1a1a34344866b065608241f582bb0015020e2588d3e80e711bcab78fea801701dc9da800b1d36165c90340158012198c2548005009e005403d8073045a5022039d3e726b64e3cbfb8ff708ea014c0b191ef2592047c01a9409012e54bc03994070f921f1c3e686871036219c47e940b2c761174214932509c652ec0dc803280f75fdc7fb81630109005600280632fee06c432f80152a7e1554ab29552802b5fdc7fb8163002a1a3c3438071a59247bc9c79407023e290c3e487f305b500560b1807a8013001400481b1009e0a9400a8071287a122cad897db09de183431c867b00b615f2038c0152fee3fdc0b182a5012e020c0388085a59247bc9f382db023e1fd4235827481071a1c33d875900f6016c12f856d006a4b248f78f0724ba4f9c08f86c1017a014c23a82750f921f1c3da8867037650aa03dd409259247bc92e94050a86502a038c25f0ada3c14783896c802b5fdc7fb8163002a06c4002809700e256c4abe92f704bd01c6a04803500e2229403d91ef280e54bc9f3407ba59a4a6ca0792b880e3502499294072daa4f9a00ac0052fee1274a1e8063012e097c0b181b1002a15b42aa84f10c0a1acc0388af3151a41142f280b9066e1b042d1978d0db6157a038c0052fee12742378ff702c60a9433d87530d3622944658177264a4b248f7940724ba17cc583822f11450056031857127521aac35f82452aca184c37e80b88013025c00486ab0d7608f400a8070800f018c0034075896a017c0c982c7016d005600280a1054a575c929800f002a151c1a486912fc61a2425a8603047609ca038c097001208f405083dd1fc24c4c9a8869107a21a34779836527ad002604b825f001200bc9eb83dd26a23f7c05093130d2204b41e840558cee028a01bd2a91fb6) (ReplayFast.packedGroup 6 0x419483c90772daa41b201bc03706410156004839b02de015204bc09707ee02c204bc0e50162025c059800f07e9025e0028097024a048c8d54097812e141c26d81410175025e07280b1016e027c00780b50a0e028c25982eb01b61a2424f866d05ee025c0e9800681b702c405b95d681772d0c28385a7028212c45a0850b168902de058816f07360022058c16d0c2a141c26d927f16bd02760928123206902660c589ce80e704941e5404b81ca030c088865f07ca159c2e388d700b6012a038c5c70ace05ac18b8483047d019e06d80df0b0d00ee2448004803f03e4ae64015afc60a6405a400b8dda0e62002c0b7013a002c0028f2a8017002c53c801500e6007c01d80ab0d1a019c19d8e571ca6392c10484290ec62fba033c0710132002c6c186ed051655c4331809700ce02ec32940738016007c04e90fd1b06068c039872b0cc2025a039c01f013a002c87e8d8300e6068a00fc09d000a007a04ec067007602ac348803b000a005407d809d08523cfa04ec03b015603ec344800b000a3cfc79d810501ba3cd437f80eb088a3cbc08380b102b20272083c3fb1b2503ae0028f3f1e763cd437f8e351c6e030c150809107f603aa06ec03b0156001479f8f3d1c6e030c06e85cf1e7218942e087631bf6145c6d24105807602ac00286891e7603ec79f8e351c6e030c00a800b04ee09ec79780911e4604141fd8f350dfe03aa082c0051e7e3cf471b80c30076037479c8543013903ae01d80ab000a3cd432781410b860bf407540fb80761a34055401988e61032005c00b000a3ca2005c0190d12019c0028f3d00321a3405b801500e2002c0028f2f1e7e03ec147866d1e5604441b28f3881f700140058f2f0eba02dc0e6830d1c6e016c1268015003201c401d80fb0952198c330865f0cd23cac484847904f23cd417e8141184503ee01d80051e7e10a40e6830d049a0264088825f0c4a3ce404e83650ec617042a1817d1e5617ec6a48f2319aa095c2b9844711c60d9c07d40b78d2200660028f328017001400c8f33013207340028f3b0be6002c3488015049a0c3413f868d000a3cf479c8f3f0c4a1d8c68e86751ac9002e002800b0d223cb200fc06705aa3caa005c1cd05a209340058423000a3cec115827f0736019c16a8f2b054e182c00f40b1800a3cf40588107000a3ce43b180c30c4a2fbcb228b6c816319b43448015000a02dc0a69013202a044408280b10a5502de005866d016e12c433b8689002a019c16a85670222038c18b81a304be0f1cb2282ad105d04260888671062d041e0028f3e820b005422280b1851e0a847e487411f6d025e04c825e809703743a88908802b3cb4002c015012e1a447e98015012e1a4400280a11f4a002453b8f6501ee3df47dc815b017a0df41b681bd04fa012c05a80b3055205dc5278258812f0054017408194120f4200ac0a1012e00540828fab22de02c46c7846f2ba63ea4004808104723ed2082c09701423eba00ac0a1012e3ebc0508fad001229dc7b080f71ef213147d1815b06fa00ec0bc8014812f0b4404b810500060954004839b0d1a03a401d8445084627a404e4105801209fc0338a7701ee3d8c185800914ee0004346839b01ee3f2421282d1007611140388a7700021a3407b8fc91ec63dec72080971f8e150c7e183e50222159c2e3871d056619ac33685ed1b0903de004839b039503b61d295f081cb001400c40e38ace044c21a85410b661612028c56711ae286425b805081bb0d8c02d856704be04ec1c740d585421a1caf0855a81a3067c2f840cd80d6033408f812523fd03360db92da818b050474d40bb8942117a05cc1050f121e0c6b740b781561a2405b8071015612cc0538feb1b1e019a05bc0ab016e02ec25940b78172006405c80b7015612cc053821f018a404c80a969f1fe5031610f842917c6261c223837306de3cec05584b3013232fc334867304be16842ca40b781560f047ea84b31fae029c05b8fcc817302ac25980b9017702ac2e98066817300241cd83e2816f087cb4f40a780c6232cad897e3023251f204ecf85015602743488f7c813b0b440558f25014229dc004868d123a3de47ae8423088a0c2c3448f87049a17cc1158d3528ee350a04dc099069a1612041c46f00e901f63b1807480f71d8c2e0807480e3001416c403b9f2a002c7cd8f9f0d1a1a247d08f9d0ec600ec7cb85bd00e100ee0058f9b1f3e3e5417a803b0d1a3e843b186891f3a026431295d11f26087c3038c14807700ec2588f9480e33e5c7cf800b1f360bd403883e71f2501c627281d1291500ee7ca800b1f363e7c17a809900763e4c03d8fa10c4a1d8c34484b31f3a087c3038e1500e20a2203dc68d1f2900ee17a95b11f2a1a4425988cb2eba00ec0e9934080173c9c17a800b01463e643368110801701ec138807d07362124005407d80f609c41ee407b82aa02547cf8f8d00f605dc03e8f9106fa020c0b28f5f017a052c3fc947103e658447c788a51f15020e04a8f9106fa05547cf816f029e06843fc86991f1d01f60b48f9880f73e5417a80b7016629a4007947b05d60b1c20c96331f310046596818d002101d660584b117f501c62e78f988077172c7cd85d51f420bd42dd855d2aa602243028f9f0552042201cc4852fb500be00080432a6a00949a2829129a24e3a012c00114ee000c00080a7271d)))) (q (q (ReplayFast.packedGroup 6 0x65a034c02322de060a032c689004501560118195034e45bc050811a805f574c34480d0804b064c331823a803b07f40f54003803a0094862801d004a0574001935303c605949f3402580aa02ec032802f003a045c01281c9000e1bf40e9822b0b4e13dc25286f729010096012812f00ca03fc0e980ba80cb02a4012402f804a06c40e781cd0916076427790d5005e000c9ad8663052208d411986392d9501560f080431ce900a6131802c804b00a401290d4805300a4012812c805300740148025218900a602a80ab00d6007408b806501b607a4034804702a6018c110820d08da001c00b804f0052108c5c6406983d2083a032c02500aa02ac11890d880ab41bc012ca77003a06c401280050156087c95c4025a59202849929407090217cc017800904fe108c0ef88290291007600e8023805e04b200ec055015611d40118229003a015401180250156519c3e387b90f92206c01a90db281e58ec86c909705aa435c34390dd016e415a012d0d5015608a423a801d801209fc00e4023804a132402a80ab006a186473b8e7521b6503c01190d9040a019403490d715b2004c2698687044a035c0be89ed16b501a673a8e7700aa02ac035847508ae082406e849b13da2d72032d0db212e0ab402a80ab006a503c86c8e7500a6059c82b804f00ca5bc4bb890d70f8e0824a788012804b420c01292f303c605949924055831241bc001928b05225344964402b841601a42dc8bd1005620cc02a89fb24e502e605c854c81cb082c0be8b8c8187082c0be8c26814f159c22040678186019a042c0a701c9002e005808501c9035600580d4800f002c00380e48023004407241098212039208bc11701c908ee00584b501c900e601c80e4808b002c02240658016019211cc0c307c9026e04d80e48207030c08142378186190206bc00b01ad017602e80e4840b081407240e9818603a2119c0c3065d08b63b780e48457030c15c422380162d9a107c0e50186083a00bc01701c9088627a80e4843f1a84072421580165d6c07242118aba0392106c54701c9082e005838a84131e64072415f82be039202cc00b00b100a6005802883af002c0eb420780165332101c00b0e1907f64c380e483f7030c18e412f825e03920fcc00b0d2907d611080e483e7030c1a641f1818656ca0f7ca6901c907b67ec80e483d7002c40c41e780163752077c00b01dd043e08780e483cb5f6c07241e1ac6a03920eed7e301c9062e0c580e483b7542c07241d9ab6203920eac00b2eba03920e8d43d01c9073eb9180e4839b53a407241cb80165c720e4c00b1fce03920e3d6e701c90716aa980e4837f002cb2241bd81860b4a0ddc0c3058506e60618298836f002c922406180c2039202fc05f01c906ce005923c835f002c9d541ad80164e6a0d5c00b2541069e005929c834b002c34d41a380164ec20d0c00b2731067600592468337002c736419780164e9a0cac00b253d064e061825e8323002c8ec418f8016476a0c6c00b273d0626005929a830f002c1634185801649220c1c00b24810606005905282ff002c21f417d801611120bdc00b088d05e600582a682e7002c9c2416f80164e1a0b4c00b23a10586005934282bb002c9c0415b8016092a0acc00b04a1015e02b80e482a7002c1264151801641fa0a7c00b2605053600593068297002c8da414780164bfa0a1c00b24e900b6061802c816702cc07240b5816a039209fc00b215d04f600590908277002c8594131801640e2096c00b215104ae00590688253002c8554127801642c2031c06301c9048659f8be300de2e3208ec2312a925b6204cc0e50132140a08dc00b07124a9208cd5a72db243ca089c00b088a0d542954111843e0392086c0e5001601346ea800503164a8c09285c3168e01d454e8293180d041e072800b020d005607280c30029041e20289b309690416072800b0692017c25a406d81ca018403640fb801617d486640f980160cdc44a409d81ca002c2c0809d0b2d03ae0618624813b261cb104073813a01cc83840c581ca2aa405a405580aa1e143bf878b1c01015602a87830f1238ca02acdfd0ef637fa026c0c3282a438c53b80eb279a49a496b804d120a4d9c074837d00aa050431b8b3c80ab0394a4e805700aa079c2a3404d81ca002ca0a90e3018a015402640c58016505487192d714ee47ec9ce8005049a0cf406240eba1c62474a0a409181860a8404840df81860a2c048865281bb039408884a52f59036e25180d181ca030cad897db2aa6232c0e987428067030c2e38567006502a605480e4816f1d8c2e0973680171a44005408981ca13d40444087a1f643d405b90e6801b0ce420f400b85a200bc0c380e505a200bc006906f20ae436c02d80870016435c2e087630a861a2cb9b903f110e223409e87f3115e425cb9a95c5009e1814bed84a301ca15741e990d48017030c3bb82d1005e003400584f121aa159c2e2803280171a2c06180e501ba06343bb82d1005e00340d883e5165a044416a800b20de11dc2e180870ace39dc06d834d0cda034411385912e4a13ca06ec0e505a200bc465800d801a039206dc0e505e2554a067c35709b102ee46580e4816f434487c907b09ca181c5318e0680ab039404381aa806f030c07280b70d1a002407b8055073605bc348844501d2027c034800f006d02de06794ba8163) (q (ReplayFast.packedGroup 6 0x6ec0388067167901c61ca8a3b2c65017e2b385c711ae08ac73180aa809f006401380390b8e05ac4238483017900e6001802320de013c4d3803902d6007200ac083002a000c011906f009e269c07a401580ea159c2e3822b11ae031400a805f06720d041a2834909f613e408a815f06b2040c99881cb00e20cb4065802d0e9a05ac0789504818b01d42b385c711ae08ac05e9505062e05ac33184a51cde397c1be8e68817b08ac2b385c70b621ca43a882b280a3016c252401580ea159c2e388d700a202f4a8283172e8205ac03180f101c2005205ec07501060dec05e85830906159c2e388d7045604242528301074239ba05ec5670b8e235c04d4051866601d42b385c711ae08ac32f805102d602ae252809a80e309ac0c34067826e08ac2e38567031604e419b807100c60714033826b047501c6ae786890275009e2b3801900ae01fc01785c70316573c0ee88d70076040c038803f015604b40338027037101c611585c702d6120c03882b2815700bc11595cf0076016c2b385c711ae015c0ee80b3031600fc045806d15ca081c0ed826b01be0ddc01684b90815020e02d8075010605ac115817d03ae129a041c17d0b921e9c423407580ea43b203fc0ab20dd01d60b8968d00321e6c03b90bb20e6049400ec423003901ce1b88138803b2cc400e8b5a80b30cdc19a8186805f015c05a40198032437a014c057007e00a405a40198032434c01784b31cf61a24346804d038e04ec87290e7002201a405980b500fe026c05e84a90ace4214046805d21c217ccb6f860f0c7a1d8c6b24019a1a600bc259812900ae00ec08090c7009a1a3487290e70022016484c823b00320cdc85c82530eba03e42c04059a1a600bc2598101009a00ec863805721ca181c346801121ce031416a813521c100be86985c721c2174c075802f21ca439c3b185bb00ea0164039813716990166872876300ae02cc05a81770552296c455888b0b3e138c0ec808302220162041c68921a50166863804d057e016203ad0e721ca1d8c2dd808321a500be86985d321ce171c87090e50ec603ac2dd8e791cf600bc8638075096204fa03ac47500e904fe02b803f016602d404ec08f11aa0012017c083005d01fe8698e791cf6416403f85730ba6171c838819321ce438425290e50a86410203fd0d30d1204f402680691cf60344346801100fe439c04e857703e504f601d80d080d701ac251413b80d6127a09cc06b028901260358048826f01ac0a0413180d60562046c06b02a500160468004811f023c002408b81160012049c093000904b609b800482370904002411789260012086c1390009040624a8004807b00f4002403f807e0012020c0410009015e02b8004810f021c0d240e38b8e038a028c5c700a103b60ab8374802f1be400b4011802203aa062c6430189037e1c6800281bb01a4af540db80d2519201cc5070071034e10d8002819f000c08040c9afe6000a063c2190049023602b808c811f015c047408b80ae022a05fc1ed000502de001903e8113000c000406984620092032c36f02f500e6001806b019d0096022808903ca008c258848700d212a401c81c500c60094346866b0cc20cdc998825301f20192044c069095201140e28063043a0092034c039011201140e282a9017601ac011805d0c0a4efc03480b70c3612040a980bf0be608bc6a58d630c661184258889d1aae356441d85130d02063205fc0230d1a022401c814f008a02ec02e80b70c36079c37f80d1017e170c0a140bf804612c4302803901d902de02280bb0072017402281c5043a181401c82a9017605dc031802303ba01ac34480250d1a03440d1804d0192079c23784b1021a06bc3b185bd14de1a12034c03900461a34387405d80c601a201cc023008a00e410a95d301121a2402e879a811301140118089008a02dc05f80a10f3502fe03181dd038a074405e934103e607c400382070cda19a435240bd8176074403181d30ad611b40038017060d02de01180450d12024625880d0810305f406c406988da074c0f840658f6616040f34055890211fca0a404580d6019403480a100aa011200dc01b017e0832008c237002101a63cd805580461a24011806b00aa29dc093806903ce1c0423a819b00b604ec08886072daa05440c080df012204f404080e905fe0df409f8de10096127a02ac02300aa02dc3448190816f01540988169031e5b54050814a80b3181c70a405580aa031c01180370f35015602a80d300b2069c0d5804b0045016602a80b701a6036c05e802300a611d4035811f02ae0164ae7804b063e008a02cc023027e06b48b781af014201640a687e10616002206dc1b70046012c0c140d380aa01ac28380d3004606dc18f95ce81a702dc02a80db01ba02f409184c50a0e031c01a80230842034c0aa80810a5e06aa06ec0b702461f943e6827481b7131402980351b461f943e694f0816f0154035802302de05ccae7831f02e6008c02a804b02dd015602a8701001203dc05081b302c24f1c0a340698d1a008a02acc4d0046015434681e680ab01a402a813b00aa0bfc093406980aa01a43cd802309221ddc23a858f0b9e03ac09585c11c1604ea034c12900ab014c23a8c4d00aa515c3e487f32a6e01a423a805328ae1f243f99537033a54bc0c240698046163c03481a109221a4c0f380eb2c0e) (ReplayFast.packedGroup 6 0x945fc86890eee524cb518bfb2b3e1df4bca8d3e8057001c3bb85d901d600a633b804a804f001c01a801f00061ddc02880270bb200fc33b802b00522f92015c0070eee1764001802b009200c42c0403f800e4e5c96e85bd25a500a63bb820b00cd009e00380030eee05c4013804d005e00fc01880290182014c02b80b30eee004407f85a30cee1602029c05703ba00bc02d8179030e081c11c834b011657840854027800e000c3bb80250226009a028c035003e000c028805300c6009c00c80250852000c23f851880c71ddc0088777000600c402b80b3007e19dc2c0805d8b460172018c03f00b61bd40188101027d017602b81dd005e12c40c9808f04ce081a029c0510056001c3bb85d90bb6012c15b949308060fa419c80a5041900a602b803f005200b410b823a80a30074026c0070c2a001c26d8b5b16be03bc21497328097012c5f78bed0ef62f92025c04b18361e24605404b8efa1e0c6044049800e007430a804596da2d6c3be8b6a806b001c3bb8003003e0044038837302fa0f7c0df8647006a00dc30a4035800e1ddc00f800300ca05f41ef807106e60dc400881630016165c019c069040100c6129837906ee022a015c77701d50016086803f00090086036805b0dea195cb3b837700be00ec0ad401f800600845da802b174a1df43c1878117662eac5d881990f4212c400f402b80422ed4001877700e201941b88373003e2ec43bf84b1175500863bb8010803f2cdc5c28ba700de024a001c0070003000c00090d4803b001c0b6401786760d1c0bd401587c205f2009c39b004a0194038837307ae0f7c59a8b4916762d2c034822910b1001e0038012801700fc045400781121a3434480f7002a001c02b813d0166002c00f8032800f0054044891d01ee03a4344868d01420024012808d2f2a05f4003813b009a103c69c8d3f084a2bda003c015123a03dc53b80a10012018c0e881c50176001c10a81dd001601640e9805d04720c840f9866d00390056044891d01ee03a4346801114ee016c38e85cf2ba600e402280890d120284bca808d01ee1a34004817d0016003ca3d809f0cee00ac05c91b3012a4bac0d492948027004c00a807f0b9e00e200ac01300ae005400b868d005e04f405981dd003e00cc01084b100471d6c0068005012601044404021802e006400a868d002604f402b80b3003e00cc0ee80210eb60034129850e8043004c00b84b3002a04f402b80b3003e1a340198111010e004421a80210aee083410185808043005c3468013002a04f402b80b3003e00cc07f800a803f1bec9d780a7013212dc04d4017802601fa00ac0130d1201fa009c0150d121a1c86e80b700b6005c009820921ae41bc06b811f01da415a00bc0150d12005c86280b700621a1c86e8023024641bc067801e802f005400b85bb025e138c344868721ba436c01181c501760aa40bb85a721ae1d8c2cf888d115e5bec34290970c0a03fc10881d2802f005409786891cee000c054806303ba02ec0e281d3032603fc0f985ed0cd219b40e482070b1216140ff8217097201240164015802a005c86c8021024e019c34690f90852574c259801908de04942e183a317ca043c03940218b9e024200bc0170042019c3468069002a018c0e281dd0022574c08281c900b2081c10680f90272014406480e4802f005433182d50042019c346806900c6071405d81dd2ba60174006875b0032005c03e8125018500860d28015006a008411080068043074402d85d1004208ac001804b0092083a025c1930ad215ac0e8805b01aa194a01ac06b01a1005601a8045017a1a34033805321a203ec866848100f240f403d804b002901ee86790d101d601ec8654079808a10a4867811f00f21f3c41582e3055a425416a90cb01da4152029c0670d1a11d402980ad21f243dc21480c5208e515c3e388672ada138c01980eb00f643c2062c0c500322b6400a90f0818b43dc34690f90b9e012c06980eb21e205f434e40ad88ea019c34680dd01b643ec3e387cd0852219c47e8883015a412483080c50096034c87990c10b825c02062c019023200560648014815b1a3487d8067023e03140568018818b1a3487d804b21e603b483040bda1b6436406e90c481631a24017805904a502ae1b98070813b2d345a487791695013623f84810099020e23a847f257501f6109813080c3018402b955b13660da4098407586f204e2038c1fd02f501960fe806480cf019c836847520e61a2483c906d004a41dc05880c7023a419c2f7866305165e6c32940678d12009c83a9077090241e403384850d1a03acb03907a80cf41e483b8481004e41d400c868d01d641ec2de807c804f01c401a868900ce02ec03181d50476001c2d7868d20f603e4013907280e30b548394067a0ee41e406e906c80bf01b40984051973a2cd45c680cd0f021df45cc84031735013e096811b011500ee02b802f022e010404e80b28073045c25940278ace171c46b877701c607cc2c0401d82fe0e4c0cf40158032005401c807e802b009c0b8968d002a006404b801d009e00ec01f8057037a04fc64b8471045900ee01d8101219243ac0888c9f0c0e43b2027c057016600bc71e82710721007600c802720e604940b8968d0f36007485d40278032159c01380390b8e08ac46b804f00a2005401380190072013c02f81252a0a))) (q (ReplayFast.packedGroup 5 0x4a011c77700e1006630085fd00460062014c7770e22007a011c7770022005403689a10476015c02f836f01b1006600282770bfa1ddc00c823b1356089c011802786ce01c2011c7770022007e00a80d8803307bc1a5805b0dfa17843348192802b001413b80150032007c03680230ce6041a011c01d0eee007c19b871901f2000c0368349000a004413b8015293a0104023802505f2176c258803e803f0074002801904ee005433980610475007634480028033001c002827700060054a4e8019003a1e6a00cc007038607d4a4e805b00ce399402b802f008200ec059802d003207ec6c1804f012e560a00ec007000a09dc3bb8429002a5274089801f0c2a00746c1401f802a19ccada401d87aa0f3c5ad40178256419c13c9064802b001c00a801703f2001200ac007000a005c0dd82770eee51ec0518009001e0054182839b016a21441cf401781ee005a00dc05703ba02cc08b802f0d1255bc0114017800e005c001908721da01dc3448229011a07040da4017800e1e6a002c01f0cee00d400240138b2e01a48754005800a1ddc01380130aa6004402540138eee004406c4005803a009c00f80030eee001405f956f2936004c07380f30d1219b41488227032604142b084bb0a09004e001800509661ddc013956f01d6007400d801f054a19dc0be804301b2155c2a480fc800b009c00f8777002602ac00b80050aae00a2002c01d0006009c002802500261ddc0558050802f1ddc00b40138eee004c00bc0eb000655bc0134013803e19dc0018027003a001400f805b0eee165406c81fd02fa03e400b80650266004c2cb4005822e001200ec01d0eee03ac018803d003e00ac152802700061ddc06c80f900e201941b885970092011414380328093045c0494045807a00c4001877701b201942cb807106e200ac013801f004a5e542488595002701bc0098b4c8067001c1118033005d00c601e801f00561ddc0558049006201340224051804200fa026c007054a05b2024c007003e00ac1528614807f0484214806680631ddc075801d800e00f400f802b054a009c00187770b96007430a803116c601c41b98462807b19dc00f402b803e19dc0038003006e001c015877702fa009c3de817501d600c600185cb0b9900ae003877702fa00ac3de8175008900ae3bb817d000600c416580210006009c0158025003e1a2400486750e0e028421280e92f2a0daa018c777010100ae01e8117011d009e00f8035004e19dc0038003005600dc3bb80110052010c0c5803f01b201d406c802500061ddc2588021006210a4090403f8006015c02e80b28063000c258808501061ddc1d380030042) (q (ReplayFast.packedGroup 4 0x1a34002800b03ce108c0028007001243ba005c00725921a3400392e3000b1ddc001800b000a015c01781dd040e003405880490aae00e2006c005005e002c00940058eee000c0088015001a009400c8007004a000c0028015001a002c13b800f0036005c21487770022012c2e5868900aa25e200dc00728f6010c01b400f804a1ddc0018011002a0034007801980ca02ac0578596801f001c01287770006004400a800d01b2012c2ec85530d12155c046979502422e6c3be8b9c801703dc0038003000a005400682770eee198c07f80110cf61a24288800b004a0234bca800f0b2d002e003800d002a001413b80030cc619ec07f86890a221ddc0088057003602cc1d385a30b02002c0b686150c8d002e038806506e2002a007c7770006004400a80ab1532012c2a9956e801b00340028277002a1ddc007801101b201c403285f6802700543bb801100b201c406c400f801a001413b80030eee00840ff8689044d003600180150eee00440098019001e02cc06c804b074e192c36d85cb001a00a200cc019000a09dc01180130eee070c0089569003d008e0098777002200543df80d8802700643bb801300ca1ddc0028277004e2432009c7770022005402081f70026008c1b983710b2e19342ca806f0139004e003800504ee52740118373002a) (ReplayFast.packedGroup 1 0xc0008005000e01da002c005000e50a2000c01d000e0014012800321de0024050839b02fa0002001c68d00050006000808d2f2a2e32000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37430 : (runProg 6 (evenMask 217) (s37430,get4 s37430 0) p37430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h77 h80 h98 h103 h118 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R Z6863 u46 46),(R u1 Z3 1)⟩,⟨Z932,Z4336,(R Z7278 u46 46),Z932⟩,⟨(R u27 Z1566 27),(R (R Z4882 u8 8) u72 72),(R (R Z7801 u40 40) u119 119),(R u27 Z1566 27)⟩,⟨(R u118 Z2585 118),Z5752,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z177,Z3724,(R Z6950 u6 6),Z177⟩,⟨Z1122,Z4510,(R (R Z7409 u80 80) u119 119),Z1122⟩,⟨(R u34 Z1834 34),Z5100,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z6084 u6 6),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z511,(R (R Z4002 u8 8) u72 72),Z7039,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4656,(R Z7504 u40 40),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2220,Z5296,Z2220,Z2220⟩,⟨Z3073,Z6598,Z3073,Z3073⟩⟩,⟨⟨Z733,Z4156,(R Z7148 u40 40),Z733⟩,⟨Z1461,(R (R Z4782 u8 8) u72 72),(R Z7652 u40 40),Z1461⟩,⟨Z2371,Z5428,Z2371,Z2371⟩,⟨Z3271,(R (R Z6771 u40 40) u77 77),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R Z6889 u6 6),(R u65 Z28 65)⟩,⟨Z985,Z4384,(R Z7308 u77 77),Z985⟩,⟨Z1616,Z4922,(R (R Z7835 u46 46) u119 119),Z1616⟩,⟨Z2651,Z5818,Z2651,Z2651⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3795,(R (R Z6969 u6 6) u119 119),(R (R Z296 u72 72) u102 102)⟩,⟨(R u118 Z1139 118),Z4546,(R Z7429 u80 80),(R u118 Z1139 118)⟩,⟨Z1869,Z5135,Z1869,Z1869⟩,⟨(R u57 Z2924 57),(R (R Z6262 u40 40) u77 77),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z578,(R (R Z4038 u8 8) u72 72),(R Z7070 u80 80),Z578⟩,⟨Z1354,Z4706,(R Z7537 u119 119),Z1354⟩,⟨Z2237,Z5328,Z2237,Z2237⟩,⟨(R u121 Z3132 121),(R Z6713 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z783,Z4202,(R Z7190 u80 80),Z783⟩,⟨Z1503,(R (R Z4800 u8 8) u72 72),Z7672,Z1503⟩,⟨Z2411,Z5481,Z2411,Z2411⟩,⟨Z3302,(R Z6792 u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z6910 u6 6),(R u65 Z64 65)⟩,⟨Z1029,Z4428,(R Z7336 u77 77),Z1029⟩,⟨Z1654,Z5015,Z1654,Z1654⟩,⟨(R u120 Z2678 120),Z5978,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R (R Z6990 u6 6) u119 119),(R u65 Z441 65)⟩,⟨Z1186,Z4582,(R Z7457 u80 80),Z1186⟩,⟨Z2112,Z5173,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R Z6394 u119 119),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z613 u80 80),Z4076,Z7090,(R Z613 u80 80)⟩,⟨(R u91 Z1385 91),(R (R Z4741 u8 8) u72 72),(R Z7562 u119 119),(R u91 Z1385 91)⟩,⟨Z2257,Z5366,Z2257,Z2257⟩,⟨Z3187,Z6731,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z859 65),Z4256,(R Z7213 u119 119),(R u65 Z859 65)⟩,⟨Z1519,(R (R Z4819 u8 8) u72 72),(R Z7707 u40 40),Z1519⟩,⟨Z2445,Z5544,Z2445,Z2445⟩,⟨Z3337,(R Z6812 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R (R Z6930 u6 6) u77 77) u119 119),(R u65 Z126 65)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4464,(R (R Z7373 u40 40) u77 77),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1799,Z5076,Z1799,Z1799⟩,⟨(R u118 (R u101 Z2734 101) 118),(R (R Z6040 u6 6) u77 77),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z492,Z3887,(R Z7017 u6 6),Z492⟩,⟨(R (R Z1225 u8 8) u56 56),Z4618,(R (R (R Z7477 u46 46) u80 80) u119 119),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2169 u98 98),Z5214,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2977 121),Z6476,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4114,Z7113,(R (R Z697 u6 6) u46 46)⟩,⟨(R u27 Z1402 27),(R (R Z4760 u8 8) u72 72),(R (R Z7610 u40 40) u119 119),(R u27 Z1402 27)⟩,⟨Z2273,Z5403,Z2273,Z2273⟩,⟨Z3211,Z6750,Z3211,Z3211⟩⟩,⟨⟨Z907,Z4290,(R Z7240 u40 40),Z907⟩,⟨Z1542,(R (R Z4848 u8 8) u72 72),Z7729,Z1542⟩,⟨Z2488,Z5667,Z2488,Z2488⟩,⟨Z3413,Z6834,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R Z6870 u46 46),(R u1 Z10 1)⟩,⟨Z936,Z4346,Z7283,Z936⟩,⟨(R u91 Z1580 91),(R (R Z4887 u8 8) u72 72),(R (R (R Z7806 u40 40) u46 46) u119 119),(R u91 Z1580 91)⟩,⟨Z2616,Z5767,Z2616,Z2616⟩⟩,⟨⟨Z187,Z3753,(R Z6954 u6 6),Z187⟩,⟨Z1127,Z4518,(R Z7414 u80 80),Z1127⟩,⟨Z1851,Z5113,Z1851,Z1851⟩,⟨(R u120 (R u118 Z2897 118) 120),(R (R Z6096 u6 6) u119 119),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4010 u8 8) u72 72),(R Z7045 u40 40),(R u27 Z531 27)⟩,⟨Z1307,Z4668,Z7508,Z1307⟩,⟨Z2224,Z5314,Z2224,Z2224⟩,⟨Z3077,(R Z6610 u40 40),Z3077,Z3077⟩⟩,⟨⟨Z749,Z4164,(R Z7156 u119 119),Z749⟩,⟨Z1473,(R (R Z4786 u8 8) u72 72),(R Z7658 u119 119),Z1473⟩,⟨(R Z2379 u102 102),Z5443,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3280,(R (R Z6777 u77 77) u119 119),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z6894 u6 6),(R u65 Z32 65)⟩,⟨Z1001,Z4394,(R Z7316 u77 77),Z1001⟩,⟨Z1626,Z4947,(R (R Z7842 u46 46) u119 119),Z1626⟩,⟨Z2661,Z5852,Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3821,(R (R Z6974 u6 6) u40 40),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1148,Z4554,(R Z7435 u80 80),Z1148⟩,⟨(R u101 Z1901 101),Z5145,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R Z6306 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z588,(R (R Z4046 u8 8) u72 72),(R Z7075 u80 80),Z588⟩,⟨Z1358,Z4726,(R Z7542 u40 40),Z1358⟩,⟨Z2241,Z5333,Z2241,Z2241⟩,⟨(R u121 Z3142 121),(R Z6717 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z790,Z4216,(R Z7195 u80 80),Z790⟩,⟨Z1507,(R (R Z4804 u8 8) u72 72),(R Z7677 u46 46),Z1507⟩,⟨Z2418,Z5496,Z2418,Z2418⟩,⟨Z3306,Z6797,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3596,(R (R Z6915 u6 6) u119 119),(R Z87 u98 98)⟩,⟨Z1036,Z4436,(R (R Z7341 u77 77) u119 119),Z1036⟩,⟨(R Z1658 u80 80),Z5026,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2683,(R Z6000 u40 40),Z2683,Z2683⟩⟩,⟨⟨Z471,Z3866,(R (R Z7003 u6 6) u46 46),Z471⟩,⟨(R Z1197 u119 119),Z4590,(R (R (R Z7462 u40 40) u46 46) u80 80),(R Z1197 u119 119)⟩,⟨(R Z2140 u46 46),Z5180,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u57 Z2949 57),Z6414,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4084,Z7095,Z621⟩,⟨(R u91 Z1390 91),(R (R Z4748 u8 8) u72 72),(R Z7572 u46 46),(R u91 Z1390 91)⟩,⟨Z2261,Z5372,Z2261,Z2261⟩,⟨Z3194,Z6735,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z875 65),Z4264,(R Z7221 u46 46),(R u65 Z875 65)⟩,⟨Z1527,(R (R Z4826 u8 8) u72 72),(R Z7712 u46 46),Z1527⟩,⟨Z2464,Z5550,Z2464,Z2464⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R (R Z6934 u6 6) u80 80),Z139⟩,⟨Z1073,Z4474,(R Z7379 u77 77),Z1073⟩,⟨(R Z1813 u103 103),Z5082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u118 Z2780 118) 120),(R Z6050 u6 6),(R u120 (R u118 Z2780 118) 120),(R u120 (R u118 Z2780 118) 120)⟩⟩,⟨⟨Z498,(R (R Z3978 u8 8) u72 72),(R (R Z7022 u6 6) u46 46),Z498⟩,⟨Z1229,Z4626,(R Z7485 u80 80),Z1229⟩,⟨Z2193,Z5223,Z2193,Z2193⟩,⟨(R u121 Z2981 121),(R Z6502 u40 40),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z717,Z4122,Z7119,Z717⟩,⟨(R u91 Z1422 91),(R (R Z4765 u8 8) u72 72),(R Z7616 u119 119),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z5410,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3234,Z6755,Z3234,Z3234⟩⟩,⟨⟨Z911,Z4306,(R Z7259 u46 46),Z911⟩,⟨Z1546,(R (R Z4854 u8 8) u72 72),(R Z7771 u40 40),Z1546⟩,⟨(R u121 Z2525 121),Z5710,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3432,(R Z6848 u40 40),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z6879 u119 119),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z4362,(R (R Z7295 u77 77) u80 80),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),(R (R Z4893 u8 8) u72 72),(R (R Z7817 u40 40) u119 119),(R u91 Z1590 91)⟩,⟨(R Z2641 u119 119),Z5780,(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨Z191,Z3757,(R Z6959 u6 6),Z191⟩,⟨(R u118 Z1131 118),Z4526,(R Z7419 u80 80),(R u118 Z1131 118)⟩,⟨Z1861,Z5120,Z1861,Z1861⟩,⟨(R u120 (R u118 Z2901 118) 120),Z6118,(R u120 (R u118 Z2901 118) 120),(R u120 (R u118 Z2901 118) 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4018 u8 8) u72 72),(R Z7054 u77 77),(R u91 Z548 91)⟩,⟨Z1331,Z4684,(R Z7514 u40 40),Z1331⟩,⟨Z2228,Z5318,Z2228,Z2228⟩,⟨Z3100,(R Z6646 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4178,(R Z7165 u119 119),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1494 u77 77),(R (R Z4790 u8 8) u72 72),(R Z7662 u40 40),(R Z1494 u77 77)⟩,⟨Z2388,Z5457,Z2388,Z2388⟩,⟨Z3293,(R Z6782 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R (R Z6899 u6 6) u119 119),(R u1 Z37 1)⟩,⟨Z1008,Z4404,(R Z7323 u77 77),Z1008⟩,⟨Z1634,Z4953,Z1634,Z1634⟩,⟨(R Z2668 u56 56),Z5862,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z343,Z3825,(R Z6978 u6 6),Z343⟩,⟨Z1158,Z4562,(R Z7439 u80 80),Z1158⟩,⟨(R u120 Z2054 120),Z5154,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2936 121),(R Z6334 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,Z4060,(R Z7081 u80 80),Z593⟩,⟨(R u27 Z1377 27),(R (R Z4733 u8 8) u72 72),Z7548,(R u27 Z1377 27)⟩,⟨Z2249,Z5338,Z2249,Z2249⟩,⟨(R u121 Z3150 121),(R Z6722 u6 6),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4228,(R (R Z7200 u80 80) u119 119),(R Z799 u8 8)⟩,⟨Z1511,(R (R Z4810 u8 8) u72 72),(R Z7683 u119 119),Z1511⟩,⟨(R Z2429 u103 103),Z5512,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u120 Z3310 120),Z6801,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z6919 u6 6) u77 77),(R u1 Z91 1)⟩,⟨Z1040,Z4444,(R Z7348 u77 77),Z1040⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5057,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2687,(R Z6022 u119 119),Z2687,Z2687⟩⟩,⟨⟨Z480,Z3875,(R Z7008 u6 6),Z480⟩,⟨Z1201,Z4598,(R (R Z7467 u40 40) u80 80),Z1201⟩,⟨Z2155,Z5191,Z2155,Z2155⟩,⟨(R u57 Z2953 57),(R Z6442 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4094,(R Z7101 u46 46),(R (R Z643 u5 5) u45 45)⟩,⟨Z1394,(R (R Z4752 u8 8) u72 72),(R Z7582 u46 46),Z1394⟩,⟨Z2265,Z5380,Z2265,Z2265⟩,⟨(R u118 Z3198 118),(R Z6740 u40 40),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z887,Z4272,Z7229,Z887⟩,⟨Z1533,(R (R Z4838 u8 8) u72 72),Z7717,Z1533⟩,⟨Z2473,Z5578,Z2473,Z2473⟩,⟨Z3359,Z6822,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R (R Z6939 u6 6) u80 80),(R Z162 u8 8)⟩,⟨Z1092,Z4484,(R (R Z7390 u77 77) u119 119),Z1092⟩,⟨(R u34 Z1820 34),Z5089,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 Z2788 118),(R Z6066 u6 6),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z503,(R (R Z3986 u8 8) u72 72),(R Z7027 u6 6),Z503⟩,⟨(R u120 Z1236 120),Z4640,Z7492,(R u120 Z1236 120)⟩,⟨Z2201,Z5245,Z2201,Z2201⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6526 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4134,Z7124,(R (R Z721 u77 77) u80 80)⟩,⟨(R u91 Z1426 91),(R (R Z4769 u8 8) u72 72),(R Z7628 u119 119),(R u91 Z1426 91)⟩,⟨(R Z2325 u77 77),Z5418,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3260,Z6759,Z3260,Z3260⟩⟩,⟨⟨Z921,Z4316,(R Z7267 u40 40),Z921⟩,⟨Z1552,(R (R Z4859 u8 8) u72 72),Z7778,Z1552⟩,⟨(R u34 Z2544 34),Z5725,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3441,Z6852,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R (R Z6885 u6 6) u77 77),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),Z4374,(R (R (R Z7301 u46 46) u77 77) u80 80),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),(R (R Z4902 u8 8) u72 72),(R Z7822 u46 46),(R u91 Z1597 91)⟩,⟨(R Z2646 u119 119),Z5787,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3784,(R Z6964 u6 6),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1135,Z4534,(R Z7425 u80 80),Z1135⟩,⟨(R Z1865 u98 98),Z5129,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2905 120),Z6154,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4026 u8 8) u72 72),(R Z7064 u77 77),(R u91 Z557 91)⟩,⟨Z1350,Z4692,(R Z7531 u40 40),Z1350⟩,⟨Z2233,Z5324,Z2233,Z2233⟩,⟨Z3105,Z6688,Z3105,Z3105⟩⟩,⟨⟨(R Z776 u77 77),Z4186,(R Z7174 u77 77),(R Z776 u77 77)⟩,⟨(R Z1499 u77 77),(R (R Z4796 u8 8) u72 72),(R Z7667 u46 46),(R Z1499 u77 77)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5470,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u120 Z3298 120),(R (R Z6787 u46 46) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3572,(R Z6905 u6 6),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1014,Z4416,(R (R Z7330 u77 77) u119 119),Z1014⟩,⟨Z1645,Z4964,Z1645,Z1645⟩,⟨(R u120 Z2674 120),Z5958,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R Z6985 u6 6),(R Z352 u103 103)⟩,⟨Z1175,Z4570,(R (R Z7453 u40 40) u80 80),Z1175⟩,⟨(R u121 Z2100 121),Z5163,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),Z6366,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z606,Z4068,Z7086,Z606⟩,⟨(R u91 Z1381 91),(R (R Z4737 u8 8) u72 72),(R (R Z7555 u46 46) u119 119),(R u91 Z1381 91)⟩,⟨Z2253,Z5353,Z2253,Z2253⟩,⟨(R Z3181 u46 46),(R Z6726 u6 6),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z803 u8 8),Z4244,(R Z7207 u40 40),(R Z803 u8 8)⟩,⟨Z1515,(R (R Z4814 u8 8) u72 72),Z7700,Z1515⟩,⟨(R Z2434 u103 103),Z5532,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3323,Z6806,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z6925 u6 6) u77 77),(R u65 Z116 65)⟩,⟨(R Z1063 u5 5),Z4452,(R Z7366 u77 77),(R Z1063 u5 5)⟩,⟨Z1773,Z5066,Z1773,Z1773⟩,⟨(R u120 Z2692 120),(R Z6030 u6 6),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z485,Z3881,(R (R Z7012 u6 6) u40 40),Z485⟩,⟨Z1212,Z4610,(R (R Z7472 u80 80) u119 119),Z1212⟩,⟨(R Z2164 u98 98),Z5209,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2973 121),Z6458,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z674,Z4102,Z7109,Z674⟩,⟨(R u27 Z1398 27),(R (R Z4756 u8 8) u72 72),(R Z7605 u40 40),(R u27 Z1398 27)⟩,⟨Z2269,Z5397,Z2269,Z2269⟩,⟨(R u118 Z3202 118),(R Z6746 u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z901,Z4280,Z7234,Z901⟩,⟨Z1538,(R (R Z4843 u8 8) u72 72),(R Z7722 u46 46),Z1538⟩,⟨(R Z2484 u80 80),Z5607,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3386,Z6828,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3715,(R (R (R Z6944 u6 6) u80 80) u119 119),(R Z166 u8 8)⟩,⟨Z1096,Z4502,(R Z7402 u80 80),Z1096⟩,⟨Z1827,Z5093,Z1827,Z1827⟩,⟨(R u118 Z2797 118),(R Z6074 u6 6),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z507,(R (R Z3994 u8 8) u72 72),(R Z7033 u6 6),Z507⟩,⟨(R Z1248 u72 72),Z4648,(R Z7499 u119 119),(R Z1248 u72 72)⟩,⟨Z2209,Z5274,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6572 u40 40),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z725,Z4146,Z7138,Z725⟩,⟨(R u91 Z1430 91),(R (R Z4774 u8 8) u72 72),Z7636,(R u91 Z1430 91)⟩,⟨Z2362,Z5422,Z2362,Z2362⟩,⟨Z3265,(R Z6765 u77 77),Z3265,Z3265⟩⟩,⟨⟨Z927,Z4326,(R Z7272 u46 46),Z927⟩,⟨(R u27 Z1559 27),(R (R Z4866 u8 8) u72 72),(R Z7792 u119 119),(R u27 Z1559 27)⟩,⟨(R u118 Z2574 118),Z5736,(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3447,(R Z6858 u40 40),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z6864,(R u1 Z5 1)⟩,⟨Z933,Z4338,(R Z7279 u46 46),Z933⟩,⟨(R u27 Z1570 27),(R (R Z4883 u8 8) u72 72),(R Z7802 u40 40),(R u27 Z1570 27)⟩,⟨(R Z2591 u98 98),Z5758,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z181,Z3729,(R (R Z6951 u6 6) u40 40),Z181⟩,⟨Z1124,Z4512,(R Z7410 u80 80),Z1124⟩,⟨Z1838,Z5103,Z1838,Z1838⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z6086 u6 6),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z512,(R (R Z4004 u8 8) u72 72),Z7040,Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4662,Z7505,(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2221,Z5297,Z2221,Z2221⟩,⟨Z3074,(R Z6602 u40 40),Z3074,Z3074⟩⟩,⟨⟨Z734,Z4158,(R (R Z7150 u40 40) u119 119),Z734⟩,⟨Z1467,(R (R Z4783 u8 8) u72 72),Z7653,Z1467⟩,⟨Z2374,Z5431,Z2374,Z2374⟩,⟨Z3274,(R Z6772 u77 77),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R Z6890 u6 6),(R u65 Z29 65)⟩,⟨Z989,Z4386,(R Z7311 u77 77),Z989⟩,⟨Z1620,Z4937,(R Z7836 u46 46),Z1620⟩,⟨Z2655,Z5820,Z2655,Z2655⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3799,(R Z6970 u6 6),(R (R Z297 u72 72) u102 102)⟩,⟨(R u118 Z1140 118),Z4548,(R Z7430 u80 80),(R u118 Z1140 118)⟩,⟨(R Z1870 u98 98),Z5136,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u57 Z2929 57),(R (R Z6264 u40 40) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z580,(R (R Z4040 u8 8) u72 72),(R Z7071 u80 80),Z580⟩,⟨Z1355,Z4708,(R Z7539 u40 40),Z1355⟩,⟨Z2238,Z5329,Z2238,Z2238⟩,⟨(R u121 Z3136 121),(R Z6714 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z784,Z4206,(R Z7191 u80 80),Z784⟩,⟨Z1504,(R (R Z4801 u8 8) u72 72),(R Z7673 u46 46),Z1504⟩,⟨Z2412,Z5487,Z2412,Z2412⟩,⟨Z3303,Z6793,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z6911 u6 6) u46 46),(R u65 Z66 65)⟩,⟨Z1031,Z4430,(R (R Z7337 u46 46) u77 77),Z1031⟩,⟨(R Z1655 u80 80),Z5018,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2679 120),Z5982,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R Z6991 u6 6),(R u65 Z447 65)⟩,⟨Z1188,Z4584,(R (R Z7459 u80 80) u119 119),Z1188⟩,⟨Z2117,Z5175,Z2117,Z2117⟩,⟨Z2946,Z6398,Z2946,Z2946⟩⟩,⟨⟨(R Z614 u80 80),Z4078,Z7091,(R Z614 u80 80)⟩,⟨(R u91 Z1387 91),(R (R Z4742 u8 8) u72 72),Z7569,(R u91 Z1387 91)⟩,⟨Z2258,Z5367,Z2258,Z2258⟩,⟨Z3188,(R Z6732 u77 77),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z862 65),Z4258,Z7214,(R u65 Z862 65)⟩,⟨Z1520,(R (R Z4821 u8 8) u72 72),(R Z7708 u40 40),Z1520⟩,⟨Z2454,Z5545,Z2454,Z2454⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z6931 u6 6) u77 77),(R u65 Z127 65)⟩,⟨Z1069,Z4466,(R (R (R Z7375 u40 40) u77 77) u119 119),Z1069⟩,⟨Z1800,Z5078,Z1800,Z1800⟩,⟨(R u118 (R u101 Z2736 101) 118),(R (R Z6042 u6 6) u80 80),(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨Z495,Z3891,(R Z7018 u6 6),Z495⟩,⟨(R (R Z1226 u8 8) u56 56),Z4620,(R (R Z7478 u46 46) u80 80),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,Z5215,Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z6478,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,Z4116,Z7114,Z714⟩,⟨(R u27 Z1403 27),(R (R Z4761 u8 8) u72 72),(R Z7611 u40 40),(R u27 Z1403 27)⟩,⟨Z2274,Z5405,Z2274,Z2274⟩,⟨Z3219,Z6751,Z3219,Z3219⟩⟩,⟨⟨Z908,Z4292,Z7243,Z908⟩,⟨Z1543,(R (R Z4849 u8 8) u72 72),(R Z7732 u119 119),Z1543⟩,⟨(R u57 Z2490 57),Z5693,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3415,Z6835,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R (R Z6872 u46 46) u119 119),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4348,(R Z7292 u119 119),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),(R (R Z4888 u8 8) u72 72),(R (R Z7807 u40 40) u46 46),(R u91 Z1584 91)⟩,⟨Z2618,Z5773,Z2618,Z2618⟩⟩,⟨⟨(R Z188 u72 72),Z3754,(R Z6955 u6 6),(R Z188 u72 72)⟩,⟨(R u118 Z1128 118),Z4520,(R (R Z7415 u40 40) u80 80),(R u118 Z1128 118)⟩,⟨Z1852,Z5115,Z1852,Z1852⟩,⟨(R u120 (R u118 Z2898 118) 120),(R Z6098 u6 6),(R u120 (R u118 Z2898 118) 120),(R u120 (R u118 Z2898 118) 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4012 u8 8) u72 72),Z7046,(R u91 Z541 91)⟩,⟨Z1324,Z4670,(R Z7510 u119 119),Z1324⟩,⟨Z2225,Z5315,Z2225,Z2225⟩,⟨Z3094,(R Z6614 u40 40),Z3094,Z3094⟩⟩,⟨⟨Z768,Z4166,(R Z7159 u46 46),Z768⟩,⟨Z1475,(R (R Z4787 u8 8) u72 72),Z7659,Z1475⟩,⟨(R Z2380 u102 102),Z5445,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3283,(R Z6779 u80 80),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R (R Z6895 u6 6) u46 46),(R u65 Z33 65)⟩,⟨Z1002,Z4396,(R (R Z7318 u77 77) u119 119),Z1002⟩,⟨Z1627,Z4949,Z1627,Z1627⟩,⟨Z2662,Z5854,Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3822,(R Z6975 u6 6),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1151,Z4556,(R (R Z7436 u40 40) u80 80),Z1151⟩,⟨(R u101 Z1902 101),Z5146,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R (R Z6318 u40 40) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z589,(R (R Z4048 u8 8) u72 72),(R (R Z7076 u46 46) u80 80),Z589⟩,⟨(R u27 Z1365 27),Z4728,(R (R Z7544 u40 40) u119 119),(R u27 Z1365 27)⟩,⟨Z2242,Z5334,Z2242,Z2242⟩,⟨(R u121 Z3143 121),(R Z6718 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z793,Z4218,(R (R Z7196 u46 46) u80 80),Z793⟩,⟨Z1508,(R (R Z4806 u8 8) u72 72),Z7678,Z1508⟩,⟨Z2421,Z5506,Z2421,Z2421⟩,⟨(R u120 Z3307 120),(R Z6798 u40 40),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z88,Z3598,(R Z6916 u6 6),Z88⟩,⟨Z1037,Z4438,(R Z7342 u77 77),Z1037⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5029,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2684 120),Z6012,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z472,Z3868,(R Z7004 u6 6),Z472⟩,⟨(R Z1198 u119 119),Z4592,(R (R Z7463 u40 40) u80 80),(R Z1198 u119 119)⟩,⟨Z2144,Z5181,Z2144,Z2144⟩,⟨(R u57 Z2950 57),(R Z6418 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4086,Z7096,(R Z639 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z4749 u8 8) u72 72),Z7574,(R u91 Z1391 91)⟩,⟨Z2262,Z5376,Z2262,Z2262⟩,⟨(R u118 Z3195 118),Z6736,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z878,Z4266,Z7223,Z878⟩,⟨Z1528,(R (R Z4827 u8 8) u72 72),Z7713,Z1528⟩,⟨Z2466,Z5572,Z2466,Z2466⟩,⟨Z3353,Z6818,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R (R Z6935 u6 6) u80 80),Z141⟩,⟨Z1081,Z4476,(R (R Z7381 u77 77) u119 119),Z1081⟩,⟨(R Z1814 u103 103),Z5083,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u118 Z2781 118) 120),(R Z6054 u6 6),(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨Z499,(R (R Z3980 u8 8) u72 72),(R (R Z7023 u6 6) u46 46),Z499⟩,⟨(R u120 Z1231 120),Z4628,(R (R Z7488 u80 80) u119 119),(R u120 Z1231 120)⟩,⟨Z2194,Z5225,Z2194,Z2194⟩,⟨(R u121 Z2982 121),(R Z6503 u40 40),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4126,(R Z7120 u40 40),(R (R Z718 u77 77) u80 80)⟩,⟨(R u91 Z1423 91),(R (R Z4766 u8 8) u72 72),(R Z7619 u46 46),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z5411,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3247,(R Z6756 u40 40),Z3247,Z3247⟩⟩,⟨⟨Z914,Z4308,Z7261,Z914⟩,⟨Z1548,(R (R Z4856 u8 8) u72 72),(R Z7772 u40 40),Z1548⟩,⟨(R u121 Z2529 121),Z5712,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3433,Z6849,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,Z6880,(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4364,(R (R Z7296 u77 77) u80 80),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),(R (R Z4895 u8 8) u72 72),(R Z7818 u46 46),(R u91 Z1591 91)⟩,⟨(R Z2642 u119 119),Z5781,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R Z192 u72 72),Z3763,(R Z6960 u6 6),(R Z192 u72 72)⟩,⟨Z1132,Z4528,(R (R Z7421 u80 80) u119 119),Z1132⟩,⟨Z1862,Z5125,Z1862,Z1862⟩,⟨(R u120 Z2902 120),Z6122,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4020 u8 8) u72 72),(R Z7056 u77 77),(R u91 Z550 91)⟩,⟨Z1344,Z4686,(R Z7516 u46 46),Z1344⟩,⟨Z2229,Z5320,Z2229,Z2229⟩,⟨Z3101,Z6650,Z3101,Z3101⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4180,(R Z7168 u119 119),(R (R Z773 u77 77) u80 80)⟩,⟨Z1495,(R (R Z4792 u8 8) u72 72),(R Z7663 u40 40),Z1495⟩,⟨Z2389,Z5461,Z2389,Z2389⟩,⟨Z3294,(R Z6784 u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R Z6900 u6 6),(R u1 Z38 1)⟩,⟨Z1010,Z4410,(R (R Z7324 u40 40) u77 77),Z1010⟩,⟨Z1636,Z4954,Z1636,Z1636⟩,⟨(R Z2670 u56 56),Z5872,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3830,(R (R Z6980 u6 6) u119 119),(R (R Z348 u72 72) u103 103)⟩,⟨Z1160,Z4564,(R Z7440 u80 80),Z1160⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5155,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2938 121),(R (R Z6341 u80 80) u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4062,Z7082,Z595⟩,⟨(R u91 Z1378 91),(R (R Z4734 u8 8) u72 72),(R Z7550 u119 119),(R u91 Z1378 91)⟩,⟨Z2250,Z5339,Z2250,Z2250⟩,⟨Z3155,(R (R Z6723 u6 6) u40 40),Z3155,Z3155⟩⟩,⟨⟨Z800,Z4230,(R Z7201 u80 80),Z800⟩,⟨Z1512,(R (R Z4811 u8 8) u72 72),Z7684,Z1512⟩,⟨(R Z2430 u103 103),Z5514,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3313,Z6802,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R (R Z6920 u6 6) u77 77),(R u1 Z92 1)⟩,⟨Z1041,Z4446,(R Z7352 u77 77),Z1041⟩,⟨(R u34 Z1726 34),Z5060,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2688,(R Z6024 u119 119),Z2688,Z2688⟩⟩,⟨⟨Z481,Z3876,(R (R Z7009 u6 6) u40 40),Z481⟩,⟨Z1202,Z4600,(R (R Z7468 u46 46) u80 80),Z1202⟩,⟨Z2156,Z5201,Z2156,Z2156⟩,⟨(R u57 Z2954 57),Z6446,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4096,Z7103,(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),(R (R Z4753 u8 8) u72 72),(R Z7597 u40 40),(R u27 Z1395 27)⟩,⟨Z2266,Z5381,Z2266,Z2266⟩,⟨(R u118 Z3199 118),Z6741,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z894,Z4274,(R Z7230 u40 40),Z894⟩,⟨Z1534,(R (R Z4839 u8 8) u72 72),(R Z7718 u46 46),Z1534⟩,⟨Z2475,Z5587,Z2475,Z2475⟩,⟨Z3382,(R Z6823 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3707,(R (R (R Z6940 u6 6) u46 46) u80 80),(R Z163 u8 8)⟩,⟨Z1093,Z4486,(R Z7394 u77 77),Z1093⟩,⟨(R u34 Z1821 34),Z5090,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z6068 u6 6),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨Z504,(R (R Z3988 u8 8) u72 72),(R (R Z7029 u6 6) u119 119),Z504⟩,⟨Z1238,Z4642,(R Z7493 u40 40),Z1238⟩,⟨Z2203,Z5247,Z2203,Z2203⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6530,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z722 u77 77),Z4136,(R Z7126 u119 119),(R Z722 u77 77)⟩,⟨(R u91 Z1427 91),(R (R Z4770 u8 8) u72 72),Z7629,(R u91 Z1427 91)⟩,⟨Z2356,Z5419,Z2356,Z2356⟩,⟨(R Z3262 u119 119),Z6760,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z922,Z4318,(R Z7268 u40 40),Z922⟩,⟨Z1553,(R (R Z4860 u8 8) u72 72),(R Z7780 u119 119),Z1553⟩,⟨(R u34 Z2557 34),Z5729,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3443,Z6855,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R (R Z6886 u6 6) u80 80),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4378,(R (R Z7303 u77 77) u80 80),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),(R (R Z4903 u8 8) u72 72),(R Z7825 u119 119),(R u91 Z1598 91)⟩,⟨Z2647,Z5789,Z2647,Z2647⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3792,(R (R Z6965 u6 6) u46 46),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u118 Z1136 118),Z4536,(R (R Z7426 u40 40) u80 80),(R u118 Z1136 118)⟩,⟨(R Z1866 u98 98),Z5131,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z6162 u119 119),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4028 u8 8) u72 72),(R (R Z7066 u77 77) u119 119),(R u91 Z558 91)⟩,⟨Z1351,Z4700,Z7532,Z1351⟩,⟨Z2234,Z5325,Z2234,Z2234⟩,⟨(R u57 Z3106 57),(R Z6694 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z778,Z4188,(R (R Z7180 u40 40) u77 77),Z778⟩,⟨Z1500,(R (R Z4797 u8 8) u72 72),Z7668,Z1500⟩,⟨(R (R Z2404 u39 39) u45 45),Z5473,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u120 Z3299 120),(R Z6788 u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3574,(R Z6906 u6 6),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1018,Z4418,(R Z7332 u77 77),Z1018⟩,⟨Z1647,Z4965,Z1647,Z1647⟩,⟨Z2675,Z5963,Z2675,Z2675⟩⟩,⟨⟨Z406,Z3858,(R (R Z6986 u6 6) u46 46),Z406⟩,⟨Z1177,Z4572,(R Z7454 u80 80),Z1177⟩,⟨(R u121 Z2102 121),Z5165,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R Z6370 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z607,Z4070,(R Z7087 u40 40),Z607⟩,⟨(R u91 Z1382 91),(R (R Z4738 u8 8) u72 72),(R Z7556 u46 46),(R u91 Z1382 91)⟩,⟨Z2254,Z5361,Z2254,Z2254⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z6727 u6 6),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨Z830,Z4246,(R Z7209 u46 46),Z830⟩,⟨Z1516,(R (R Z4815 u8 8) u72 72),Z7704,Z1516⟩,⟨Z2435,Z5535,Z2435,Z2435⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R (R Z6926 u6 6) u46 46) u77 77),(R u65 Z117 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4458,(R (R Z7370 u40 40) u77 77),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5070,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2693,(R Z6032 u6 6),Z2693,Z2693⟩⟩,⟨⟨Z486,Z3882,(R (R (R Z7014 u6 6) u40 40) u119 119),Z486⟩,⟨(R Z1222 u8 8),Z4612,(R Z7473 u80 80),(R Z1222 u8 8)⟩,⟨(R Z2165 u98 98),Z5210,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2974 121),Z6460,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z677,Z4104,(R Z7110 u40 40),Z677⟩,⟨(R u27 Z1399 27),(R (R Z4757 u8 8) u72 72),(R (R Z7606 u40 40) u46 46),(R u27 Z1399 27)⟩,⟨Z2270,Z5400,Z2270,Z2270⟩,⟨Z3203,Z6747,Z3203,Z3203⟩⟩,⟨⟨Z904,Z4282,(R Z7236 u119 119),Z904⟩,⟨Z1539,(R (R Z4844 u8 8) u72 72),Z7723,Z1539⟩,⟨(R Z2485 u80 80),Z5661,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3388,Z6830,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3716,(R (R Z6945 u6 6) u80 80),(R Z167 u8 8)⟩,⟨Z1097,Z4504,(R (R Z7403 u40 40) u80 80),Z1097⟩,⟨Z1828,Z5095,Z1828,Z1828⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6076 u6 6),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z508,(R (R Z3996 u8 8) u72 72),(R (R Z7036 u6 6) u119 119),Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4650,Z7500,(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z5275,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6586,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,Z4150,(R Z7145 u40 40),Z726⟩,⟨Z1447,(R (R Z4776 u8 8) u72 72),(R Z7637 u46 46),Z1447⟩,⟨Z2365,Z5424,Z2365,Z2365⟩,⟨Z3267,(R Z6766 u77 77),Z3267,Z3267⟩⟩,⟨⟨Z929,Z4330,Z7274,Z929⟩,⟨(R u27 Z1560 27),(R (R Z4867 u8 8) u72 72),(R (R Z7797 u40 40) u46 46),(R u27 Z1560 27)⟩,⟨(R u118 Z2578 118),Z5737,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3449,(R Z6859 u40 40),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z6865,(R u1 Z6 1)⟩,⟨Z934,Z4340,(R (R Z7281 u46 46) u119 119),Z934⟩,⟨(R u27 Z1571 27),(R (R Z4884 u8 8) u72 72),(R (R Z7803 u40 40) u46 46),(R u27 Z1571 27)⟩,⟨Z2594,Z5759,Z2594,Z2594⟩⟩,⟨⟨Z182,Z3750,(R Z6952 u6 6),Z182⟩,⟨(R u118 Z1125 118),Z4514,(R Z7411 u80 80),(R u118 Z1125 118)⟩,⟨Z1849,Z5104,Z1849,Z1849⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6088 u6 6),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4006 u8 8) u72 72),Z7041,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4664,(R Z7506 u46 46),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z5306,Z2222,Z2222⟩,⟨Z3075,(R (R Z6606 u40 40) u46 46),Z3075,Z3075⟩⟩,⟨⟨Z737,Z4160,Z7153,Z737⟩,⟨Z1469,(R (R Z4784 u8 8) u72 72),(R Z7654 u46 46),Z1469⟩,⟨(R Z2376 u102 102),Z5432,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3276,(R (R Z6773 u46 46) u77 77),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z6892 u6 6),(R u65 Z30 65)⟩,⟨Z992,Z4388,(R (R Z7312 u40 40) u77 77),Z992⟩,⟨Z1621,Z4938,(R (R Z7838 u46 46) u119 119),Z1621⟩,⟨Z2656,Z5850,Z2656,Z2656⟩⟩,⟨⟨Z300,Z3818,(R Z6971 u6 6),Z300⟩,⟨(R u118 Z1141 118),Z4550,(R (R Z7432 u80 80) u119 119),(R u118 Z1141 118)⟩,⟨(R u101 Z1898 101),Z5139,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R Z6276 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z583,(R (R Z4042 u8 8) u72 72),(R Z7073 u80 80),Z583⟩,⟨Z1356,Z4722,(R (R Z7540 u40 40) u46 46),Z1356⟩,⟨Z2239,Z5330,Z2239,Z2239⟩,⟨(R u121 Z3137 121),(R (R Z6715 u6 6) u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z787,Z4210,(R Z7193 u80 80),Z787⟩,⟨Z1505,(R (R Z4802 u8 8) u72 72),(R Z7674 u46 46),Z1505⟩,⟨Z2414,Z5493,Z2414,Z2414⟩,⟨(R u120 Z3304 120),Z6794,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R Z6912 u6 6),(R u65 Z67 65)⟩,⟨Z1032,Z4432,(R Z7338 u77 77),Z1032⟩,⟨(R Z1656 u80 80),Z5021,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u120 Z2680 120),Z5993,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z455 u77 77),Z3863,(R (R Z7001 u6 6) u40 40),(R Z455 u77 77)⟩,⟨Z1195,Z4586,(R Z7460 u80 80),Z1195⟩,⟨(R u34 Z2132 34),Z5177,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u57 Z2947 57),Z6402,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u80 80),Z4080,(R Z7093 u119 119),(R Z616 u80 80)⟩,⟨(R u91 Z1388 91),(R (R Z4743 u8 8) u72 72),(R Z7570 u40 40),(R u91 Z1388 91)⟩,⟨Z2259,Z5370,Z2259,Z2259⟩,⟨(R u118 Z3192 118),(R Z6733 u80 80),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u65 Z866 65),Z4260,Z7215,(R u65 Z866 65)⟩,⟨Z1521,(R (R Z4823 u8 8) u72 72),(R (R Z7710 u40 40) u119 119),Z1521⟩,⟨Z2462,Z5546,Z2462,Z2462⟩,⟨Z3341,Z6814,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R (R Z6932 u6 6) u80 80),(R u65 Z129 65)⟩,⟨Z1070,Z4468,(R (R Z7376 u40 40) u77 77),Z1070⟩,⟨Z1811,Z5079,Z1811,Z1811⟩,⟨(R u101 Z2745 101),(R (R Z6044 u6 6) u80 80),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z496,(R (R Z3974 u8 8) u72 72),(R (R Z7020 u6 6) u119 119),Z496⟩,⟨(R (R Z1227 u8 8) u56 56),Z4622,(R Z7479 u80 80),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2175,Z5220,Z2175,Z2175⟩,⟨(R u121 Z2979 121),(R Z6486 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,Z4118,(R Z7116 u119 119),Z715⟩,⟨(R u27 Z1404 27),(R (R Z4762 u8 8) u72 72),(R Z7612 u46 46),(R u27 Z1404 27)⟩,⟨Z2275,Z5407,Z2275,Z2275⟩,⟨Z3221,Z6752,Z3221,Z3221⟩⟩,⟨⟨Z909,Z4294,Z7247,Z909⟩,⟨Z1544,(R (R Z4852 u8 8) u72 72),(R Z7769 u40 40),Z1544⟩,⟨(R u121 Z2516 121),Z5700,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3417,(R Z6837 u119 119),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3491,(R Z6873 u46 46),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z945 27),Z4352,(R (R Z7293 u77 77) u80 80),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),(R (R Z4889 u8 8) u72 72),(R (R Z7810 u40 40) u119 119),(R u91 Z1585 91)⟩,⟨Z2623,Z5774,Z2623,Z2623⟩⟩,⟨⟨(R Z189 u72 72),Z3755,(R (R Z6957 u6 6) u119 119),(R Z189 u72 72)⟩,⟨Z1129,Z4522,(R (R Z7417 u46 46) u80 80),Z1129⟩,⟨Z1853,Z5116,Z1853,Z1853⟩,⟨(R u120 (R u118 Z2899 118) 120),(R Z6100 u6 6),(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4014 u8 8) u72 72),Z7049,(R u91 Z544 91)⟩,⟨Z1329,Z4672,Z7511,Z1329⟩,⟨Z2226,Z5316,Z2226,Z2226⟩,⟨Z3095,(R (R Z6622 u40 40) u119 119),Z3095,Z3095⟩⟩,⟨⟨Z770,Z4168,(R (R Z7161 u46 46) u119 119),Z770⟩,⟨Z1477,(R (R Z4788 u8 8) u72 72),(R Z7660 u40 40),Z1477⟩,⟨(R Z2381 u102 102),Z5451,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3289 u56 56),(R Z6780 u80 80),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z6896 u6 6),(R u65 Z34 65)⟩,⟨Z1003,Z4400,(R Z7320 u77 77),Z1003⟩,⟨Z1628,Z4951,Z1628,Z1628⟩,⟨Z2663,Z5855,Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3823,(R (R Z6976 u6 6) u46 46),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1152,Z4558,(R Z7437 u80 80),Z1152⟩,⟨(R u101 Z1903 101),Z5147,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),(R (R Z6320 u40 40) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z590,Z4054,(R Z7078 u80 80),Z590⟩,⟨(R u27 Z1369 27),Z4730,(R Z7545 u40 40),(R u27 Z1369 27)⟩,⟨Z2243,Z5335,Z2243,Z2243⟩,⟨(R u121 Z3144 121),(R Z6719 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z796,Z4222,(R Z7197 u80 80),Z796⟩,⟨Z1509,(R (R Z4807 u8 8) u72 72),(R Z7680 u119 119),Z1509⟩,⟨Z2424,Z5507,Z2424,Z2424⟩,⟨(R u120 Z3308 120),Z6799,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,(R (R (R Z6917 u6 6) u77 77) u80 80),(R u1 Z89 1)⟩,⟨Z1038,Z4440,(R (R Z7345 u40 40) u77 77),Z1038⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5033,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2685 120),Z6014,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z475,Z3873,(R Z7005 u6 6),Z475⟩,⟨(R Z1199 u119 119),Z4594,(R (R Z7464 u40 40) u80 80),(R Z1199 u119 119)⟩,⟨Z2147,Z5184,Z2147,Z2147⟩,⟨(R u57 Z2951 57),(R Z6419 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4088,(R Z7099 u40 40),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1392 91),(R (R Z4750 u8 8) u72 72),(R Z7580 u40 40),(R u91 Z1392 91)⟩,⟨Z2263,Z5377,Z2263,Z2263⟩,⟨Z3196,Z6737,Z3196,Z3196⟩⟩,⟨⟨Z883,Z4268,(R Z7225 u119 119),Z883⟩,⟨Z1529,(R (R Z4832 u8 8) u72 72),Z7714,Z1529⟩,⟨Z2467,Z5574,Z2467,Z2467⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z149,Z3647,(R (R Z6937 u6 6) u80 80),Z149⟩,⟨Z1089,Z4478,(R Z7382 u77 77),Z1089⟩,⟨(R Z1817 u103 103),Z5085,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u118 Z2783 118) 120),(R Z6056 u6 6),(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨Z500,(R (R Z3982 u8 8) u72 72),(R (R (R Z7025 u6 6) u46 46) u119 119),Z500⟩,⟨Z1232,Z4630,Z7489,Z1232⟩,⟨Z2197,Z5235,Z2197,Z2197⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6506,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4130,(R Z7122 u46 46),(R (R Z719 u77 77) u80 80)⟩,⟨(R u91 Z1424 91),(R (R Z4767 u8 8) u72 72),(R (R Z7621 u46 46) u119 119),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z5415,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3258 u119 119),Z6757,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z918,Z4310,(R Z7265 u40 40),Z918⟩,⟨Z1550,(R (R Z4857 u8 8) u72 72),(R (R Z7774 u40 40) u119 119),Z1550⟩,⟨Z2537,Z5714,Z2537,Z2537⟩,⟨Z3437,(R Z6850 u46 46),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R Z6883 u119 119),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4366,(R (R (R Z7299 u40 40) u77 77) u80 80),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),(R (R Z4897 u8 8) u72 72),(R Z7819 u46 46),(R u91 Z1592 91)⟩,⟨Z2644,Z5782,Z2644,Z2644⟩⟩,⟨⟨(R Z193 u72 72),Z3776,(R Z6962 u6 6),(R Z193 u72 72)⟩,⟨Z1133,Z4530,(R Z7422 u80 80),Z1133⟩,⟨Z1863,Z5127,Z1863,Z1863⟩,⟨(R u120 Z2903 120),Z6134,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4022 u8 8) u72 72),(R (R Z7060 u40 40) u77 77),(R u91 Z554 91)⟩,⟨Z1345,Z4688,Z7518,Z1345⟩,⟨Z2230,Z5321,Z2230,Z2230⟩,⟨Z3102,(R Z6672 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4182,(R Z7172 u119 119),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1496 u77 77),(R (R Z4793 u8 8) u72 72),(R (R Z7665 u40 40) u119 119),(R Z1496 u77 77)⟩,⟨Z2392,Z5462,Z2392,Z2392⟩,⟨(R u120 Z3295 120),(R (R Z6785 u40 40) u80 80),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3569,(R (R Z6902 u6 6) u80 80),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1011,Z4412,(R Z7327 u77 77),Z1011⟩,⟨Z1641,Z4955,Z1641,Z1641⟩,⟨(R Z2672 u56 56),(R Z5954 u6 6),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3833,(R Z6981 u6 6),(R (R Z349 u72 72) u103 103)⟩,⟨Z1164,Z4566,(R (R Z7442 u80 80) u119 119),Z1164⟩,⟨(R u57 Z2067 57),Z5160,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z6350,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z600,Z4064,Z7083,Z600⟩,⟨(R u91 Z1379 91),(R (R Z4735 u8 8) u72 72),(R Z7552 u46 46),(R u91 Z1379 91)⟩,⟨Z2251,Z5341,Z2251,Z2251⟩,⟨Z3158,(R Z6724 u6 6),Z3158,Z3158⟩⟩,⟨⟨(R Z801 u8 8),Z4234,Z7203,(R Z801 u8 8)⟩,⟨Z1513,(R (R Z4812 u8 8) u72 72),(R Z7687 u119 119),Z1513⟩,⟨(R Z2432 u103 103),Z5519,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3319,(R Z6804 u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R (R Z6923 u6 6) u77 77),(R u1 Z101 1)⟩,⟨Z1042,Z4448,(R (R Z7362 u40 40) u77 77),Z1042⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5061,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u120 Z2690 120),Z6026,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z482,Z3879,(R (R (R Z7010 u6 6) u40 40) u46 46),Z482⟩,⟨Z1203,Z4602,(R Z7469 u80 80),Z1203⟩,⟨Z2159,Z5207,Z2159,Z2159⟩,⟨(R u57 Z2955 57),Z6450,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4098,(R Z7105 u119 119),Z671⟩,⟨(R u27 Z1396 27),(R (R Z4754 u8 8) u72 72),Z7598,(R u27 Z1396 27)⟩,⟨Z2267,Z5384,Z2267,Z2267⟩,⟨Z3200,Z6743,Z3200,Z3200⟩⟩,⟨⟨Z896,Z4276,Z7231,Z896⟩,⟨Z1536,(R (R Z4840 u8 8) u72 72),(R Z7719 u46 46),Z1536⟩,⟨Z2478,Z5596,Z2478,Z2478⟩,⟨Z3384,Z6825,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3708,(R (R Z6941 u6 6) u80 80),(R Z164 u8 8)⟩,⟨Z1094,Z4488,(R Z7399 u80 80),Z1094⟩,⟨(R u34 Z1822 34),Z5091,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u120 (R u118 Z2792 118) 120),(R (R Z6070 u6 6) u40 40),(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩⟩,⟨⟨Z505,(R (R Z3990 u8 8) u72 72),(R Z7030 u6 6),Z505⟩,⟨(R u120 Z1242 120),Z4644,Z7496,(R u120 Z1242 120)⟩,⟨Z2205,Z5261,Z2205,Z2205⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6532,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4138,Z7127,(R Z723 u80 80)⟩,⟨(R u91 Z1428 91),(R (R Z4772 u8 8) u72 72),Z7634,(R u91 Z1428 91)⟩,⟨Z2359,Z5420,Z2359,Z2359⟩,⟨(R Z3263 u119 119),(R Z6762 u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z924,Z4320,(R (R Z7270 u40 40) u119 119),Z924⟩,⟨(R u27 Z1554 27),(R (R Z4863 u8 8) u72 72),(R Z7783 u46 46),(R u27 Z1554 27)⟩,⟨(R Z2563 u54 54),Z5732,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3445,(R Z6856 u40 40),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z6887 u6 6),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4380,(R (R (R Z7305 u77 77) u80 80) u119 119),(R u91 Z980 91)⟩,⟨Z1606,Z4912,(R Z7832 u119 119),Z1606⟩,⟨Z2649,Z5793,Z2649,Z2649⟩⟩,⟨⟨(R Z294 u72 72),Z3793,(R Z6966 u6 6),(R Z294 u72 72)⟩,⟨(R u118 Z1137 118),Z4542,(R Z7427 u80 80),(R u118 Z1137 118)⟩,⟨(R Z1867 u98 98),Z5132,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z2915 57),Z6166,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z565,(R (R Z4030 u8 8) u72 72),(R Z7068 u80 80),Z565⟩,⟨Z1352,Z4702,(R Z7533 u46 46),Z1352⟩,⟨Z2235,Z5326,Z2235,Z2235⟩,⟨(R u57 Z3112 57),Z6698,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z780,Z4190,(R (R Z7182 u46 46) u77 77),Z780⟩,⟨Z1501,(R (R Z4798 u8 8) u72 72),Z7669,Z1501⟩,⟨(R (R Z2406 u39 39) u45 45),Z5478,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3300,(R Z6789 u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z6908 u6 6),(R u65 Z62 65)⟩,⟨Z1021,Z4420,(R Z7334 u77 77),Z1021⟩,⟨Z1650,Z5003,Z1650,Z1650⟩,⟨Z2676,(R Z5969 u80 80),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z411 1),Z3859,(R Z6987 u6 6),(R u1 Z411 1)⟩,⟨Z1180,Z4578,(R (R Z7455 u46 46) u80 80),Z1180⟩,⟨(R u121 Z2106 121),Z5169,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z6374,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z611,Z4072,Z7088,Z611⟩,⟨(R u91 Z1383 91),(R (R Z4739 u8 8) u72 72),Z7557,(R u91 Z1383 91)⟩,⟨Z2255,Z5362,Z2255,Z2255⟩,⟨(R (R Z3184 u46 46) u54 54),(R (R Z6729 u6 6) u119 119),(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z836 1),Z4250,Z7210,(R u1 Z836 1)⟩,⟨Z1517,(R (R Z4816 u8 8) u72 72),(R Z7705 u40 40),Z1517⟩,⟨Z2441,Z5536,Z2441,Z2441⟩,⟨Z3331,(R Z6810 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R Z6927 u6 6) u77 77),(R u65 Z118 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4460,(R (R (R Z7371 u40 40) u46 46) u77 77),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5072,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2697,(R Z6036 u6 6),Z2697,Z2697⟩⟩,⟨⟨Z488,Z3885,(R (R Z7015 u6 6) u40 40),Z488⟩,⟨(R Z1223 u56 56),Z4614,(R (R Z7474 u46 46) u80 80),(R Z1223 u56 56)⟩,⟨(R Z2167 u98 98),Z5212,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2975 121),(R Z6462 u40 40),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z683,Z4110,Z7111,Z683⟩,⟨(R u27 Z1400 27),(R (R Z4758 u8 8) u72 72),(R Z7607 u40 40),(R u27 Z1400 27)⟩,⟨Z2271,Z5401,Z2271,Z2271⟩,⟨(R u118 Z3204 118),(R Z6748 u77 77),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z905,Z4286,Z7237,Z905⟩,⟨Z1540,(R (R Z4846 u8 8) u72 72),(R Z7725 u119 119),Z1540⟩,⟨(R Z2486 u80 80),Z5663,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3390,(R Z6831 u40 40),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3718,(R Z6946 u6 6),Z175⟩,⟨Z1100,Z4506,(R (R Z7405 u46 46) u80 80),Z1100⟩,⟨(R u34 Z1832 34),Z5096,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2824,(R (R Z6078 u6 6) u46 46),Z2824,Z2824⟩⟩,⟨⟨Z509,(R (R Z3998 u8 8) u72 72),(R Z7037 u77 77),Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,Z7501,(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2217,Z5276,Z2217,Z2217⟩,⟨Z3052,Z6588,Z3052,Z3052⟩⟩,⟨⟨Z728,Z4152,(R (R Z7146 u40 40) u46 46),Z728⟩,⟨Z1455,(R (R Z4777 u8 8) u72 72),Z7639,Z1455⟩,⟨Z2367,Z5425,Z2367,Z2367⟩,⟨Z3268,(R Z6767 u77 77),Z3268,Z3268⟩⟩,⟨⟨Z930,Z4332,(R Z7276 u119 119),Z930⟩,⟨(R u27 Z1564 27),(R (R Z4873 u8 8) u72 72),(R Z7798 u40 40),(R u27 Z1564 27)⟩,⟨(R u118 Z2580 118),Z5750,(R u118 Z2580 118),(R u118 Z2580 118)⟩,⟨Z3456,(R (R Z6861 u40 40) u119 119),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z6867 u119 119),(R u1 Z9 1)⟩,⟨Z935,Z4342,(R Z7282 u46 46),Z935⟩,⟨(R u27 Z1572 27),(R (R Z4886 u8 8) u72 72),(R (R Z7804 u40 40) u46 46),(R u27 Z1572 27)⟩,⟨Z2600,Z5763,Z2600,Z2600⟩⟩,⟨⟨Z183,Z3752,(R (R Z6953 u6 6) u46 46),Z183⟩,⟨Z1126,Z4516,(R Z7412 u80 80),Z1126⟩,⟨Z1850,Z5112,Z1850,Z1850⟩,⟨(R u120 (R u118 Z2896 118) 120),(R (R Z6094 u6 6) u119 119),(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4008 u8 8) u72 72),Z7044,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4666,Z7507,(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2223,Z5313,Z2223,Z2223⟩,⟨Z3076,(R (R Z6608 u40 40) u46 46),Z3076,Z3076⟩⟩,⟨⟨Z739,Z4162,Z7154,Z739⟩,⟨Z1470,(R (R Z4785 u8 8) u72 72),Z7655,Z1470⟩,⟨(R Z2377 u102 102),Z5441,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3277,(R Z6775 u77 77),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R (R Z6893 u6 6) u40 40),(R u65 Z31 65)⟩,⟨Z999,Z4390,(R Z7315 u77 77),Z999⟩,⟨Z1622,Z4941,(R Z7839 u46 46),Z1622⟩,⟨Z2657,Z5851,Z2657,Z2657⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3820,(R Z6973 u6 6),(R (R Z321 u5 5) u8 8)⟩,⟨Z1142,Z4552,(R Z7433 u80 80),Z1142⟩,⟨(R u101 Z1899 101),Z5141,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R Z6297 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z587,(R (R Z4044 u8 8) u72 72),(R (R Z7074 u40 40) u80 80),Z587⟩,⟨Z1357,Z4724,(R Z7541 u40 40),Z1357⟩,⟨Z2240,Z5331,Z2240,Z2240⟩,⟨(R u121 Z3138 121),(R (R Z6716 u6 6) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z789,Z4214,(R (R Z7194 u40 40) u80 80),Z789⟩,⟨Z1506,(R (R Z4803 u8 8) u72 72),(R (R Z7676 u46 46) u119 119),Z1506⟩,⟨Z2415,Z5494,Z2415,Z2415⟩,⟨(R u120 Z3305 120),Z6795,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z6913 u6 6),(R u65 Z69 65)⟩,⟨Z1034,Z4434,(R Z7339 u77 77),Z1034⟩,⟨(R Z1657 u80 80),Z5022,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2681,(R Z5998 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3864,(R Z7002 u6 6),Z459⟩,⟨(R Z1196 u119 119),Z4588,(R (R Z7461 u40 40) u80 80),(R Z1196 u119 119)⟩,⟨(R u34 Z2137 34),Z5178,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u57 Z2948 57),Z6406,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z617 u80 80),Z4082,Z7094,(R Z617 u80 80)⟩,⟨(R u91 Z1389 91),(R (R Z4744 u8 8) u72 72),Z7571,(R u91 Z1389 91)⟩,⟨Z2260,Z5371,Z2260,Z2260⟩,⟨(R u118 Z3193 118),Z6734,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u65 Z868 65),Z4262,(R Z7219 u40 40),(R u65 Z868 65)⟩,⟨Z1524,(R (R Z4825 u8 8) u72 72),(R Z7711 u40 40),Z1524⟩,⟨Z2463,Z5548,Z2463,Z2463⟩,⟨Z3351,(R Z6816 u119 119),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R (R Z6933 u6 6) u80 80),(R u65 Z130 65)⟩,⟨Z1072,Z4470,(R Z7378 u77 77),Z1072⟩,⟨(R Z1812 u103 103),Z5081,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2746 101),(R Z6046 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z497,(R (R Z3976 u8 8) u72 72),(R Z7021 u6 6),Z497⟩,⟨Z1228,Z4624,(R (R Z7481 u80 80) u119 119),Z1228⟩,⟨Z2191,Z5221,Z2191,Z2191⟩,⟨(R u121 Z2980 121),(R Z6501 u40 40),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,Z4120,Z7117,Z716⟩,⟨(R u91 Z1421 91),(R (R Z4763 u8 8) u72 72),Z7614,(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),Z5409,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3233,Z6753,Z3233,Z3233⟩⟩,⟨⟨Z910,Z4304,(R Z7257 u40 40),Z910⟩,⟨Z1545,(R (R Z4853 u8 8) u72 72),(R (R Z7770 u40 40) u46 46),Z1545⟩,⟨(R u121 Z2523 121),Z5709,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3418,Z6838,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6874,(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4360,(R (R Z7294 u77 77) u80 80),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),(R (R Z4891 u8 8) u72 72),(R (R Z7813 u40 40) u119 119),(R u91 Z1586 91)⟩,⟨Z2636,Z5776,Z2636,Z2636⟩⟩,⟨⟨(R Z190 u72 72),Z3756,(R Z6958 u6 6),(R Z190 u72 72)⟩,⟨(R u118 Z1130 118),Z4524,(R Z7418 u80 80),(R u118 Z1130 118)⟩,⟨Z1854,Z5118,Z1854,Z1854⟩,⟨(R u120 (R u118 Z2900 118) 120),(R Z6109 u80 80),(R u120 (R u118 Z2900 118) 120),(R u120 (R u118 Z2900 118) 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4016 u8 8) u72 72),(R Z7051 u119 119),(R u91 Z546 91)⟩,⟨Z1330,Z4676,Z7513,Z1330⟩,⟨Z2227,Z5317,Z2227,Z2227⟩,⟨Z3099,(R Z6626 u40 40),Z3099,Z3099⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4170,(R Z7162 u46 46),(R (R Z771 u77 77) u80 80)⟩,⟨Z1482,(R (R Z4789 u8 8) u72 72),(R (R Z7661 u40 40) u46 46),Z1482⟩,⟨Z2382,Z5452,Z2382,Z2382⟩,⟨(R u120 Z3292 120),(R Z6781 u80 80),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z6897 u6 6),Z35⟩,⟨Z1005,Z4402,(R Z7321 u77 77),Z1005⟩,⟨Z1629,Z4952,Z1629,Z1629⟩,⟨Z2667,Z5856,Z2667,Z2667⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3824,(R Z6977 u6 6),(R (R Z326 u5 5) u39 39)⟩,⟨Z1154,Z4560,(R (R Z7438 u46 46) u80 80),Z1154⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5152,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2935 121),(R Z6332 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z591,Z4058,(R (R Z7080 u80 80) u119 119),Z591⟩,⟨(R u27 Z1372 27),Z4732,(R Z7546 u46 46),(R u27 Z1372 27)⟩,⟨Z2245,Z5337,Z2245,Z2245⟩,⟨(R u121 Z3149 121),(R Z6720 u6 6),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4226,(R Z7198 u80 80),(R Z798 u8 8)⟩,⟨Z1510,(R (R Z4808 u8 8) u72 72),Z7681,Z1510⟩,⟨Z2427,Z5511,Z2427,Z2427⟩,⟨Z3309,(R Z6800 u46 46),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R (R Z6918 u6 6) u77 77),(R u1 Z90 1)⟩,⟨Z1039,Z4442,(R (R Z7347 u46 46) u77 77),Z1039⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5039,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2686 120),Z6016,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z478,Z3874,(R (R Z7007 u6 6) u119 119),Z478⟩,⟨(R Z1200 u119 119),Z4596,(R (R (R Z7466 u40 40) u80 80) u119 119),(R Z1200 u119 119)⟩,⟨Z2150,Z5190,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z6434,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4090,Z7100,(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R (R Z4751 u8 8) u72 72),Z7581,(R u91 Z1393 91)⟩,⟨Z2264,Z5379,Z2264,Z2264⟩,⟨Z3197,Z6739,Z3197,Z3197⟩⟩,⟨⟨Z885,Z4270,Z7227,Z885⟩,⟨Z1530,(R (R Z4836 u8 8) u72 72),(R Z7716 u119 119),Z1530⟩,⟨Z2472,Z5576,Z2472,Z2472⟩,⟨Z3357,(R Z6821 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z161,Z3649,(R (R (R Z6938 u6 6) u40 40) u80 80),Z161⟩,⟨Z1091,Z4482,(R (R (R Z7386 u46 46) u77 77) u119 119),Z1091⟩,⟨Z1818,Z5086,Z1818,Z1818⟩,⟨(R u118 Z2784 118),(R Z6058 u6 6),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z501,(R (R Z3984 u8 8) u72 72),(R (R Z7026 u6 6) u46 46),Z501⟩,⟨(R u120 Z1234 120),Z4638,Z7490,(R u120 Z1234 120)⟩,⟨Z2198,Z5236,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6518,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4132,Z7123,(R (R Z720 u77 77) u80 80)⟩,⟨(R u91 Z1425 91),(R (R Z4768 u8 8) u72 72),(R Z7625 u119 119),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),Z5417,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3259 u119 119),(R Z6758 u46 46),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z920,Z4312,(R (R Z7266 u40 40) u46 46),Z920⟩,⟨Z1551,(R (R Z4858 u8 8) u72 72),(R Z7776 u46 46),Z1551⟩,⟨Z2541,Z5718,Z2541,Z2541⟩,⟨Z3439,Z6851,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R Z6884 u6 6),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4372,(R (R Z7300 u77 77) u80 80),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),(R (R Z4901 u8 8) u72 72),(R (R Z7821 u46 46) u119 119),(R u91 Z1596 91)⟩,⟨(R Z2645 u119 119),Z5786,(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3780,(R (R Z6963 u6 6) u40 40),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u118 Z1134 118),Z4532,(R Z7423 u80 80),(R u118 Z1134 118)⟩,⟨Z1864,Z5128,Z1864,Z1864⟩,⟨(R u120 Z2904 120),(R Z6138 u40 40),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4024 u8 8) u72 72),(R Z7061 u77 77),(R u91 Z555 91)⟩,⟨Z1347,Z4690,(R Z7520 u119 119),Z1347⟩,⟨Z2231,Z5322,Z2231,Z2231⟩,⟨Z3103,Z6676,Z3103,Z3103⟩⟩,⟨⟨(R Z775 u80 80),Z4184,(R (R Z7173 u77 77) u80 80),(R Z775 u80 80)⟩,⟨(R Z1498 u77 77),(R (R Z4794 u8 8) u72 72),(R Z7666 u40 40),(R Z1498 u77 77)⟩,⟨Z2401,Z5468,Z2401,Z2401⟩,⟨Z3297,(R Z6786 u80 80),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R Z6903 u6 6),(R u1 Z43 1)⟩,⟨Z1013,Z4414,(R Z7328 u77 77),Z1013⟩,⟨Z1643,Z4957,Z1643,Z1643⟩,⟨(R Z2673 u56 56),(R Z5956 u6 6),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3841,(R (R Z6984 u6 6) u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1167,Z4568,(R Z7443 u80 80),Z1167⟩,⟨(R u121 Z2093 121),Z5162,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),Z6354,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,Z4066,Z7084,Z605⟩,⟨(R u91 Z1380 91),(R (R Z4736 u8 8) u72 72),(R Z7553 u46 46),(R u91 Z1380 91)⟩,⟨Z2252,Z5352,Z2252,Z2252⟩,⟨(R Z3180 u54 54),(R (R Z6725 u6 6) u46 46),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z802 u8 8),Z4242,Z7204,(R Z802 u8 8)⟩,⟨Z1514,(R (R Z4813 u8 8) u72 72),(R Z7697 u40 40),Z1514⟩,⟨(R Z2433 u103 103),Z5521,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3321,Z6805,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R (R Z6924 u6 6) u40 40) u77 77),(R u65 Z115 65)⟩,⟨Z1044,Z4450,(R (R Z7364 u46 46) u77 77),Z1044⟩,⟨Z1765,Z5065,Z1765,Z1765⟩,⟨(R u120 Z2691 120),Z6028,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z484,Z3880,(R (R Z7011 u6 6) u40 40),Z484⟩,⟨Z1206,Z4604,(R Z7470 u80 80),Z1206⟩,⟨Z2162,Z5208,Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z6452,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z672,Z4100,Z7107,Z672⟩,⟨(R u27 Z1397 27),(R (R Z4755 u8 8) u72 72),(R Z7599 u46 46),(R u27 Z1397 27)⟩,⟨Z2268,Z5391,Z2268,Z2268⟩,⟨(R u118 Z3201 118),Z6744,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z898,Z4278,(R Z7232 u46 46),Z898⟩,⟨Z1537,(R (R Z4842 u8 8) u72 72),(R (R Z7721 u46 46) u119 119),Z1537⟩,⟨(R Z2483 u80 80),Z5606,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3385,(R Z6827 u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z165,Z3713,(R (R Z6942 u6 6) u80 80),Z165⟩,⟨Z1095,Z4490,(R Z7400 u80 80),Z1095⟩,⟨Z1826,Z5092,Z1826,Z1826⟩,⟨(R u120 (R u118 Z2794 118) 120),(R (R Z6072 u6 6) u40 40),(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨Z506,(R (R Z3992 u8 8) u72 72),(R (R Z7032 u6 6) u119 119),Z506⟩,⟨(R u120 Z1245 120),Z4646,Z7497,(R u120 Z1245 120)⟩,⟨Z2207,Z5269,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6570 u40 40),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4142,(R Z7137 u40 40),Z724⟩,⟨(R u91 Z1429 91),(R (R Z4773 u8 8) u72 72),(R Z7635 u40 40),(R u91 Z1429 91)⟩,⟨Z2361,Z5421,Z2361,Z2361⟩,⟨Z3264,(R (R Z6764 u77 77) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z925,Z4324,(R Z7271 u40 40),Z925⟩,⟨(R u27 Z1558 27),(R (R Z4865 u8 8) u72 72),(R (R Z7785 u46 46) u119 119),(R u27 Z1558 27)⟩,⟨(R u118 Z2568 118),Z5735,(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3446,(R (R Z6857 u40 40) u46 46),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R Z6888 u6 6),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4382,(R (R Z7306 u77 77) u80 80),(R u91 Z982 91)⟩,⟨Z1614,Z4921,(R Z7833 u46 46),Z1614⟩,⟨Z2650,Z5799,Z2650,Z2650⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3794,(R Z6967 u6 6),(R (R Z295 u72 72) u102 102)⟩,⟨Z1138,Z4544,(R (R Z7428 u46 46) u80 80),Z1138⟩,⟨(R Z1868 u98 98),Z5133,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2917 57),(R Z6202 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z576,(R (R Z4032 u8 8) u72 72),(R Z7069 u80 80),Z576⟩,⟨Z1353,Z4704,Z7535,Z1353⟩,⟨Z2236,Z5327,Z2236,Z2236⟩,⟨(R u57 Z3118 57),(R Z6710 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z781,Z4198,(R Z7184 u77 77),Z781⟩,⟨Z1502,(R (R Z4799 u8 8) u72 72),(R Z7671 u119 119),Z1502⟩,⟨(R Z2407 u39 39),Z5480,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u120 Z3301 120),(R (R Z6791 u80 80) u119 119),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R (R Z6909 u6 6) u40 40),(R u65 Z63 65)⟩,⟨Z1027,Z4426,(R (R Z7335 u40 40) u77 77),Z1027⟩,⟨(R Z1653 u80 80),Z5012,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2677,Z5974,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R Z6988 u6 6),(R u65 Z434 65)⟩,⟨Z1182,Z4580,(R Z7456 u80 80),Z1182⟩,⟨(R u121 Z2109 121),Z5171,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z6382,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4074,(R Z7089 u46 46),(R Z612 u80 80)⟩,⟨(R u91 Z1384 91),(R (R Z4740 u8 8) u72 72),(R Z7559 u119 119),(R u91 Z1384 91)⟩,⟨Z2256,Z5363,Z2256,Z2256⟩,⟨(R u118 Z3186 118),(R Z6730 u6 6),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R u1 Z840 1),Z4252,Z7211,(R u1 Z840 1)⟩,⟨Z1518,(R (R Z4817 u8 8) u72 72),(R (R Z7706 u40 40) u46 46),Z1518⟩,⟨Z2442,Z5542,Z2442,Z2442⟩,⟨Z3335,Z6811,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R (R Z6928 u6 6) u77 77),(R u65 Z125 65)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4462,(R (R Z7372 u40 40) u77 77),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5073,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u118 (R u101 Z2732 101) 118),(R (R Z6038 u6 6) u77 77),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z489,Z3886,(R (R Z7016 u6 6) u46 46),Z489⟩,⟨(R (R Z1224 u8 8) u56 56),Z4616,(R (R Z7475 u46 46) u80 80),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),Z5213,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2976 121),Z6468,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z694 u46 46),Z4112,(R Z7112 u46 46),(R Z694 u46 46)⟩,⟨(R u27 Z1401 27),(R (R Z4759 u8 8) u72 72),(R Z7608 u40 40),(R u27 Z1401 27)⟩,⟨Z2272,Z5402,Z2272,Z2272⟩,⟨Z3207,(R Z6749 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z906,Z4288,Z7239,Z906⟩,⟨Z1541,(R (R Z4847 u8 8) u72 72),Z7726,Z1541⟩,⟨(R Z2487 u80 80),Z5664,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3412,(R Z6833 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3722,(R Z6947 u6 6),Z176⟩,⟨Z1106,Z4508,(R Z7407 u80 80),Z1106⟩,⟨(R u34 Z1833 34),Z5099,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z6080 u6 6) u46 46),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z510,(R (R Z4000 u8 8) u72 72),(R Z7038 u80 80),Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4654,Z7503,(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2219,Z5295,Z2219,Z2219⟩,⟨Z3069,(R Z6594 u119 119),Z3069,Z3069⟩⟩,⟨⟨Z731,Z4154,(R Z7147 u40 40),Z731⟩,⟨Z1457,(R (R Z4781 u8 8) u72 72),(R Z7641 u119 119),Z1457⟩,⟨Z2368,Z5426,Z2368,Z2368⟩,⟨Z3270,(R Z6768 u77 77),Z3270,Z3270⟩⟩,⟨⟨Z931,Z4334,Z7277,Z931⟩,⟨(R u27 Z1565 27),(R (R Z4876 u8 8) u72 72),(R Z7799 u40 40),(R u27 Z1565 27)⟩,⟨Z2582,Z5751,Z2582,Z2582⟩,⟨Z3460,(R Z6862 u40 40),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37430 ok37430)
