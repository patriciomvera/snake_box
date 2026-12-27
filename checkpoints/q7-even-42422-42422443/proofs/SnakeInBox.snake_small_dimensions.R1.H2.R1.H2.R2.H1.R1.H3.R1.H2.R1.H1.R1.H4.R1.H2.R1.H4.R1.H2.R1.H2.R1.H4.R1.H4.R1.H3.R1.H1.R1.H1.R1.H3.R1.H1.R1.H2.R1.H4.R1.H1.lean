import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s37655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719037) (lf 7231970434992514236436) (lf 57349)) (node (lf 34636696870927) (lf 963877533110681628) (lf 1071978764487606352) (lf 34636696870927)) (node (lf 12953526425) (lf 693629112828510216) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 5682263782215928414216) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 92919001391241) (lf 3514795) (lf 8560181047596826542106) (lf 92919001391241)) (node (lf 8265006124671624741008) (lf 963877535526600768) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905906333) (lf 806241100255068180) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483))) (node (node (lf 46731190542357) (lf 3522869) (lf 96762392346660) (lf 46731190542357)) (node (lf 12483674274) (lf 864785696119324716) (lf 12483674274) (lf 12483674274)) (node (lf 1630403) (lf 130853897093156) (lf 1630403) (lf 1630403)) (node (lf 16980418733) (lf 6936768482219049484300) (lf 16980418733) (lf 16980418733))) (node (node (lf 120407194837147) (lf 3375473) (lf 8117459208518689669180) (lf 120407194837147)) (node (lf 864788446778294416) (lf 9371909845535072895004) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698602707) (lf 120958292295760) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 1044913185855143950) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 141304358985919) (lf 8191246162823429537812) (lf 1597575)) (node (lf 105014032031887) (lf 1144021518340046878) (lf 9445777921807710224476) (lf 105014032031887)) (node (lf 138001394393243) (lf 135798813491208) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 8117261021547782684680) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 95118293082253) (lf 3260687) (lf 792721498568949792) (lf 95118293082253)) (node (lf 88255274414891845003001860) (lf 1117010368419266646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 806241100657721370) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 8781641045777941495816) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 1153030364848504868) (lf 7822230220957885309074)) (node (lf 1433647) (lf 1135009370343440442) (lf 1433647) (lf 1433647)) (node (lf 1035941177349128326) (lf 999897535378866224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139654017630414) (lf 107761535320076) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 33537051025421) (lf 3539321) (lf 8191246189211708604484) (lf 33537051025421)) (node (lf 93091568025198314593337364) (lf 8264979106917989695528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 14898937907) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 9445615749340171108366) (lf 1040503) (lf 1040503)))) (node (node (node (lf 9463472261) (lf 70927023808577) (lf 6936696432321592819738) (lf 9463472261)) (node (lf 53328528793625) (lf 963877534184423468) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 806229005090111500) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 846751500763168776) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 927837190414786694) (lf 3162395) (lf 8781496943784004911136) (lf 927837190414786694)) (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 70922862469153) (lf 87964353069088) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 666609713080860684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671546503) (lf 3260747) (lf 107763951239216) (lf 10671546503)) (node (lf 11745419407) (lf 9371954879332323426328) (lf 11745419407) (lf 11745419407)) (node (lf 745539) (lf 891820490371940420) (lf 745539) (lf 745539)) (node (lf 1657395038999347248) (lf 120955675049996) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 121506840682651) (lf 107214061830190) (lf 8781641078763290329156) (lf 121506840682651)) (node (lf 319511) (lf 7084387488397454164012) (lf 319511) (lf 319511)) (node (lf 1108007568553951382) (lf 1112516666208354398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 8781641049076476379150) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10134560903) (lf 141304358969569) (lf 103364428267546) (lf 10134560903)) (node (lf 123705863954577) (lf 954870335466537012) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187741) (lf 98415820439566) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 7231970428395444469768) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 792721505079378056) (lf 3162407) (lf 999887084515360800) (lf 792721505079378056)) (node (lf 128105521225897) (lf 1144000076923781148) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728417) (lf 103358119960612) (lf 141300197728417) (lf 141300197728417)) (node (lf 991337) (lf 8191048000041778364428) (lf 991337) (lf 991337))) (node (node (lf 101715094446217) (lf 3211615) (lf 122057602613296) (lf 101715094446217)) (node (lf 4362477609) (lf 9371720694350722990108) (lf 4362477609) (lf 4362477609)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 7231817309306648477710) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 878300893584719896) (lf 8191345269503022563398) (lf 121508719730829)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 8190984947447971807240) (lf 14967070931) (lf 14967070931)) (node (lf 70926889361469) (lf 720657309608706068) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 286727) (lf 16980549853) (lf 8560136008302017871892) (lf 286727)) (node (lf 86441664369572614550765582) (lf 1116999920441557020) (lf 122060555403356) (lf 86441664369572614550765582)) (node (lf 16711622809) (lf 98415417786376) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 7305577260705321746440) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 756688309476966532) (lf 3211529) (lf 1044919782925271066) (lf 756688309476966532)) (node (lf 6644080675) (lf 1116999922857476160) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401632412) (lf 81369229582356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 9127460872) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980732527781374738436) (lf 3506487) (lf 882808885621522468) (lf 83418980732527781374738436)) (node (lf 33538393350157) (lf 1144008873016803372) (lf 33538393350157) (lf 33538393350157)) (node (lf 6778691653) (lf 882803945067020336) (lf 6778691653) (lf 6778691653)) (node (lf 2064556) (lf 96766418878476) (lf 2064556) (lf 2064556))) (node (node (lf 981871590655615122) (lf 3359091) (lf 120958896275516) (lf 981871590655615122)) (node (lf 417827) (lf 7084324430306089467934) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 122053777408080) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852433461) (lf 8560081961807954444302) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 873787397950718084) (lf 140204578824415) (lf 999880487445594132) (lf 873787397950718084)) (node (lf 122608365592719) (lf 878307491728326696) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227824150620029082) (lf 16577003528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 6493974564656153624584) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 94568470126724) (lf 3178773) (lf 7231916398394055458848) (lf 94568470126724)) (node (lf 3154452519) (lf 1035951072684589152) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 84667764465690) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 9445732839631948070920) (lf 1892455) (lf 1892455))) (node (node (lf 2080579607) (lf 3178821) (lf 130849266335780) (lf 2080579607)) (node (lf 61027123585039) (lf 1008922874427998292) (lf 61027123585039) (lf 61027123585039)) (node (lf 7047012421) (lf 891816085010481203) (lf 7047012421) (lf 7047012421)) (node (lf 1144045712428351662) (lf 9445615748240659480588) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537319477269) (lf 3391869) (lf 13153992772) (lf 33537319477269)) (node (lf 846777897163571348) (lf 9371954888128416448552) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1098999269653364884) (lf 15570231400) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089207) (lf 8560181040999756775438) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221601413) (lf 8658067577) (lf 8117288053041151606810) (lf 13221601413)) (node (lf 10625612834976808796184) (lf 1135014320024813612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 891811141905858572) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 9127100424) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 88520417992845) (lf 3326235) (lf 8117450185926272122912) (lf 88520417992845)) (node (lf 26940786647049) (lf 810731505474502680) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268019740704) (lf 891800691847618592) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076843046387410583718) (lf 666609716033650700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 18143619768341) (lf 3490133) (lf 8781532981377116962864) (lf 18143619768341)) (node (lf 16040452239) (lf 9371657643955939688476) (lf 16040452239) (lf 16040452239)) (node (lf 1794243) (lf 13154803780) (lf 1794243) (lf 1794243)) (node (lf 958547) (lf 140746884644876) (lf 958547) (lf 958547))) (node (node (lf 103914386186381) (lf 116561319952468) (lf 8781695121958818873412) (lf 103914386186381)) (node (lf 1515687) (lf 9298023798844391161900) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 1071984266676387944) (lf 6376104027) (lf 6376104027)) (node (lf 8523833451) (lf 5903651739295679725588) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11208351879) (lf 141304224751809) (lf 7305793443383040573466) (lf 11208351879)) (node (lf 123705863938201) (lf 1035935128759353396) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 882803942785318926) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450596896) (lf 8781496930589865377800) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 1812111379) (lf 3457321) (lf 122056528871456) (lf 1812111379)) (node (lf 1044936280432255142) (lf 864777999537930270) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 141300197630113) (lf 108856349188132) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659625) (lf 7231844329804901122060) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 828750302635278484) (lf 3440993) (lf 8191345257408394657840) (lf 828750302635278484)) (node (lf 97318524526737) (lf 7084360458003596869660) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845519) (lf 1044943972181000243) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 8781343811501069385742) (lf 2056419) (lf 2056419))) (node (node (lf 8117414157133615939724) (lf 1008913529116033048) (lf 8781695123058330501190) (lf 8117414157133615939724)) (node (lf 8120639541) (lf 9372063005305799114848) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 5682236760618164142088) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 846758097832935444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 548899) (lf 9445872513900345000124) (lf 107762072190996) (lf 548899)) (node (lf 122606352326811) (lf 878300893987373086) (lf 127558247841886) (lf 122606352326811)) (node (lf 67624059232283) (lf 846751500763291656) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053717661) (lf 8191020976244990836744) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 122891) (lf 3195149) (lf 122056126218266) (lf 122891)) (node (lf 55528894275619) (lf 1008922877850550356) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592287) (lf 16577101844) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 1071931485487497224) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 117108257235091) (lf 3440955) (lf 107757508788260) (lf 117108257235091)) (node (lf 1450157) (lf 954862086713409588) (lf 1450157) (lf 1450157)) (node (lf 116561454579844) (lf 1112497971423395888) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960495) (lf 7231970430594467725324) (lf 7449960495) (lf 7449960495))) (node (node (lf 1286173) (lf 3539315) (lf 140750105870396) (lf 1286173)) (node (lf 1466531) (lf 8265006123018195828766) (lf 1466531) (lf 1466531)) (node (lf 64327135043605) (lf 135805256138832) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114357) (lf 8117414147233648443406) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2483101701) (lf 9445881521099733975230) (lf 120956211920916) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 1116999921246863400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026781) (lf 1044933528968298504) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658223678075989245982) (lf 720650712538939400) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 9961593105863866925062) (lf 3293461) (lf 8117360113933724549152) (lf 9961593105863866925062)) (node (lf 11342766243) (lf 1144037463741677664) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 12013748250) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5838725143) (lf 3293509) (lf 15570108452) (lf 5838725143)) (node (lf 11879702695) (lf 7084252369413516525592) (lf 11879702695) (lf 11879702695)) (node (lf 7047012361) (lf 12617441340) (lf 7047012361) (lf 7047012361)) (node (lf 8657952849) (lf 8191246158425383026700) (lf 8657952849) (lf 8657952849))) (node (node (lf 51131384602653) (lf 3359103) (lf 1071964470836330564) (lf 51131384602653)) (node (lf 1098981675319574676) (lf 7084333445201925619756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1761367) (lf 16577839214) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1044913185855504398) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1006706695) (lf 8658067521) (lf 1044919782924910618) (lf 1006706695)) (node (lf 10625756967207516209176) (lf 954870335063883822) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810909) (lf 16577036300) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 1152996279987765256) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 97317584773263) (lf 3277089) (lf 9445615759235775758368) (lf 97317584773263)) (node (lf 57727649128457) (lf 774704907478728732) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691323553) (lf 10737836064) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 8559955859918876213260) (lf 7047274597) (lf 7047274597))) (node (node (lf 10330428900450345598996) (lf 3539287) (lf 8560181059691454447664) (lf 10330428900450345598996)) (node (lf 1450033) (lf 8264898035527627112476) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1071964475467087940) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 8560289126291302236172) (lf 1007667) (lf 1007667))) (node (node (lf 103914654638229) (lf 126456924602470) (lf 990900775847329862) (lf 103914654638229)) (node (lf 1466535) (lf 9150593961442522431532) (lf 1466535) (lf 1466535)) (node (lf 6376087635) (lf 5682227753418909384712) (lf 6376087635) (lf 6376087635)) (node (lf 16980599003) (lf 7305604288900155785236) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7305658333200028598407) (lf 1157564759124410560) (lf 8191237158922709663770) (lf 7305658333200028598407)) (node (lf 106113677861009) (lf 878307492936286266) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 135799216144398) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490593) (lf 8117450172732132589576) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10134659219) (lf 3178801) (lf 8560280130087163756576) (lf 10134659219)) (node (lf 11745468579) (lf 774711504548495400) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595480224) (lf 16576544804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425576) (lf 8117288045344570212364) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1269787) (lf 3375461) (lf 8781650074967428808752) (lf 1269787)) (node (lf 106114751766697) (lf 9297996768450533867548) (lf 106114751766697) (lf 106114751766697)) (node (lf 663631) (lf 1071965574978715718) (lf 663631) (lf 663631)) (node (lf 1859763) (lf 7231844330904412749838) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 878288799225069596) (lf 15570108496) (lf 18144022454287)) (node (lf 3825541145) (lf 16576544819) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 7231763262812585050120) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050875) (lf 1044916484390027284) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634616894) (lf 9445615752638705991700) (lf 1335429)) (node (lf 122606352326799) (lf 1008913529518686238) (lf 140753058660456) (lf 122606352326799)) (node (lf 12819341499) (lf 891787497708085256) (lf 12819341499) (lf 12819341499)) (node (lf 1135028616763703452) (lf 7231817306008113594376) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1206988890263601156) (lf 3326221) (lf 8191345245313766752282) (lf 1206988890263601156)) (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 1071938082557026324) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219358924836) (lf 127552476479496) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 117110136316053) (lf 3309885) (lf 1153029265336860708) (lf 117110136316053)) (node (lf 103915728511117) (lf 1116991673299042356) (lf 103915728511117) (lf 103915728511117)) (node (lf 6912925767) (lf 12013928496) (lf 6912925767) (lf 6912925767)) (node (lf 7449731119) (lf 8560136003903971360780) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129505521691) (lf 3424633) (lf 8781695117560772362300) (lf 51129505521691)) (node (lf 31339638464533) (lf 8264916056523206393896) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 140746078945331) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 8117450176030667472910) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 70927023841401) (lf 140747421515796) (lf 4630618117)) (node (lf 18144022470681) (lf 878300894926897196) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 1112519958971924488) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 8560009900915381501960) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 96217938927759) (lf 3408153) (lf 7231970441589584003104) (lf 96217938927759)) (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 35738222010401) (lf 1044919782925033498) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608643271) (lf 8559928838321111941132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268893319) (lf 3424585) (lf 7231970450385677025328) (lf 10268893319)) (node (lf 97318524477583) (lf 8264898033328603856920) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047094281) (lf 1044938474622779443) (lf 7047094281) (lf 7047094281)) (node (lf 8657903665) (lf 999876089399083020) (lf 8657903665) (lf 8657903665))) (node (node (lf 51131384569869) (lf 107212853870620) (lf 127556503011396) (lf 51131384569869)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 122609976631495) (lf 1112516666074136668) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956185273) (lf 122055320911886) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4764852231) (lf 8657838145) (lf 96767358402586) (lf 4764852231)) (node (lf 88521357598865) (lf 1135014320159031342) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714830349899919622172) (lf 1112516660705427468) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 96766150443016) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 97317584773257) (lf 3227941) (lf 8560181050895361425440) (lf 97317584773257)) (node (lf 97318121824393) (lf 864776900026302492) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 1071944679626792992) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274537) (lf 7231817308207136849932) (lf 7047274537) (lf 7047274537))) (node (node (lf 84122774184073) (lf 3277149) (lf 999895880608383024) (lf 84122774184073)) (node (lf 3288719401) (lf 7822194192156302082076) (lf 3288719401) (lf 3288719401)) (node (lf 7449731143) (lf 108859637760070) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 666610815545278478) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 878287699444989976) (lf 122059079008326) (lf 121508719763613)) (node (lf 2023615) (lf 7084387492795500675124) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 7305541231908302716936) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 6493974571253223391252) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740061028098481635332) (lf 1157563659344150720) (lf 891797393983979546) (lf 9740061028098481635332)) (node (lf 7084274890716363292816) (lf 1116999922454822970) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472861) (lf 1044933529370951694) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564941984) (lf 9445615746041636225032) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 3391797) (lf 9445777888822361391136) (lf 14161240211)) (node (lf 102266259734690) (lf 1008898685172187176) (lf 102266259734690) (lf 102266259734690)) (node (lf 581699) (lf 122057803939876) (lf 581699) (lf 581699)) (node (lf 136355080077480) (lf 882782497342259212) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 85232590957989897477251082) (lf 3424615) (lf 8117450201319434911804) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 9298023790048298139676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 102157552558725185994768402) (lf 1466448) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389599349) (lf 8560009904213916385294) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 878300893853155356) (lf 1044956066809086032) (lf 34636831121423)) (node (lf 12416622761) (lf 806222407751811080) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 8190993954647226564616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598973) (lf 96766955749396) (lf 16980598973) (lf 16980598973)))))) (node (node (node (node (node (lf 155653) (lf 17249050845) (lf 7305757411287486660628) (lf 155653)) (node (lf 52228882915343) (lf 1008913529384468508) (lf 1153043558988234832) (lf 52228882915343)) (node (lf 16711688377) (lf 806229004821676040) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 5903624711100845686792) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 10335420442) (lf 6198790635083801870468)) (node (lf 8265006124671490523280) (lf 1008913531800387648) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084401006900703232156) (lf 846758097833058324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 106993846205060452603936802) (lf 8560181037701221892104) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 46732801155093) (lf 3359031) (lf 11811553316) (lf 46732801155093)) (node (lf 1417261) (lf 1008900884195442732) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 140746078707748) (lf 1728707) (lf 1728707)) (node (lf 2064612) (lf 7231916387398939181068) (lf 2064612) (lf 2064612))) (node (node (lf 120409073885339) (lf 3441009) (lf 8191246184813662093372) (lf 120409073885339)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 135804450734160) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7231916388498450808846) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 141304358887647) (lf 8560181044298291658772) (lf 1335443)) (node (lf 122606218076303) (lf 878296496611885096) (lf 8781695136252470034526) (lf 122606218076303)) (node (lf 12819325083) (lf 9127223304) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701855) (lf 8191047997842755108872) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 85771571798148) (lf 3293455) (lf 882793492458536992) (lf 85771571798148)) (node (lf 88255274414894044026257412) (lf 1135024766928781398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 846761396367941658) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 9445723832432693313544) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 655396) (lf 7822230218758660702340)) (node (lf 34637904994319) (lf 1008911879311720512) (lf 34637904994319) (lf 34637904994319)) (node (lf 1035945575395639430) (lf 1044931877552939056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017630382) (lf 8191237151226128269324) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 51129237069837) (lf 3187075) (lf 8560181070686570725444) (lf 51129237069837)) (node (lf 93091568007182266614972436) (lf 8412724196293774934056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 16577708126) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 108861181181966) (lf 974951) (lf 974951)))) (node (node (node (lf 10000343173) (lf 8658083937) (lf 7231844337501482516506) (lf 10000343173)) (node (lf 53330676293663) (lf 1008913530458210348) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 1112473779751305228) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 882780298319003656) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 927837191354318991) (lf 3195163) (lf 7305793446681575456800) (lf 927837191354318991)) (node (lf 26940786663461) (lf 1144052856904466556) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 1112485875721568288) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429708439) (lf 3342667) (lf 8117450194722365145136) (lf 14429708439)) (node (lf 16040452263) (lf 6420178592157042720796) (lf 16040452263) (lf 16040452263)) (node (lf 12175328519692063621130) (lf 1112497972765573188) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1657395038596497456) (lf 122055186694156) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 86322065875085) (lf 107214464483380) (lf 8560289157077627813956) (lf 86322065875085)) (node (lf 93696104730989123072213014) (lf 9297996777246626889772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108003719927611542) (lf 1071978769118249054) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 8560289127390813863950) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 141304358969537) (lf 8117414153830718210074) (lf 11208302727)) (node (lf 123708011454623) (lf 963877534721294388) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 806241099852414990) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 103363220307976) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 792721505079361672) (lf 3375401) (lf 1044923081460154400) (lf 792721505079361672)) (node (lf 128104984289417) (lf 774706006990356510) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115288670369) (lf 103366105989156) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032745) (lf 8559982881516640485388) (lf 8121032745) (lf 8121032745))) (node (node (lf 101715631349897) (lf 3277151) (lf 127555160834096) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 6641611578635998052380) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972615) (lf 990900775847247923) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 693632413309550606) (lf 2023651) (lf 2023651))) (node (node (lf 6936696433977169445004) (lf 878304192119652376) (lf 8560280150977884684358) (lf 6936696433977169445004)) (node (lf 4362543157) (lf 9298167925027583557696) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 8781280757807751200776) (lf 16846151899) (lf 16846151899)) (node (lf 68727329235005) (lf 87970862596116) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 548871) (lf 16980549821) (lf 8781496937186935144468) (lf 548871)) (node (lf 88521357615255) (lf 1135014318951071772) (lf 127558113624156) (lf 88521357615255)) (node (lf 9150449853405299277976) (lf 135798813130760) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 666607517010395144) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 756688309946753158) (lf 3227913) (lf 1071941381092147226) (lf 756688309946753158)) (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 135799618797588) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1035953273856082082) (lf 990866690986868744) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 83418980840616371656237074) (lf 3522871) (lf 891816085010481188) (lf 83418980840616371656237074)) (node (lf 33538124849165) (lf 864786795630952494) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940565910645915652) (lf 882802291974373424) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16913301676) (lf 8191147079233580695564) (lf 16913301676) (lf 16913301676))) (node (node (lf 981886983952629915) (lf 3391859) (lf 122058407919676) (lf 981886983952629915)) (node (lf 417811) (lf 7895981169550786134046) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 135804584968272) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582645) (lf 8781442890692871716878) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1044916484390387732) (lf 1089541)) (node (lf 7010483411371519295630) (lf 954870334661230632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 990866690986631176) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186910) (lf 6936696422425988169736) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 1171471) (lf 3195157) (lf 7305703374689027883040) (lf 1171471)) (node (lf 6912548903) (lf 1117015865977405536) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 98416626106394) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 8781695088973470040072) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1677910023) (lf 3195205) (lf 140746078945316) (lf 1677910023)) (node (lf 11142112670088899641358) (lf 1144037460319125600) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 4765294601) (lf 891816092325429308) (lf 4765294601) (lf 4765294601)) (node (lf 8657952873) (lf 891789697402585100) (lf 8657952873) (lf 8657952873))) (node (node (lf 51129505521685) (lf 3416479) (lf 990899676335702084) (lf 51129505521685)) (node (lf 1098981675520925874) (lf 9150620980841263448104) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098995421161226388) (lf 16577790056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 9530114062) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221666949) (lf 70926889590881) (lf 8560009910810986151962) (lf 13221666949)) (node (lf 10625756950164884652056) (lf 1144021519279570988) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311901) (lf 98415686582284) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 990866690986508296) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97316511015053) (lf 3359007) (lf 8191237162221244547104) (lf 97316511015053)) (node (lf 57727649128485) (lf 1008889889079164952) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228420168508112928) (lf 1112497970349654048) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143619751945) (lf 3359063) (lf 108863462883376) (lf 18143619751945)) (node (lf 131403384938639) (lf 6420223628153316507676) (lf 131403384938639) (lf 131403384938639)) (node (lf 14631420098) (lf 16577495108) (lf 14631420098) (lf 14631420098)) (node (lf 958515) (lf 8191345237617185357836) (lf 958515) (lf 958515))) (node (node (lf 121506572230797) (lf 117660831580246) (lf 9445777908613570691140) (lf 121506572230797)) (node (lf 1515671) (lf 9371810775139363586092) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 1153049056546455603) (lf 6241869907) (lf 6241869907)) (node (lf 8523833403) (lf 6493947549655459119124) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 882790194729222170) (lf 13355835527)) (node (lf 106113677893777) (lf 1116999922052169780) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399599773) (lf 1112496869630050318) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976316379168) (lf 7305793433487435923464) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 1812127763) (lf 3359023) (lf 127554087092256) (lf 1812127763)) (node (lf 1044931881915957384) (lf 1008893187614048286) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7121298999747529801888) (lf 108863664209956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835915945) (lf 7305631306099873546252) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 828746454143238280) (lf 3490145) (lf 8560280138883256778800) (lf 828746454143238280)) (node (lf 106114751783081) (lf 9297969746852769595420) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 1044943977214443590) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 720654008121032718) (lf 2056403) (lf 2056403))) (node (node (lf 8117414155484147122316) (lf 1026927927625547800) (lf 9445777909713082318918) (lf 8117414155484147122316)) (node (lf 4362543145) (lf 9372081019704308629600) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 5903597689503081414664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227422780) (lf 882786895388770324) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 8191237155624174780436) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 878307491057238046) (lf 130856782774366) (lf 88521357582479)) (node (lf 11585104751533025091634) (lf 846775145363636232) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232520916) (lf 8781316786604770230280) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 221195) (lf 3244301) (lf 127553684439066) (lf 221195)) (node (lf 29140078370853) (lf 1026937276360065108) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 999897533499818004) (lf 8523358271) (lf 8523358271)) (node (lf 13134604255219359170628) (lf 1152996279988125704) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 99516339658901) (lf 3522875) (lf 13153894436) (lf 99516339658901)) (node (lf 12684992653) (lf 1008905282241953844) (lf 12684992653) (lf 12684992653)) (node (lf 125357547602052) (lf 96762392371248) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523735143) (lf 7305757406889440149516) (lf 8523735143) (lf 8523735143))) (node (node (lf 18143888236565) (lf 3252619) (lf 8560280145480326545468) (lf 18143888236565)) (node (lf 1466515) (lf 8412724190796216795166) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879316) (lf 130849266335795) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549861) (lf 7305793436785970806798) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630585349) (lf 9445881518900173848766) (lf 122055723565076) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 1135014319756378152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311931) (lf 1112516660436992008) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195735) (lf 87970057289736) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 9961593105864873598986) (lf 3326229) (lf 8191147090228696973344) (lf 9961593105864873598986)) (node (lf 11745435815) (lf 1035953271707844708) (lf 11745435815) (lf 11745435815)) (node (lf 35738356260897) (lf 16577151002) (lf 35738356260897) (lf 35738356260897)) (node (lf 108203214755541699262988326) (lf 7231763265011608305676) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 84023517438318590189256710) (lf 3342661) (lf 15972810788) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 8264843990133075312664) (lf 12819243183) (lf 12819243183)) (node (lf 7047094341) (lf 16577429564) (lf 7047094341) (lf 7047094341)) (node (lf 8657952817) (lf 8560181039900245147660) (lf 8657952817) (lf 8657952817))) (node (node (lf 33537050976269) (lf 3383707) (lf 1153029265336959044) (lf 33537050976269)) (node (lf 466995) (lf 6862999537914772619308) (lf 466995) (lf 466995)) (node (lf 52232641372183) (lf 17181892736) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872528070710259515448) (lf 1071934784022380558) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4764803079) (lf 8658034785) (lf 7231916395095520575514) (lf 4764803079)) (node (lf 88521357631641) (lf 963877534318641198) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 990890333708189708) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 7231916385199915925512) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 88520417976457) (lf 3326241) (lf 108862389141536) (lf 88520417976457)) (node (lf 89464347826477860678582308) (lf 783712106733486108) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744817) (lf 12013797408) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10330428896601853558792) (lf 3178845) (lf 8781541988576371720240) (lf 10330428896601853558792)) (node (lf 26941189365801) (lf 6641602571436743295004) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 1112519962998456388) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 9445777877827245113356) (lf 811059) (lf 811059))) (node (node (lf 121506840682645) (lf 136352529252472) (lf 1044943972181082182) (lf 121506840682645)) (node (lf 1466519) (lf 9371954890327439704108) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 5903588682303826657288) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 693635711844433940) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 9482770506747171569856) (lf 8560172040397571784730) (lf 1122313)) (node (lf 123705863905425) (lf 954870335869190202) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472885) (lf 9529876494) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345474209) (lf 8191237149027105013768) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403094675) (lf 3244337) (lf 8781641058972081029152) (lf 10403094675)) (node (lf 12550791341) (lf 783718703803252776) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933327044768) (lf 417828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108541542568) (lf 8560009903114404757516) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 32437673631771) (lf 3391845) (lf 8781695110963702595632) (lf 32437673631771)) (node (lf 97318390276241) (lf 7822284264148849655836) (lf 97318390276241) (lf 97318390276241)) (node (lf 794705) (lf 1112519963132674118) (lf 794705) (lf 794705)) (node (lf 1728691) (lf 720654011073822734) (lf 1728691) (lf 1728691))) (node (node (lf 52229017165851) (lf 878294296783290396) (lf 15972810832) (lf 52229017165851)) (node (lf 8120639529) (lf 2023475) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 7305550239107557474312) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 7231916391796985692180) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1597573) (lf 115457138711701987074490430) (lf 891794095449096212) (lf 1597573)) (node (lf 122608365609119) (lf 1026927928028200990) (lf 140753461313646) (lf 122608365609119)) (node (lf 105016045559963) (lf 891811141637423112) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232471708) (lf 7305604282303086018568) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1206988891270258698) (lf 3162383) (lf 8560280126788628873242) (lf 1206988891270258698)) (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1153002877057654804) (lf 8523341871) (lf 8523341871)) (node (lf 15638241507) (lf 130851011411976) (lf 15638241507) (lf 15638241507))) (node (node (lf 117110136283269) (lf 3326269) (lf 108857020432420) (lf 117110136283269)) (node (lf 12685025453) (lf 1135006071808557108) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768159698950) (lf 11812134960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 8781496932788888633356) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 15944730714125) (lf 3449251) (lf 891820483728162884) (lf 15944730714125)) (node (lf 33538661720085) (lf 7084360464600666636328) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 14764703795) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 8191237152325639897102) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483200005) (lf 8658083965) (lf 8781641052375011262484) (lf 2483200005)) (node (lf 35736342749213) (lf 878304193461829676) (lf 35736342749213) (lf 35736342749213)) (node (lf 33539064438813) (lf 806222408020246540) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 8781370829800298774536) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 113810124972175) (lf 3473689) (lf 103364830920736) (lf 113810124972175)) (node (lf 15503581351) (lf 1117019164512288870) (lf 15503581351) (lf 15503581351)) (node (lf 35738221944865) (lf 1044933530176258074) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777095) (lf 8781289767206029213708) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429659287) (lf 3162443) (lf 103365904662576) (lf 14429659287)) (node (lf 105015240155279) (lf 8264916047727113371672) (lf 105015240155279) (lf 105015240155279)) (node (lf 1477237857751449608) (lf 1044938479656304700) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7047094321) (lf 1044912086343876620) (lf 7047094321) (lf 7047094321))) (node (node (lf 88521223397525) (lf 107212988088350) (lf 130855037943876) (lf 88521223397525)) (node (lf 417831) (lf 8486313016404165951532) (lf 417831) (lf 417831)) (node (lf 118211661586583) (lf 1071977664975962163) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 127552879132686) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4764917767) (lf 141304359002361) (lf 8560081968405024210970) (lf 4764917767)) (node (lf 106113677910169) (lf 1144021519413788718) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 1071955127001006092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329633) (lf 8191147077034557440008) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 720655664502898824) (lf 3260709) (lf 9445624766435030515744) (lf 720655664502898824)) (node (lf 128104984289447) (lf 954848892573876252) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197728441) (lf 1153009474127421472) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121032805) (lf 693631313797922828) (lf 8121032805) (lf 8121032805))) (node (node (lf 88520954929289) (lf 3293533) (lf 1044931877553176624) (lf 88520954929289)) (node (lf 4362477615) (lf 8264916049926136627228) (lf 4362477615) (lf 4362477615)) (node (lf 5302181903) (lf 135802974240838) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 81373390077966) (lf 2007267) (lf 2007267))) (node (node (lf 103914386137229) (lf 878294296514854936) (lf 127556637229126) (lf 103914386137229)) (node (lf 1368215) (lf 9371810779537410097204) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 630578719991365640) (lf 14832853203) (lf 14832853203)) (node (lf 1144052860663316666) (lf 6936696429023057936404) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 84122371432583) (lf 3162371) (lf 108861986488346) (lf 84122371432583)) (node (lf 8264866511433774596240) (lf 1135014320964337722) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103915996946589) (lf 693635709898276884) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668512) (lf 891787498379329544) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 9445804910420125663264) (lf 7748434236364146507923)) (node (lf 11678351522) (lf 1035920282936459304) (lf 11678351522) (lf 11678351522)) (node (lf 680003) (lf 127550328561700) (lf 680003) (lf 680003)) (node (lf 7449960547) (lf 76971182948364) (lf 7449960547) (lf 7449960547))) (node (node (lf 85232590957988797898440714) (lf 3359083) (lf 8560172059089269456956) (lf 85232590957988797898440714)) (node (lf 797232803100295312) (lf 9371810766343270563868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430150867) (lf 974928) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8781370833098833657870) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 878304192388087836) (lf 1071977664975962192) (lf 52229017165839)) (node (lf 12416622745) (lf 639585921863368712) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 8559928836122088685576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067049149) (lf 8117360107336654782484) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 286725) (lf 17249050813) (lf 103364025614356) (lf 286725)) (node (lf 52228882882575) (lf 1026927927893983260) (lf 1071984262045827152) (lf 52228882882575)) (node (lf 12416524441) (lf 720650710592782344) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 666607514057605128) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 684626317392527492) (lf 3383707) (lf 990876586591518746) (lf 684626317392527492)) (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 882803943187972116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779))) (node (node (lf 46732801187861) (lf 3408183) (lf 999895880608120868) (lf 46732801187861)) (node (lf 33538393350181) (lf 1035922481959714860) (lf 33538393350181) (lf 33538393350181)) (node (lf 1859779) (lf 846775148047990832) (lf 1859779) (lf 1859779)) (node (lf 16913301676) (lf 7305703363693911605260) (lf 16913301676) (lf 16913301676))) (node (node (lf 120409073901723) (lf 3457393) (lf 8560181066288524214332) (lf 120409073901723)) (node (lf 434227) (lf 6420241643651337650206) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 122052099571763) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 792711605111881742) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597587) (lf 141304358887615) (lf 9932767252) (lf 1597587)) (node (lf 122608365592731) (lf 878300894658461736) (lf 9445804950002544263272) (lf 122608365592731)) (node (lf 16845889723) (lf 12013600776) (lf 16845889723) (lf 16845889723)) (node (lf 69825364418591) (lf 8781343808202534502408) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 94567664820356) (lf 3326223) (lf 87966299226144) (lf 94567664820356)) (node (lf 88255274414894044227608580) (lf 1144031966183538774) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 846775146571595802) (lf 12819325103) (lf 12819325103)) (node (lf 16443547845) (lf 8560289124092278980616) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 3522881) (lf 120952453726244) (lf 7822230220957683957892)) (node (lf 61026184060943) (lf 1026926277821235264) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466157489704943750) (lf 1044933531652653104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407076245678) (lf 8560172032700990390284) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 51131384569883) (lf 3219847) (lf 8781541999571487998020) (lf 51131384569883)) (node (lf 103916265447573) (lf 9150593959243499175976) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 15570108467) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974935) (lf 8117459183229922230286) (lf 974935) (lf 974935)))) (node (node (node (lf 13221568645) (lf 8658083905) (lf 720660608143589402) (lf 13221568645)) (node (lf 35736342732825) (lf 1026927928967725100) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 98415686221836) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 891787497707962376) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927837191354310790) (lf 3244315) (lf 882793493264105504) (lf 927837191354310790)) (node (lf 22542605918217) (lf 702645114417414168) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241696) (lf 846764694902824992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266394310) (lf 6936642381429482881036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7895918115861830975622) (lf 3162451) (lf 8191237171017337569328) (lf 7895918115861830975622)) (node (lf 12819226767) (lf 7895918118056491204636) (lf 12819226767) (lf 12819226767)) (node (lf 1695939) (lf 107764152664132) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 127552744914956) (lf 1007733) (lf 1007733))) (node (node (lf 103914386186389) (lf 107214867136570) (lf 8781650085962545086532) (lf 103914386186389)) (node (lf 1515699) (lf 9371783753541599313964) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 1112519964743286878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 141304358772929) (lf 8560136011600552755226) (lf 13355786375)) (node (lf 88521223381137) (lf 1008913530995081268) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665325) (lf 846754799298174990) (lf 103916399665325) (lf 103916399665325)) (node (lf 12987084341976450695248) (lf 8117414143935113560072) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1204243) (lf 3408169) (lf 1153009474127659040) (lf 1204243)) (node (lf 128105521160329) (lf 783713206245113886) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197695665) (lf 107764152565796) (lf 141300197695665) (lf 141300197695665)) (node (lf 860201) (lf 6493974566855176880140) (lf 860201) (lf 860201))) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 130853695766576) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 7084333436405832597532) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 999907975236206643) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 84671925010446) (lf 2023635) (lf 2023635))) (node (node (lf 8117288054694580748428) (lf 878307490654584856) (lf 9445723866517553774662) (lf 8117288054694580748428)) (node (lf 3825639465) (lf 9371954901322555981888) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 9445363544462503018504) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227619420) (lf 8117288049742616723476) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 286739) (lf 139104664395965) (lf 7305793440084505690132) (lf 286739)) (node (lf 88521357615247) (lf 1144021518205829148) (lf 130856648556636) (lf 88521357615247)) (node (lf 1531963) (lf 792708304630841352) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 81372987424776) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 756688309946753156) (lf 3260681) (lf 1153006175592775706) (lf 756688309946753156)) (node (lf 1859747) (lf 1144021520621748288) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 9932529684) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 999873890375827464) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371454885892) (lf 3359035) (lf 12616957988) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 837768496401563700) (lf 12685025453) (lf 12685025453)) (node (lf 125908377182341) (lf 1112496871911751728) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 981886983818403986) (lf 3424627) (lf 127555966140476) (lf 981886983818403986)) (node (lf 1482931) (lf 8264916051025648255006) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 127550328799283) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114405) (lf 7231970431693979353102) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 872488965) (lf 9445881521099734106334) (lf 1071938082557263892) (lf 872488965)) (node (lf 8191075032088930599054) (lf 1008913530189774888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026805) (lf 999897532694511624) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 7231844327605877866504) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9961448981879698046982) (lf 3227925) (lf 792721500716531744) (lf 9961448981879698046982)) (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 135800021450778) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 9445777875628221857800) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5838675991) (lf 3227973) (lf 14764703780) (lf 5838675991)) (node (lf 11142328850567662002214) (lf 5829873772398985314328) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7047094343) (lf 12616958003) (lf 7047094343) (lf 7047094343)) (node (lf 7449944145) (lf 108861046964236) (lf 7449944145) (lf 7449944145))) (node (node (lf 33537319477261) (lf 3441021) (lf 999906875724660804) (lf 33537319477261)) (node (lf 9002857885867424759956) (lf 9298275998224501112872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 15972810803) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023639) (lf 990869989521752078) (lf 2023639) (lf 2023639)))) (node (node (node (lf 882786900221427845) (lf 70926889590849) (lf 84667764342810) (lf 882786900221427845)) (node (lf 10625756967207516225564) (lf 878300895061114926) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33538661785629) (lf 135799081926668) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 999873890375467016) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 88520417992841) (lf 3178785) (lf 8560172043696106668064) (lf 88520417992841)) (node (lf 31338833158153) (lf 711654512695427100) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421857) (lf 87966299349024) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 8117234002149041668108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 31338296188949) (lf 3408215) (lf 8117459201921619902512) (lf 31338296188949)) (node (lf 131404458745999) (lf 7084306414808068325404) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1044942877702815812) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 8560280119092047478796) (lf 1007715) (lf 1007715))) (node (node (lf 121508719730843) (lf 123158389719136) (lf 9445804930211334963268) (lf 121508719730843)) (node (lf 2023609) (lf 8265105209906579554348) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 1153052355081388083) (lf 8255152219) (lf 8255152219)) (node (lf 8255266875) (lf 6936669407425293664276) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355901063) (lf 141303956119745) (lf 107762474844186) (lf 13355901063)) (node (lf 123705863938193) (lf 1135014320561684532) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 98415820800014) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345490653) (lf 882780299124572168) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5570256915) (lf 3408175) (lf 130852622024736) (lf 5570256915)) (node (lf 1044936279962468488) (lf 1116979578671136798) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9445602264933595545776) (lf 5369126948) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899561) (lf 720652911562194956) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 828750302635278472) (lf 3514795) (lf 8781641067768174051376) (lf 828750302635278472)) (node (lf 97318524493969) (lf 9371756723147742019612) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714383) (lf 1112516664597741638) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371))) (node (node (lf 8117414157133615890572) (lf 1116999920173121560) (lf 14764703824) (lf 8117414157133615890572)) (node (lf 4362543129) (lf 135800423866400) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 639585916293333000) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 81369229459476) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1106053) (lf 70927023726687) (lf 8560172037099036901396) (lf 1106053)) (node (lf 122606352326807) (lf 954870333990141982) (lf 140752387571806) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 882803942382665736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 693629111821877256) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1155085) (lf 3260685) (lf 130852219371546) (lf 1155085)) (node (lf 55528357437477) (lf 1035944475614822484) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 1044916484390150164) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 120955406614536) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 117108525703317) (lf 3195197) (lf 990899676335603748) (lf 117108525703317)) (node (lf 1548461) (lf 1026919680751468596) (lf 1548461) (lf 1548461)) (node (lf 1026937276495052932) (lf 135801497845808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 103363488743436) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236557) (lf 3375481) (lf 8781641074365243818044) (lf 18143888236557)) (node (lf 1482805) (lf 9371954882630858309662) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 130853897093200) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 882783597659455502) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 127553281785876) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 1071931485487259656) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 8117288043145546956808) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 81605370723245044522893318) (lf 3227927) (lf 8560081971703559094304) (lf 81605370723245044522893318)) (node (lf 15503532199) (lf 1117018065000661092) (lf 15503532199) (lf 15503532199)) (node (lf 35738356162593) (lf 990876586591281178) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118569510) (lf 639588118269378572) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10268893331) (lf 3162439) (lf 17180917796) (lf 10268893331)) (node (lf 11879702671) (lf 6346436649659320827928) (lf 11879702671) (lf 11879702671)) (node (lf 5436383241) (lf 990895278289027123) (lf 5436383241) (lf 5436383241)) (node (lf 7449747505) (lf 9395896332) (lf 7449747505) (lf 7449747505))) (node (node (lf 51129237020685) (lf 3441023) (lf 120959433146436) (lf 51129237020685)) (node (lf 516153) (lf 7084360466799689891884) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 1044956066809086003) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 1152999578523009038) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1543626759) (lf 8658034753) (lf 7305703371390492999706) (lf 1543626759)) (node (lf 88521357631633) (lf 1026927929101942830) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899919687724) (lf 999897532962947084) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 53332690051105) (lf 7305703361494888349704) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 97316510998665) (lf 3178789) (lf 8117459193125526880288) (lf 97316510998665)) (node (lf 89464347826474012186542088) (lf 810733704497758236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197744801) (lf 990879885126164512) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032807) (lf 6493947545257412608012) (lf 8121032807) (lf 8121032807))) (node (node (lf 10330428900450345598984) (lf 3195229) (lf 11811815472) (lf 10330428900450345598984)) (node (lf 3288719405) (lf 6862963500321660567580) (lf 3288719405) (lf 3288719405)) (node (lf 5436465167) (lf 1153057307447263300) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 5903624714399380570126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914654638221) (lf 138551552508028) (lf 1071965570347958342) (lf 103914654638221)) (node (lf 1564839) (lf 9372080991117006307372) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 6936606350433440595976) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 84672327663636) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1677795335) (lf 1157564759124213952) (lf 8781532969282489057306) (lf 1677795335)) (node (lf 123708011454617) (lf 1008913531397734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 12013649934) (lf 106115557073053) (lf 106115557073053)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 14161191059) (lf 3309873) (lf 9445732852826087604256) (lf 14161191059)) (node (lf 12550774947) (lf 810740301567524904) (lf 12550774947) (lf 12550774947)) (node (lf 9445602263833815416992) (lf 2023460) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1117020816129425576) (lf 8781370831999322030092) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 85231410240267290920763402) (lf 3539301) (lf 7305793462074738245692) (lf 85231410240267290920763402)) (node (lf 106114751766673) (lf 8265006121918684200988) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1153030364848504883) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 87970459942926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022421519) (lf 878296495806578716) (lf 17180917840) (lf 18144022421519)) (node (lf 8120639513) (lf 135804450734131) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 639585919246123016) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768189) (lf 7305703368091958116372) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1204359) (lf 141304358985967) (lf 108861583835156) (lf 1204359)) (node (lf 87421577519247) (lf 1116999920575774750) (lf 8560289170271767347292) (lf 87421577519247)) (node (lf 12685107355) (lf 74772159815688) (lf 12685107355) (lf 12685107355)) (node (lf 1826911) (lf 693629114774667272) (lf 1826911) (lf 1826911))) (node (node (lf 9887652997285959254020) (lf 3211535) (lf 8560289133987883630618) (lf 9887652997285959254020)) (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575611) (lf 720660606197432346) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425541) (lf 140746616209416) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 13288128548) (lf 6641530511650192507012)) (node (lf 11879686285) (lf 864793392700719162) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575865442498) (lf 16577331248) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 69826438324271) (lf 7305793435686459179020) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 33537051025429) (lf 3473785) (lf 108864805060676) (lf 33537051025429)) (node (lf 64325524299813) (lf 8264952085320225423400) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 14765416540) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 8560172033800502018062) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630683653) (lf 8658083961) (lf 8560289130689348747284) (lf 4630683653)) (node (lf 53328528793629) (lf 878307491996762156) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 806225706555179020) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 9445453616455050592264) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 783713206245908614) (lf 3490073) (lf 8117414157129253093408) (lf 783713206245908614)) (node (lf 15503515783) (lf 1135033563021803622) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 1071941381091909658) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10671546515) (lf 3195211) (lf 7305793455477668479024) (lf 10671546515)) (node (lf 131404458762415) (lf 9371720692151699734552) (lf 131404458762415) (lf 131404458762415)) (node (lf 745551) (lf 1112516663926652988) (lf 745551) (lf 745551)) (node (lf 8657707057) (lf 1071933684510752780) (lf 8657707057) (lf 8657707057))) (node (node (lf 88521223397517) (lf 107213659177000) (lf 140750642741316) (lf 88521223397517)) (node (lf 417815) (lf 9297969755648862617644) (lf 417815) (lf 417815)) (node (lf 122609976533143) (lf 1044957166320730163) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360888) (lf 130851414065166) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4765048839) (lf 141304359002337) (lf 8781442897289941483546) (lf 4765048839)) (node (lf 123705863954585) (lf 878304193998700596) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 1112477078420455438) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010313297) (lf 8560081958509419560968) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 792713258540826760) (lf 3309861) (lf 10738073632) (lf 792713258540826760)) (node (lf 128104447402121) (lf 1008892088102420508) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557105825) (lf 96760446189604) (lf 106115557105825) (lf 106115557105825)) (node (lf 860261) (lf 84671790792716) (lf 860261) (lf 860261))) (node (node (lf 88520954912905) (lf 3342685) (lf 1071953475720052784) (lf 88520954912905)) (node (lf 3288703017) (lf 8486276978811053899804) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 13288128563) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 8559955861018387841038) (lf 2007251) (lf 2007251))) (node (node (lf 121506572181645) (lf 878296495538143256) (lf 130855172161606) (lf 121506572181645)) (node (lf 2023575) (lf 9371954894725486215220) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 76974940848136) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 7231844334202947633172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92918464454789) (lf 3195139) (lf 8117459189826991996954) (lf 92918464454789)) (node (lf 8265006124671624773784) (lf 1144021520219095098) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971885) (lf 806229005626982420) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589652128) (lf 108860778528776) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 1220629) (lf 3473717) (lf 882802288551657508) (lf 1220629)) (node (lf 12483674284) (lf 1134999474738790440) (lf 12483674284) (lf 12483674284)) (node (lf 811075) (lf 127555362160676) (lf 811075) (lf 811075)) (node (lf 8255299691) (lf 9395535884) (lf 8255299691) (lf 8255299691))) (node (node (lf 85232590957989897410068490) (lf 3391851) (lf 8781532987974186729532) (lf 85232590957989897410068490)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 2023504) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 882783596853886990) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030448159) (lf 878307490923020316) (lf 1153042459476590672) (lf 52231030448159)) (node (lf 16711622837) (lf 666607515064238088) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 8781289765007005958152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050869) (lf 8560081965106489327636) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 155655) (lf 141304224522429) (lf 8117414150532183326740) (lf 155655)) (node (lf 52231030431759) (lf 1035935127148740636) (lf 1153049056546455632) (lf 52231030431759)) (node (lf 16711622825) (lf 74770213535752) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 6936642379230459625480) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 756683911430455428) (lf 3178761) (lf 999883785980477466) (lf 756683911430455428)) (node (lf 2617548835) (lf 1035935129564659776) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 891811142442729492) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 9445624753240890982408) (lf 15369789603) (lf 15369789603))) (node (node (lf 83417800140907063963435012) (lf 3424567) (lf 1071953475719790628) (lf 83417800140907063963435012)) (node (lf 26941055082509) (lf 1116987275252531244) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 882802288551682096) (lf 1613893) (lf 1613893)) (node (lf 1867948) (lf 792710505600253964) (lf 1867948) (lf 1867948))) (node (node (lf 837756402579759250) (lf 3482023) (lf 12617121852) (lf 837756402579759250)) (node (lf 483379) (lf 6641602572536254922782) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 122057803939920) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 96766553096206) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597603) (lf 141304358756543) (lf 990873288056635412) (lf 1597603)) (node (lf 122606218043535) (lf 878304193193394216) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845856923) (lf 9127780360) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186958) (lf 720650709586149384) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 94568470151309) (lf 3391763) (lf 10737713184) (lf 94568470151309)) (node (lf 1368103) (lf 1026943873429831776) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 891811142845382682) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004484) (lf 8781650052977196253192) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 122052099571748) (lf 7822230220957885309060)) (node (lf 61026049777679) (lf 1135012668878323776) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399685) (lf 882808893070671932) (lf 5436399685) (lf 5436399685)) (node (lf 139654017433774) (lf 8781532961585907662860) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 18143888187405) (lf 3375485) (lf 9445624786226239815748) (lf 18143888187405)) (node (lf 134702859460757) (lf 9298167911833444024360) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 15570722920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2040055) (lf 8191246159524894654478) (lf 2040055) (lf 2040055)))) (node (node (node (lf 10000375941) (lf 70927023611969) (lf 87971265249306) (lf 10000375941)) (node (lf 53328528777241) (lf 1116999921515298860) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221912093) (lf 882803942651101196) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 74772159692808) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 79724190736521) (lf 3277083) (lf 107762877497376) (lf 79724190736521)) (node (lf 31339370061861) (lf 756688309945958424) (lf 31339370061861) (lf 31339370061861)) (node (lf 96718788228421268288176160) (lf 1112496870838009888) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1253401) (lf 3391829) (lf 8560172052492199690288) (lf 1253401)) (node (lf 16040583343) (lf 8264852999531353325596) (lf 16040583343) (lf 16040583343)) (node (lf 1794255) (lf 135802840023108) (lf 1794255) (lf 1794255)) (node (lf 958563) (lf 130851279847436) (lf 958563) (lf 958563))) (node (node (lf 121506572230805) (lf 107215269789760) (lf 9445732872617296904260) (lf 121506572230805)) (node (lf 1564857) (lf 8265006130714777223212) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 1071984262045827123) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8781695092272004923406) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 141304224751841) (lf 8781496940485470027802) (lf 10134610055)) (node (lf 106113677893785) (lf 1026927929504596020) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665309) (lf 846775145766289422) (lf 103916399665309) (lf 103916399665309)) (node (lf 12987084341976450695200) (lf 8191201120230085984264) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 1543675923) (lf 3424553) (lf 120957017227296) (lf 1543675923)) (node (lf 828759099802173576) (lf 810734804009386014) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197695649) (lf 135802839924772) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 6936696424625011425292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 720660063086346376) (lf 3342687) (lf 140749300564016) (lf 720660063086346376)) (node (lf 106114751783085) (lf 6862999529118679597084) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 999907980940656710) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 8559982882616152113166) (lf 2023603) (lf 2023603))) (node (node (lf 8117414157133615939732) (lf 954870333587488792) (lf 8560289158177139441734) (lf 8117414157133615939732)) (node (lf 3825639449) (lf 9372062987713613070400) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 5460875831733246869512) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025499227619388) (lf 792714901499183124) (lf 14020102025499227619388) (lf 14020102025499227619388))))) (node (node (node (node (lf 548883) (lf 16980353213) (lf 882786896194338836) (lf 548883)) (node (lf 105014166282395) (lf 878296495940796446) (lf 140752253354076) (lf 105014166282395)) (node (lf 34638710399003) (lf 806241099449761800) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218653) (lf 8117233999950018412552) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 106507) (lf 3178765) (lf 120956614574106) (lf 106507)) (node (lf 29139809902627) (lf 963886881576763476) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592303) (lf 12013699092) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 1044909887320621064) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83418980840616371656237060) (lf 3391803) (lf 891820483057057828) (lf 83418980840616371656237060)) (node (lf 11879686285) (lf 864790094165835828) (lf 11879686285) (lf 11879686285)) (node (lf 125358554259650) (lf 891809487940640816) (lf 125358554259650) (lf 125358554259650)) (node (lf 8523735147) (lf 8781442889593360089100) (lf 8523735147) (lf 8523735147))) (node (node (lf 981886983952621714) (lf 3506547) (lf 130854501072956) (lf 981886983952621714)) (node (lf 1532083) (lf 9371720695450234617886) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 127555362160720) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114389) (lf 103363622961166) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1409359877) (lf 9445881521099734106302) (lf 1153002877057892372) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 1026927928699289640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026797) (lf 1044909887320383496) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424395685918) (lf 7305631303900850290696) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 9961593097067773902854) (lf 3277077) (lf 96767761055776) (lf 9961593097067773902854)) (node (lf 88859811084653856798556166) (lf 1144037459110920203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 10335182874) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798918) (lf 9445804897225986129928) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2080563219) (lf 3260741) (lf 14898937892) (lf 2080563219)) (node (lf 11142328850567662002190) (lf 6641530511643681980440) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436399625) (lf 12617932860) (lf 5436399625) (lf 5436399625)) (node (lf 7449944113) (lf 8117459182130410602508) (lf 7449944113) (lf 7449944113))) (node (node (lf 51129505521677) (lf 3539325) (lf 1044942872669454404) (lf 51129505521677)) (node (lf 1098979476296319124) (lf 9372080988917983051816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269653250196) (lf 15973376110) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259515496) (lf 999877188910710798) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1105927) (lf 8658067553) (lf 10335059994) (lf 1105927)) (node (lf 10625756967207516225560) (lf 878307492130979886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810925) (lf 12013633548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1071931485487136776) (lf 1843297) (lf 1843297))) (node (node (lf 97316511015049) (lf 3211553) (lf 8781532972581023940640) (lf 97316511015049)) (node (lf 57727112224777) (lf 756690508969213980) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744829) (lf 98417028759584) (lf 141300197744829) (lf 141300197744829)) (node (lf 1908841) (lf 8191020978444014092300) (lf 1908841) (lf 1908841))) (node (node (lf 31338296188937) (lf 3424599) (lf 8191246178216592326704) (lf 31338296188937)) (node (lf 8781505959783715618958) (lf 7822176177757792567324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 1112516664463523908) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 8781641047976964751372) (lf 1007699) (lf 1007699))) (node (node (lf 88521223348365) (lf 125357412974692) (lf 13288210502) (lf 88521223348365)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 5239505895649074839560) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 7231817312605183361044) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 1157564759124410592) (lf 8117450182627737239578) (lf 13356032135)) (node (lf 123708011454621) (lf 1144021519816441908) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 78073312182286) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212065) (lf 107761266884616) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 82814444134824463330082835) (lf 3440943) (lf 140748226822176) (lf 82814444134824463330082835)) (node (lf 1044936280432255112) (lf 1134993977180651550) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 9445602264933595545760) (lf 12013142052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080093924) (lf 87970325725196) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 828750302635262088) (lf 3342691) (lf 8560289146082511536176) (lf 828750302635262088)) (node (lf 106114751783057) (lf 7084387479601361141788) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978770998018190) (lf 1071965570347876403) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1859795) (lf 6936696425724523053070) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 14898937936) (lf 1302559)) (node (lf 8120705081) (lf 16576307236) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 6936615357632695353352) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824769596) (lf 9932406804) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 8781532965983954173972) (lf 1204357)) (node (lf 105014166282383) (lf 963877533244899358) (lf 130857453863016) (lf 105014166282383)) (node (lf 11585104751532957909018) (lf 1112496869227397128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135030266232520860) (lf 6936669400828223897608) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 1206980094170578948) (lf 3293453) (lf 140747824168986) (lf 1206980094170578948)) (node (lf 55528894308389) (lf 1117009268907638868) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1044933529773604884) (lf 8523341883) (lf 8523341883)) (node (lf 13134550210374361710628) (lf 122054918258696) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 117108257235077) (lf 3277117) (lf 1071964470836232228) (lf 117108257235077)) (node (lf 1417357) (lf 1035926880006225972) (lf 1417357) (lf 1417357)) (node (lf 1630279) (lf 11811577904) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 8117414146134136815628) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477275) (lf 3408249) (lf 8560289152679581302844) (lf 33537319477275)) (node (lf 33538930286629) (lf 6641602578033813061672) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 135805658841168) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483134469) (lf 2105473) (lf 130851816718356) (lf 2483134469)) (node (lf 1318945) (lf 878297596391964716) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 1071955126732570632) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 8191075019440519381000) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 96216999387271) (lf 3375385) (lf 8781442900588476366880) (lf 96216999387271)) (node (lf 11745419427) (lf 1135032463510175844) (lf 11745419427) (lf 11745419427)) (node (lf 35738222010417) (lf 999897533902471194) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407277777123) (lf 78074720927756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10671562903) (lf 3375433) (lf 1044957166320730148) (lf 10671562903)) (node (lf 16040468655) (lf 7822176175558769311768) (lf 16040468655) (lf 16040468655)) (node (lf 7046995977) (lf 999902483382517820) (lf 7046995977) (lf 7046995977)) (node (lf 8657903697) (lf 990868890010124300) (lf 8657903697) (lf 8657903697))) (node (node (lf 51131384569877) (lf 107212585435160) (lf 122058944790596) (lf 51131384569877)) (node (lf 466983) (lf 7822230229749414133804) (lf 466983) (lf 466983)) (node (lf 12618104419007622332438) (lf 1044956067815817308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956283625) (lf 120955809267726) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617368583) (lf 70926620958785) (lf 792718202181648410) (lf 2617368583)) (node (lf 106113677910173) (lf 1116999921649516590) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919687708) (lf 1044933529236733964) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 70925010329681) (lf 792708306576998408) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 97317584773261) (lf 3195173) (lf 8191246169420499304480) (lf 97317584773261)) (node (lf 89464347826477860678582280) (lf 837755302262030364) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115557171377) (lf 1112516662047604768) (lf 106115557171377) (lf 106115557171377)) (node (lf 860263) (lf 6936669403027247153164) (lf 860263) (lf 860263))) (node (node (lf 88520954929301) (lf 3244381) (lf 990888681219424304) (lf 88520954929301)) (node (lf 35737416622121) (lf 7084324429206577840156) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 108863664291910) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 7305577264003856629774) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 139651064135806) (lf 120959567364166) (lf 121506840682637)) (node (lf 1564823) (lf 9371954891426951331886) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 7231754255613330292744) (lf 8255135771) (lf 8255135771)) (node (lf 17114816699) (lf 8117261028144852451348) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2751668233) (lf 1157564758855778496) (lf 9445615755937240875034) (lf 2751668233)) (node (lf 123708011454609) (lf 1026927929907249210) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472877) (lf 16577052686) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709958095008) (lf 8781532959386884407304) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403111059) (lf 3375413) (lf 8781695102167609573408) (lf 10403111059)) (node (lf 12550791331) (lf 864783497096069160) (lf 12550791331) (lf 12550791331)) (node (lf 565315) (lf 120952453488676) (lf 565315) (lf 565315)) (node (lf 136355080093864) (lf 792710503452672012) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 85232590831888008332066826) (lf 3359079) (lf 107764756545596) (lf 85232590831888008332066826)) (node (lf 106114751733905) (lf 8412580074508629049372) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 655411) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8117288046444081840142) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165847) (lf 878297595318222876) (lf 999920069864292432) (lf 52229017165847)) (node (lf 12953526453) (lf 806221308240166920) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 78074452492296) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 792714903646765076) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1335431) (lf 141304358985951) (lf 8117459186528457113620) (lf 1335431)) (node (lf 122606218076311) (lf 1135014319085289502) (lf 8781695135152958406748) (lf 122606218076311)) (node (lf 16845873339) (lf 98415418146824) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701911) (lf 84671522357256) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 95117487743109) (lf 3244303) (lf 8781695098869074690074) (lf 95117487743109)) (node (lf 88255274378863047984037892) (lf 1026938375871692886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 84665818185754) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 8191345235418162102280) (lf 15369789637) (lf 15369789637))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 999907975236206628) (lf 7822122132367603810436)) (node (lf 12684992653) (lf 1035930178541109306) (lf 12684992653) (lf 12684992653)) (node (lf 963883583311200390) (lf 990888681219186736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203773452463) (lf 882782498147827724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237069845) (lf 3506553) (lf 8117459212916736180292) (lf 51129237069845)) (node (lf 93091568025198314593337380) (lf 7084387486198430908456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 14764925020) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 8781532962685419290638) (lf 991351) (lf 991351)))) (node (node (node (lf 4630814725) (lf 70927023808609) (lf 8781695095570539806740) (lf 4630814725)) (node (lf 35736342749209) (lf 954870334929666092) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 666609718650896396) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 792708304429416456) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 927828394321764486) (lf 3522841) (lf 8560136014899087638560) (lf 927828394321764486)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567457) (lf 1153006175592538138) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608413863) (lf 5903624713299868942348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14429642899) (lf 3244363) (lf 882802289357127728) (lf 14429642899)) (node (lf 131403519221903) (lf 8265006119719660945432) (lf 131403519221903) (lf 131403519221903)) (node (lf 647179) (lf 1071960072789655603) (lf 647179) (lf 647179)) (node (lf 1657395038999347280) (lf 1152998479011381260) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 103914654638235) (lf 107213927612460) (lf 8560280149878373056580) (lf 103914654638235)) (node (lf 516119) (lf 9371756731943835041836) (lf 516119) (lf 516119)) (node (lf 1108007568553951430) (lf 1044957171353976926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 140747018862606) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 9597689991) (lf 141304359002305) (lf 7231970438291049119770) (lf 9597689991)) (node (lf 106113677910161) (lf 878307492533633076) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187757) (lf 78068748419086) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555735073) (lf 8781442887394336833544) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 792721505079378060) (lf 3326245) (lf 990879885126402080) (lf 792721505079378060)) (node (lf 101716705222793) (lf 1134992877669023772) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 98418102239268) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258153) (lf 8117261023746805940236) (lf 7047258153) (lf 7047258153))) (node (node (lf 101715631349909) (lf 3162463) (lf 120958090969136) (lf 101715631349909)) (node (lf 4362477613) (lf 9150359765465805717532) (lf 4362477613) (lf 4362477613)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 6493947546356924235790) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730837) (lf 878297595049787416) (lf 140750776959046) (lf 121508719730837)) (node (lf 9076653869361316282518) (lf 9371954898024021098554) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 8117197971152999383048) (lf 14832853147) (lf 14832853147)) (node (lf 68727731888189) (lf 7305631310497920057364) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 92919001325701) (lf 3227907) (lf 8191246166121964421146) (lf 92919001325701)) (node (lf 8265006124671624773776) (lf 954870336271843392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905971869) (lf 98416223092756) (lf 139100905971869) (lf 139100905971869)) (node (lf 1859683) (lf 8117459179931387346952) (lf 1859683) (lf 1859683))) (node (node (lf 29139004497941) (lf 3506485) (lf 891809487940616228) (lf 29139004497941)) (node (lf 12483657890) (lf 810742500590780460) (lf 12483657890) (lf 12483657890)) (node (lf 1614019) (lf 130849266098212) (lf 1614019) (lf 1614019)) (node (lf 1630370142700265570) (lf 1044912086343516172) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 102815008792731) (lf 3285391) (lf 108864268189756) (lf 102815008792731)) (node (lf 864788446912512144) (lf 8265105201110486532124) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916691) (lf 120952453726259) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 78070694576142) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 954870333855924252) (lf 1044957166320730192) (lf 17044242358287)) (node (lf 12953526441) (lf 806225706286743560) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 9445372551661757775880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 8781442893991406600212) (lf 141304224719069) (lf 141304224719069)))))))
set_option maxRecDepth 524288 in
private def p37655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20941a6872688530e3c2538428a75f4ebc0d6819703623b7a9d8c349247d4ebe9d781b9034a3b4a9d7cef1034241229d6c38f0851170e3d685c2a7570e540914979933625e29d4c57b0ee9262e4c58754a74f011c0e180f302494e96206938786924e1a9d1c1971db54d961a49364a743065c0d48fd2a73f079c051539d8b0e1862455c9a511554e6e44a88d104a124e64cd8938a7331eb40a185c2a72f0434456c99311594e564cc8968918323044d18928929f266c4a75393851a00a29c8c8c1134623329c7c05f018e03029c6c3490e4d4b7e2ec92dea717017c02080c7010d234e48e88d2a71312ec12653878602007c062538581ca04329c1c40d06014e062f1854aa6ff00942a5537d881a0bfa9bdc5e503154de61468300a68719c49a1537790461c9a9bac7950ee94dce2828774a6e306f40514915934a24529b7c40109d54db632985fca6170ffc276453f8a7e14f4985536b82ba02129b4c5870bfd245e4bf89169133247444c48d192fe23429b3c9a512a94d9618080270a954d8e02f80e2a6c317643368648a6bf017c06380bea6bb03cc5cf535b80be033405f53598bca06229abc02d01314d563d687a90c994d4e3d687a90c854d461e887710d8d4d3e35d8724a69b03449a5c33f01814d2620e818aa68f065498f80e9260d231e4bf88c6a68b197c9065343904619229a0c045011120063fa88010ee94cfe0328520a67b135427383dea6770e4c1c88028a6730b2414d53378c9648fa99ad2090cbe43a2999c16301094cc635d8520a65f0d2406048f592ca23d2996c52723bd4cae00b80a8a653140492183df0a42148c15885630052160c2e05327a64a0b741ef532585ca4c8e0b08088a643012c2cf8510a63f023c01a81a7012d4b0e0438085080a05a2325c213042e0f7a323c64b0a8e191a09fc13f0b81226e3d484a9258520c63d488308f8b1f143d0883b0e2e205a089c38d02260fec1d648879136268c4434ee59dca068c858531d87960f1c11a52df8cde185a4a1c9430a85222e4c9888a93634b7c4d8526d8f4e49b298dd2c507414c66204926c882b0e1c0b98414a62f0f2c1e3822aa62b26cc4d853138baa080c0bb531187ae13ca987c26f09e14c3613584f0a61703a40bb5309a6060262495c9a512554c1e0bb9305a49e223a981c899123a24ca980c3db045524964928927135d23ee4cd88faa5ff040c1d0490d9366243297ec2b50d914bee1eb8164a5f31a6c3ba52f7826215dc2db52f584620e82960c7a7080e4b023dec7a70dda1ef2979c4ad0e49252e3cf877d248e1ed496f894aa5e31e5c1d752ef836e3b7a480c2a9130d220e441890087430e141d052ed8f521f3c41649479356251a975c19f20854ba61c6847307ee1e5c1d652df936626524c3c3f30f3e4b7a474c98711d14b9e08285f302e63f5a972c9231333266c4cc52e38f262042970c881133d0ec61c683b0a5bf0b5c3da92dd91d2261c4ce52db87e61e7c1c2877f05261ed41cf823191f2265a116c22d07ae08c296cc19f1da54b5e12592d591224b4e4d288ce9f9b3f340d19006a5a31e5c40852cf91062492966d09b1e9a065487852cb8f4e1e3496383c90f79262645b8150910b22144c48754a5934ad445b52c78d0a1b22962c92111f326ac47c52c38fae20c2481c88512060f0a473c99b11cd25de4d98976a5831e2c3de4985930e26127e4c1af1f914afe3b683de91770fc416b815511d2261c45d52bd8f360eba95dc527183522f60d181951fc9220644088bca5730e3c3d487d70ee90eae1c683aa875f0e341d752b78f8e104e1c38412a56b26cc4a552b38f9e20ba958c13502d522be4bf88ae973f177c0c443a9871a0ea25cdcb4d173610dc5cf52af8f5a04ec2bd85c0a55b1e9c3c69290a51b1e9c94644f58f560ae434486c682df1d643b585a882cf05bc1e5816689e313d41e384f0a557200c43c8613080e1e3c3e052a983a6167c30a52a784224a960798188a547012405152a190ca128c418529f839e4a7602380a2a537139426983de925b264c496529987aa13b294bc04703ba028a94ac0490a254a4e1e188ef1336241a290c5010a4116be02480a48b4f169c3ae85ae85df1d643b585a485d70bac1e482eea523101c3e0528f823216aa946c4090f814a2e05f80c1010e02140a184ab080a490a944c1910c314a1e19b8724a50b17f4941c895250325fc4ac527f851a1dd293ec3170e0d49ee0ae811ca4f324c446ec96511b949de2f08774a4eb106c1078186a4e70c940585271862e1c22937c5e50a95492e01b924b0133023c04c526d8f161efa058c091016149ae01f82cb0d1e0a7a934c3350181499e00f801924cb0b8c0435263810e0214930c40505d1497e20084f2a4bb26ac4c54935934624d292dc3c311ee26cc48152598296092a92bc0590161491625787cf2489495644792539346226a928c15b07bd493e4d188c0a49b230c4d2889ca4970a7c924c89311b3264c46c496b92da25aa923c5770b6949163d4863b10ba20c2921c7ab056a0f7a920c4a90fae10a291fc56d018948f6202813b0b8648bc0b5856300ca148291dc4910486132291cc7a90e3e48de15d86cca46b1c54156832ca4670ad4363523187c60e1414c8441073d48be09d85c0a45b0b8416d83dea45701b4292522987c610b426152278d021ac23d7c79f0f5d) (ReplayFast.packedGroup 6 0x50cc98c8511010e057434f86a305b21b1c4c75469913a224404d5457a8ae1c0aa33c7dd0e05519643c887728c71f3c41a546181820954062545f89521f5c41a52f98d424be2a2ec6850d8d516e42d8810a8b32364449809ca8af1f742ff5455a75a1f4c384540d8ac250322a1c8c70a85514e3468706a8a303940bd544f8b9e05eaa26c5c90bf549460b19250a89716f40a254499266511e44c8096931f263c2915445894a4eb2a21c1830bce17a493f82fea8831a9438587950a2950fe274867106fa0e0419989b302b60854a05543d8f2a2042a1dc5d92873158c2a554378d461c1aa1ac70b0c221452460c8c1285d50ce0328084a863208c390542f81d2067c0bb542d8fb210a2a15c13d028200a2a14d253015d509e46388a1015d50960748176a84716ac30c48c191824fcaa10c30f2791507e35d851ca4df15a4937541b8076506aa0ed24d0169506e152810d0d1a50662c38514a82f0194014537d81d2173c0489417064202c444e88c300264ed4142937ca82f0bec17e8285081a21fc462817aa7070a149c154158d1a0a7aa09c3fb075550464a985faa81f035c18785aea81b0144939540b89d20a0606c8280a81306ec952540786660f7aa02c0d905c60dfaa01c7290c8e500635485b10a354ffe2e78178a7fb166c3ba53fb89d20dfa9fcc1b5006a02729fbc04b0a294a2e0dd928aa7eb006417d497b8bca25ea9f9c58f0a154fc64118874a7df056c4d953ed808a4fae0328086a7bb161c2fd53bba49e173c0bd800f11694ed62e780e902f54ece26893dca71b00b404b534f82ba4ed29a3c04b0b3e14529a1c565269d4cc62ea898ca64f0144057415f82ae057c1ef53258aca147a989c0d1067e15b40614291852221ea97bc05101614a3e2b3806b01894a2e079811ea48f1af415f523d864a495a914c20312de489e00380ae93670b6416f83de9357159c03580be9353014444792530161269620689a38ada4e1a4cdc043264d264e02f928a9323024c9a3498f8af648f24c6c035260d262e2b693b292fb010c992497b8ad24d0a4b9c7a525ed25be0499312917b066c45e496d8f3a4a3a40cc7a3244d1ace3d186b28d6b1e8c35a46af8f461aba358c7a30d61142e27b850a882f0e1c20b45b58f4a16d23d9c7a5248d1e7e3cf87b28f631e7c3d847b58f3e1ed22dbc7a50b6d1e863d0881890371e8440d48178f42205a28dc4f90a3505f6049817c82eb024c0ba417b812605ea0bcc09302f105de049817681670244059439f870a0e7a1d1c385074502b604880ac816b024405a40af812202ba4b2c48d2451025e04780968137023c04d409d811e02724afc1bb2775249e2b6938c923b15949984913924e244a45fc927117d24264cd8908914f266c453491b923a246a46fc91d11bd232648e88c89167247445948a5923a2292470c9a511c1004e4d2801291af269446b494992da25224a2c9ab1315241e4d5890681df26ac0774941935626a249fc9ab12e5243e4d5890e8dff26cc37f48eb936623aa465c9b3119524664b289188267264c099487f932621fa2bcc9a30af122d64d188b4855f268c157487b934621ea49ec9a312bd1d564c887549277263c3aa4909931a1d5237fc97b0dfd241e4be86fe8d0725bc3414579928a15e22a1c9410a85241649f854291c324f42a148b59276150a1e1c9090785229e48383c290fb24141e142af91c20aba099c8b5026503be45380ee802721f4009487f90fe004a43dc87b0025495e2ad809124ad4c660228512a5fb1e9c98c47c589361f122c1c7ab25f904fe2c1813ea5671ea495947bd880e1ef2965c6e725954b1e3d592c6a5431ea495052918f4e4a42292c5010a491476280851ca4571404915482d8f5220b241ac7a9106920be3d4882e8b0b140c2c247c18f4e1f023ddc7a70f75144627f851090671ea441940fb872603ea3dfc7a70f7d0eb61c683ac8d931eac36452378f5648da366c7ab0d991b163d586c4a4631e1c91852338f5648ca363c7ab0d8d1b2e3d586ca8a471404291451f8a02147a345c5050d15143e27f850e8a2b13fc28a522f8f5a48ba2dfc7ad0b7d17163d685c48b831eb42e0434b8ada0d2a9a8c76726a14c8627f9320a55b1bb4956529589fe4a529f4c0d112ff01ac2b3926892c725fc4b15307811e066c074930701394f9e01182f503194f962b2854aa78b17749e253e385be0b64107820b07bd4f862a386148a2713fc28953df867e1c929a5c56d26954f7627193d2a7b71f4c17f53d380c24f4a9ecc4d1067a0dfa9ebc0d703ae4f5618780a6a79f034c9e753d380c60f7a9e8c5690bb219bc32253cf83ae4f3602080a2a79707045cf408d85c6022e045801501194f2619b82faa4bb0f0c3aa925d12090d2e034834b01814f1e10e83dea78b176c3ba5241a4824e329d1c2e507bd411682281ad2745411677681a12089242e1e189271215230e4d288c2a7874f0c0d281b120894f0e86f819721094b4e1ff84ea92ab4b4c4aa53c18df21bdc34286cca08341047738ed703323c5a820d041032a06bc8315041a17a068c8204891934a22429dfc5030a954ef62609190a1330e3c9204f4b95062a3441f8a8892b325644bf892e9dc342647a581a51dc142660d081b921314eee106935c975f1f544184bad975a2e9c41f8baea7730d141ef53b780be4ed60218082a767)) (q (ReplayFast.packedGroup 6 0x3fcc0cd95feac073c2c76195ef1e0158062a483d300e24ceaaffd14512de3e0aafdc52f1d3157e6afc95fb2bfb14c474455fba39e57e629685391cf957de2a388630e4157d6074896eabe7461c7d8902b23fe57c607495ef833a25bea5e924d12dd57b6180937907224f126b3c71f10dd329e92b8c871ace529465355eb8a6614b48ce55e99af2579e6af85271a914e969e98088a70f1eb42ef85d9028608d4a169051879e12ac9bc93c49fe309f4acc93869f03177c82885d9226e171c2a3819103a6075c7f88eff006a03a404b888f249e5204a52817b03de4e947c055e580a250a6a14888eabc7489c0bb55e18346173c0bb55df836a5704aeed2830bf5129617f82fb094a0d0c1ef48e18b92154447055db8846109c41755d9807255eaaebc085010e0acc93055d5a5021802ae9c8150c59264e0228992aba34944041542f8b9e50baae7c31705fd57362b6935aab9725642ff491b92362572464c8c912b957260b083a50239020e06c80829147225c4518099000202baae3c41d2b8b0634ae1c02305fd570601a81b5012d56fe0d195bd8072025aa94c14b032603a408488a924a6493ca9455bb810a021c09b89b2ab7303cc20e818ca71f15b49c755b78eb21efaadac77b0f5d56ce29395b18a563a22ad7c7cf254318dc95055ad80524cec15b83deab5704a412081548fa31f442a555a9881205b2ad3c259017208caad2c49b102d0d361a682170185568e0fb814904955686ad080cf01a238caad0d0af019a3962acfc0651239567643b88750f164a42acdc77f0f69566624e93acab2f09bc23884eeab2b01ac2b380c0a5ff1e0c1f6844525fd4b863be815125c21e7a262c4910989564e3ab87650b5556460818150ab1f05fc214558d909a0fbc3cf92e50989562e3e78830a6db17249b655898bb215a42a555878002025a473c8e7135956163ee870891fb23a447e5539aa724a92ac1c7b125ca130aac0c04703ba02a29fec5a327f955fe024831d286b1a8ca1a557d805a55ee0d78096a86b50d405452a783764a9aabcc7a70de155de3519346aaeb21fc44955738b2e1dd243ec4e9070103be077887caae3200c3095497867e15b41a594970e0d55be2e788e0aadb00d404c556ba9761dd2478d25311e11a1e28086870d0a00a429185210ac604faab4c55f03f602caab3c563255d559635f83deaac7158c2905561a4a6551aaafc01d011155762f28232aab7151c05d92a4aab31e6c1d555578d1a55563ee870aaaa71f4c9d65551828e048aaa7c2c106f5553611380beaa971a143ba55498bc61784a97554780b2156c05755458c5216c428f5543864a02ca4c9c56700ca14844c9851eaa430104a9052738ac249caaa0c3e90f61239e47382d6aa7f493c0bb553d81d2540aa9dc7d7095220baa9cc4a7031954de4a087e6aa6b15ec2d4553383f61954a7655318bd2179ca97c69f0d4a1dd2a96d44d29c622944ae552b861e0382a94c0510a7d549e0f89326aa4b0c3c05455238092548606a951f861e0292a8ec6b72909546e346924aaa330e5414d551787be05849db526980be49a29d1c2dd274554560679514a823173ca818655249e5042a8ac33528e5544e2ec854aaa23157445a550f87f60eb2459c8b312b954362848a84a7730d049dc550b844e08a41ef544d8caa5132934c0cf24d154260e380f30319541e07a85b90b0954164d387e6aa0707cca80c5d502ed53fe258837880d3019c03483dea78f08849e354fd8ace14042a554fba722092aa7cc42307bd53de2e781f1284e05daa7ac16127a553ce48188e305ad53c601494ef8bbe03cc0c68b9f094e536c280854b292a0a342b18775046616642dd8584a7cb14049f254eda9c6092ca75c8d1114153a60ac83dea9cf01bc1ef54e38abe538a29fc1f10a7e02baa72c0e90211538e0fd80aea9c315a493785052909537e02c855b03e20654a6ec0af24aa025aa6dc8090b421862a6cc14b1589049e0938774a9af0bec17f82b329ab12941a754d38d464a52a68c2fb003202a2a67c04101a6028aa66c31701514f5606b93d4a9974c0c9f954c9812e22bc44a54c7860e0262345c28d0d150a46148810ca9231e44a4854c584062632a61c6a326315306a579256811b036404654bf86620beaa5ec55f040602caa5dc11d0f3a047a4c7c7d308510b664c782d8a97308642b5935a8c9703342b6834b0c964d6aa5bc54726b552d606694b380be4cbe2b6932ea96319cc30b534d8ada4d32a57c89d11220262a56c11d023e52ae3ce83aaa9531e6c1d854a786224f22a52c0e9033625baa51c28d0d4d52864018708a93f1aa4392549d8fba17e2a4dc3490601526627f854aa92f4b1c39254958bd2109c0c6549386221c1a443d40d110e01e2a3fc55f28fd52461fe87be824f03d42c24121824e005c090548f86220beaa46c3030131522e10680c4a9134f142a554878bce1dd2989c0d126260cfc1a582170426192c91684e306fd521638193bf90121fdc9e293bf0ee9520e1069408a903066ca12547f840602baa3ec311286d51ee020947981a651de18b80a4a6bf15b49af54758b1e0422a39c31105c60deaa38d25524ad51be448809ca8670114a1940839366020aa36c7fd0ee951ae4018702931f159406c8065008a50cc28880870a3e058c0ad92af265220ac19e872685b303640328501008a) (q (ReplayFast.packedGroup 6 0x3fdc8ac905700762bb610193068cff075c0e981d90322177c2ec85c70cfe32046499187192e329c8148fd304061b845764ca7806a027444b888f11ba493c6509127294a4132650c2cb07360a9264bd1ff205653148444c9383ae074c0c885df0bb2171c39d809b202a3e04449803f125a15cc28590351596040c5894c81996631dc39d901498ef14cc7dd467f98ee19fc7594c7799021cec8c38efb1e723b6c63b8ec895cf080c5734c819dfe3b8c7688f511e3231de101839b15cd30fe780839b1ded10462a385df023607640e981d7027a17647f88933066e31dc92082ff0606104233fceb50a663ae2208c60903b2074c0eb81910e0617642ef8c770642320469d839d1876104475a439d8bb2177c69d8c93073a3104208d3c50d361cecb08439d8bb2177c69d868d073a315476793c501d21a6c39d95ee873b171ca5e820312de22740068003071603a407680eb1186235c7628c3d187e3b040bc93c505460a7c20784110cfe0f941ce82c324b9324e79c8edb2bea3b22640c7030642177c2ec8c93192e32047fb91592bea415a640cc970bb617742ef85d90b8e329caff952f19023484a628ca0994f325c2aa809b111e494c058804f24ae493c2ec8533196e329c648914e992f176c2ee85df0bb2318c7c293c52a5e1a6caff85331f11324e38183211926325c34d8c752789325e34685db0bba177c2ec8cb3195654bc39d8c969967461c7bf8fb11eb200dc165839b013a49241524cab8e763e7429a85271bf63ea40328cb699271c0c34685df192632cc8c3904d19563f4c01b93c50736027434d88972112237416582a499671c0c6498cb30abe0c8404d888f24a6493c058804f0e7632dc653c5df0bb2329c9158e678d364f1265bc5df0bb2151c290891d0d82325c9e24cb38bb617742ef85d9196e421c9e2952f0d3641c4299909c99271c0c1908c91192600d438183211922324c34685d9013a225c44788dd24a632cc8c391271b0e0e6c9e282a50d360b2caf94cb38642495c2aa92f70162002439d8cb305460e6c73391972b3e460a659ce4d226e567c88f4c938bb617742ec8c9320524f14a97869b202614cc81e4c91a97a25bc44e800328dd31de2e38cb318ee34cc68e8c511922368c101830913194c7698e8039006a321298ec09d111e494c9278ca718e949061c8828d278948ae7b39257210124ce49995ec9fe3177c2ee811b03b2182484c959910e904f61a49461003e0c041c79240823717742ef854702360d24499813d1fe2200c381942d2c3657b209ec11b062a04f2828c6c10a493b0e4638895013924ce2a387ab0f521ca209ec3490bb6177c2a382fb05fa007c1c8828d018248fc12f942d100e122c30d879d278a4ae43d388728237177c2ec8ec3263a04f4499942d09c2201c245811b272524ce09e85d90bbe3b0c17f82fd07220a341a3823507ba4f143ff8708827b24cc2ec85df1d8604f4b0f90510ffe48ac30d561f8bb2177c7618933027a4c7400c960d060208d41a1833707a60f7417488030e061a6cb0d93c4827b4c742a4942d094e117c17a830d046a0a0c1ed8141027a0b9c03e802892673b0c2ef85d90a9224ccb0f9621094e0bd4a158234ac43587c4998ec320a21ffcb10861aa0a3177c2ec854920a208d41ee8141027a57b41788028ac433b0c499961f0c0a48ae91585df0bb2152426a823507ba050409e802905e257b4b0d8702ac3f24cc76185df0bb24e4ca1682ff05fa0e441468347046a0f749e287ff2c361c2a9c9c5df0bb2152427088070916122430d838d0f3a129c11a83dd028204f49c993c4926717642ef8ec3263a006449982ff285a1384403848b0237186c08d93878f3a0eba915c78f10f124cea358ec30bb2177c00c960d046a0f741e9961b278a1a6c2ec8ec30bbe0064b06823507ba0f4cb0d93c50d0a151c0a1922b0d1a0c0c9c385db0bba1c94190833710060c5ca97861b0b0e171c499808b2c3b47c474c8535237124ce01596171265586e3ff87990c35584677195ef01d23b42b06c4ab094e0c029c3d3871006186a828c3d920a14e1e76186cf2c1a4e1cb0856198aaa02cab0bc043008e0372b08c6050bb2177c43c88750f8220941e58234a70f58343028ec30bba177c2ec854909c21354acc9387046a0f4c1ee8141027a4f14af6828d005258442868702ac23151c2ec85df09aa08d427386050bb65842915c6c12455585629b85312335584e299852d0a7239aab08c6cf0f8216ac6b38043245657e2b06c6052c19583e27088789d87200c30d8ec32c1b1e6438155ff9fe6414c07495fe9d87200c13e85df0bba1384acc84e909aa139c13d8709062e57c4af6834306423b0aaa0c77f2a81581644189aeac0726644c14ec3abe21c0c30d8ec30d46582c17487c11ace2eaa761c0dd2be21c0c30d85db2c1a58125d5c6d70dc21b945d54d3b9daa3ac476180e92c0524ce80a850b125224cc9298899013234ec92b8f32a02b41cc7ce8f252386531480a55ef9da23b8c78c8eb92bde3d42b06d5f10bb61a6c9e283930b56010ca56560585d25812b05c5db0bba177c2ec86a30b3e325ca9756098d0a1482b03cd5f0a5a35e2b02c5ab0d4e010c3b893a4abe3151cab6c7ab0f521c827aec52d0a5246a26dfc0a900320bfa69dceb92ada3d7265dc06d0a41325e69d8cbb18f236fcaf88c96abff) (ReplayFast.packedGroup 6 0x447c982809aac2f201c30b47a18f961e82848c1fb212158561fc92bca83f1e44a0f453d8a7a05dab09c05500ae229ab08c4a109dd507e1fe87c0825704aca0f560f813a116cb05c9171129507e094941f0a7b14f40575607ac0e411c0d190e6ac0f06540d7908eac0358040ca819b1fc558067ea81a7208d57fe4028708abef222c03c55f5abea3dd40f98fb8abeb080c0f890e8abe7203c38454c9a992041a76ec19f1db957be2808503178157b64e68028ab73216c93655918f1e4a32958d2b10c5155c64528966aac710141ef554588ea13c2a73c1af01354e3e1a4938e8a1b0c4c286546f839602a2a2ac037298d20364068774a8a3065404b53498bbe07349a45447883a061aa0fc0eb025205da9fac1c52b714f7e30b86150a9620343fd859926e54a760e1929c96ab157c5aa539d862602a29c9c40d28a149660d59258a70f1014173537f87b60b9a99bc3fb07513c061878f00a63b01540fa80ae82271e44089530b81e650242f38b9f260f52ec2d2811ea5f7007c27a8520a563259c45280ae85f3063c01182f8a483083c13c522b83964f32914c00702ed03de07b820b0311465e1fc83a8a30706c49c4513780d6247288fc1a302ed41c62a98551238940561c384951215404e2b693de9fe315b403586c10a413e0620e82fc977b17a42108bbc9ea35624785cbaf0a953c06065833527ea029277fc2fb05fe0ccca2a4ef7863e029a76ac5cf033205da768c5c9127a494c32a94e303f6013caa24ecf883a0bfa761c69f0d4a4f143094ec18fba4e7275cc9590bf13ac60a185c09acf06bc69dc5fd288e257269bc7950b51349e1808315275934869828096996f48b41ef84d789ae0de2659c8050e0919b62ec866d2ae132aeaee809a994f0f9cac847b382621eca652c3e90f3d325e03694e699271e441fe83aa82cb02042028164990b19fc4474b5387360c145a94c7d86ee4c2a633c1a10cfd31560248514987f008c00c8122985b128411783cb09dd2cbe1cd8b2e98070654ade4bd980d6159c28f4bc98aca507a5e1c40109dd2f0609d85c2852b0a5414b845c977b4dfc0c64bb588024bec2774bb386ea13c25abc0450a292d561019326926706cc04b4873861602723ffc1d7014d1d9e0ef81208c0f12bc419450d83c202a226ac5c32ac6170221dc573160510c6223844d08762f620b5c16b08222d4c2168b56882305ac218843717690d1e07480351d8605ea0b5cb551766110c5e0413d83b2122208dc11b17922ef42168bc28237046c5e084391769046e21984451765045e08891cf0a6a4672088c52b0a5e46a207dcd910a4e35b2026c803009901c6098894a809b013408b8607023601c42ef85dd027a03ec0888411062e36fa088c4e102d503ee08c9386809b01c4b07813d022e01c407d8111023617742ef841110f21354a3595f10f3257b4920834310e630fc3b3815f009905ae189848a827b046c038813c81f701c408d83470c0a03ec09ec40110f103ee1a389330a1a00543ff80710c0a04f42cf859d0c0e03ec088811b0bba177c0b583db07ba04dc9e2868b1ace57b499b841101ba138413f4933868e167c2ce860501f601c408d887909ce05ac1ee92410ecd1ffe1a386050c0e01c408d92a304e221e23b3c549026b04e409a802881f703ec1a3c803022f01c408d861b04ce21e207dc5df0bb6046c0ae815b01f601140b1811100e218142ce886f0a921ea4412924127a600a2088c11b0bbe17642a48393071e0f4c1c883cf0ebe24cc1908349046a044408b8045005201ec03285112632181c13f84e10ece581cb05411787260e340888117078a0f4c0b5811a822f074c2cf804b024904460888d790a6a3522088c75f07220e3c17f877128d61a9c181893306920c8408d85db0bbe17642e38111022e4f3cacf85ab15ce300c62a87ff068e300c61d8c2d18cd1ffe6938c470ffe321262acc0318aa34dc616c1a12639300e6208ca518fa1ffe0d9931c868f52f444e8891189e055e01c8098822f0c0c6168bf918062ffca6280e917ee25bc189819d182504460ae8c24813f155405840718236176c2ef85d90a92151c3d384090ffe490404f81d302ba055c3e0922f068e186c08b81110052324c64b941f00e1325e1a4898b2bda0e3c1ef4c938a8e1af41a18724868f1e9c2a3886910b6249c393872106860cdc1a38c3f0d7608d4b00961704fd3206b0996151cd930fe1a1834707bd2b9e0ec88070c35027e3ff811b08121e9c2ed87c1013e0764270880710ea186c2d5839d278a4ae41c68486873b1a74573409f8ffe046c20487c10f4e49042ee85df0a920e740eb93cf02d64ac41e983d7026e04e49e293ad00521adc6df95f7013e09fa1cec4090f82176c2ec922f0f4e49042ef854728d61b9c392851d0e420cdc84c82ff0d360d249e283030a8e1b9c390885b0e4a0c843d385db0bbe176435185ab0c36064498e839d18752b9e35b868a8fff1ffc3c6870290e70d0c1a392508cff493c929855f2451104684c959910e504f62748878823710443af87570a8e177c2ee811b03b2074c0eb813d0c12176c2ec85c70e0654bc384868d0f361e343508303062221e413582570cfe32045738ffd0a663fca573cc931d623c2c76a8c3f15cd324e01a8c93260e325c1018c771f05325e8b785332289324e829853320b5320678391011f0a)))) (q (q (ReplayFast.packedGroup 6 0x24642c3845b0fba18621d4c1c10bbe203c9a482610c2d01fe11b8ad300ca145c64685f9083606440d9807f010e022c00b8d9b195e34b45cf85df101e097430b407f991a17e428b8ad3046e106c0d9807f07f20ea41d792f10f3a119e6cd9667195d01fe11b806500e6145c1c18387070a2c342998467159201fc202815b195e2fcc34a8d2c88cf0ef41d9875107761d2c3a983850202055458888b7117222fc4bb894113421acc3f687b5162e2c6c58c87950dd64a4220dc07300720ef41d9838b07761d4c1c295bd15da225c44988dd115a041c0a38155011622dc45c82c112ee250423385330a12106c3598b150dd22c5a233c7510e960e1c1fc83a925e210ac3f68adf08ce2c8220dc389070a14cc28482a119f504f606c8351046e01cc01c8507077a0e2c1dd83851b3632bc0e0813d126606cc44988ad0a66041c45d8da505c62b3a09ec5df01ee03641c18bf31a5a203c18d84dd0c2e186409e848b0f3a106c2d589b30afe022c5f8c25d27952b4e5698c8c95db00e41c58385272e56f2569caed1a2617e46bf850115a650ec6c24ad395a632a4a52819b118e2254ade4ad38bf235fc5f883830bbe531c190833106662b4c44e88912b7a4c7c0c88ccd01ee0364b3254c7862200e41c483851f02461c67689330616225c46e945305452b4e2af8bf1070602cc0f781fb269233348c380d903824f2c0d98ad3002e0ccc9f74aed8bf235fc280803907160e1c1c28aed0a9a151c2b185651b0a36b4a638325113a02cca5e81ef03f632a466681c12692461c49981b30612225c4498919115a3b0622d8ec102192bb62fc8d7f0072544c5768d84a98f00e444894c719d92bb62a585c70bbe33b4654830715d9511e2fc8d9aa4eb127c1a74dbd901e1c2a6aed4c7060e325644b88dd2cf13226644872d192933262e48628985f1c7431645f98bf259dc6464bfd883a570c0c3499b911e24f431649438e2e18b22fcc5f91aed0ac602192a7037605749858089041e082c02180f300520ac44cd967f046517e629393b31286010c2838383195e2fcc6ae80650bf233440dd815d2616083c105853301124e8c6d245f98a4e17e46d68d5d00ca4ecc65780f317e6010c1c195d9035e197c44a88d10a661cd46d28d1705c625f4044814702b2092c0f781fb1b4217942b1818f0a421afca7c448381e649d426e81bb083a0c34b2182ff09060bf4105801f00320e94ad6494398464eccb3b85f91b5a158401c84f701220e2c1c4805110fe55d46468caf113e06440dc80af1a5a07bcb3d4929861259a2482c03907120e1434786ff86160a8a34ac41b265117e69d98caf2cee32346bb852717fa02442fc86ff0a661a5237fc4f7009e0194aba81af19911a566ae891d1b4917e65fe8d770aaa1c3401c84f701221d443a587532d024a9c2c38695009e01649b580d90a662414494889511324a0461786510b9217e44a185fb0e7a1bfc0dc9504985f359448e8dbc92532414a638ce9123a33ea482cd0f123a348a34ac555007213dc048838b0ea20eec1dc874b0ea60e2443d887f111e24a444f850b016202bc29981ef2812171c48286ff120e25c44768695298e0cb25fecd770a6a4eccb3b944717fa30bc60054479aee13dc04896832aea06bc29a8c04985f35dc27b8091288e06e4aba804f00b2014460c891d0a6630baa23cd7700725a0ca2396878a6a3042a23c1bb01e6155427b809107160e2443f889f015e07bca23567f808603cc9b5815d03760364044811d07f20ba29d9c1a32b7e4c14b3f524180864dac0ae81bb27de4ecc9205685866e3e02b41c05118455a06021815d251559fe1c58387289d55d61c58389007255d4ade52f3a5e61c8213fc20f09a209fab3ec6850dd248cab3dc0f3288d4a963378614810703cc0c692a5094e010c0ae80f7010559de01c838b070a57042c79676a99700e4a6595c0acf30e241c28037054559de0da9397a72e224ab3ac049015159ce0a58106ace3071c9ae533987120e1499c566f87120e1401b829aacd30e1c1c281ad2cd159b643392fcacd71774a9756698976114aa64c38b070a00d4a6456678bbe073430c5275837e49d29f7d667010a4fbc043566780c60184b32d2511366022ab31c41905f9598618f80a4acbf1724aef536b80864daab2ec4090f7d596e0229264acb306242a380be8fff032418b87feacaf48b41c0565580a2538ab29c5c90bf94dce2819372a8271e5ca09553d832654f2442c885134d53960c994e4aa9f0c84aa756518d1a143ab27c04b0a254a9e2f292a6ac9b50f4287564b862e16bab24c55f1da150b60228510830b0614a1652b183f6157c32a85c92561591e2af80aeac8b011c05455118b925442b17c05f019e4d2aa76c1fb29d9096e12d8bc2846358bc1189540ac8703cc0c35641836a06cc732563f827605a2a87c8331136128c24453af8f8e1fa23c0c7810f8e1f9a820d3af208104663ce81192a1d20661568715103158f60a1823482a304b40a8563b921a4adaac1c3eb0dc61dfc42a9582ac734c543e256378ef21b8c3d8563585520b4ab19c785074158c649287e6ac5f1dfc1cf562d87ee58ae3cb83aaac5321a4201926c994b1dfc65255ab895a20ca1e1c3c3110256aab13c2150436020ab12c5552bcb57949c656239282265ab10d249054556363bc958cac3f55d404c511f8b9e) (ReplayFast.packedGroup 6 0x5fc2454ca9900a562a61ac7ab2af130161fb961097db1aec809490586f60df4176c3ff05d90e0e1c1833505f60a3428386b38e0e1a9c22bc7930e110e0e19a82fb003e0bf41c18385186a1c3422b80bd01820dec1be84a10ad60b84657870928be1f4c1dd95992b1e083410e8cb709de48b44018cbd17d9115e3598ca9066a034460286b308ae241265ec1ad035e34d2482cccd120a461a22bc7070d1a115cb434c0585fa1acc7c087070d1a33141bc82c1180a32a665e8cec980b0e241c28039180a0a846668ca911ba065444b8096998b118c3844cbd8a6a301a602c389070a00e415088dd0a6a225c6029451180132de5b6871716c530d619a82fb003e1acc65b934b186a14d46c94cb78706034465b8cbd19fe336469f8905835a241265ec33505f60a2c00f82fd0ada55b4493923f213212bc111821d113648b465cd29b06f132de19a83831f0232dc65e93b32be636ea65bc33515920bec145801f05fa15b4809956d124e48fc65b82271136201426f87050dd20de2644d4a305fd319640781d925bd317e3c986a68ea705649db46b380fe1acc62f807f0d6632e43a98c648d6758bc35995150e12200c6628c891b321cac6c64cc59b26371c39b8dcc99131cb43988dca8d6701fc6398cc52cee4ecc283962f24d215142b387070e121e4ca8a8cd50d66322402f804301e6528c0144cd59b26149c6b74cc5997234d4383868d08ae33da65cccb900fe31ca65cc0cf195f0cd438482fd08c60df2482c039012e225c48c8387070a0c2c4828456994303649204c9d81b24fba64ac1bb261530ae01d8ca08d0f1d8c343453f832614fa60ec19929ed230601e88c09833024c9dd4c0da5da543a5fac3612b0510c60d1911e882310c42084bf38baa53121a3c19b068d2fbe1fa92e096430664a084b1b80624ce2118c3e904612c664249636926700f44994b158a5a57ea588c02f2a512c3602195c8809b19cc0264aed87ee565a341c4ab2b4d15e6036944a89fb13f434144fb89f615e2573c03d27e52b4e2b6936495930c54b31425b8942096a40cc6d1103125ee06493708f43125c3d048e78aca414245cc67315cd1fb61f4959a8f7b04ecad4434d8ada0d3234ac21112f517e60cf93b4877711ccb1643b38092144209fc7ad027d0ea63c687bc85630c54af942818d1e04f203fc07f062a57cca23413d80723572041c0d909ba0e0203fc07f07520ac40418d2d050200e45698099112e23743f68dad027a1a5445c413d8106348c39a8d8c80ff0ac40418d2d050200e427b809107160e241d4807f07660c0c04c813d111e21ec0288c0d1802177c9f28dad0e6a30721d9c07f010634b401c84f701220e2c1c48ad30132225c44788dd10f601445868c0680ff01cc1d486cf0562020c69682810bf200e427b809101560e2c1c4838515920c0c04c8897111e237448c887b009e0ecc03f83031a1e33a4b3c868d070e0e14381946b15d90ece1d9875107761d2c1c38389070a06b4494845b08a6337425f829b11ce1f92564c3a90562020c6968281007213dc04880ab07160e241c28ac915a6026444b888f11ba21ec0278b1100ff01fc021897d162a074c0ae8089295a0b04079829b193d2c56280838317da32740e380f329e12c465698ce9161b514cb3c4aed8fba35d425e845495a70c241858cdc95930e1c1c281ad2b7a225c46e8919125233741859679120b555c22d42b1810634b414085f9007213dc048838b07122fd465a8d1f0612026444b888f123221ec494804f00b2014466a8d631856140428380ab07060ac403f48b98e5a33b2041c31101051fb63f68905193e1bfc67447ed997235a437fc5df27c91ace654872d1971020e35986ff01060a043f68ced19d2327c67d85df27ca1cb46d647ed9a5a1d4ea2984568dff34b4140803909ee02441c5838900b2156c43d887f2aea223c44f8191036602640578c8d061607bc9ae8c9e8d67020c69685f91b6a17e467b86958d1e115a041c311010504f601c84f701220e2c1c48c1919d20144185961e810734b4041869507521c2438388030d1a04f422b8cec827b34b41408457193e33a468185df27ca04f234ac5f9007213dc048838b071230ac028887b111e02641858cf681070c441d494471a5a0a0405583830e0e1c24346869b0d421fdc22b8c9f19d22fbc3ba807f01f2019402181c70a02177c014808329dd115e01c830b192a02621d4c03909ee02441c5838900b221ec447948d1a5a149c01c84f701220e2c1c4805910f623541c483850e0e1a3437f8cec85030a040d08d2c850356f4447867f050236842fc84671b350a061c583872b7a223c927817b0b8e05d40f7867f112e246404884f72aea014402c83a90bf20e146948d63183235943378281191a05740e9827d0c2e12c43ee845685030e2c1c395bd111e493c0bd85c702ea07bc44b8919070a2bb4a648587028e184c3ee845b08ae0c2425882811a1d0ea61c58387075206540d08cc488cf158c2809512875356f4447924f02ea07c4668407f991a01fc1d48467034e06cc6624467991a01fc1d48aed2b7a225c46e8d2d19e60c2c2849678875317e46cd880f0bf233440d38aed0b0e119a09ec7311b5901fe5698c8d0bf204f41d4807e8837177c0e08616875317e401c8387070a366c68b8caf0bbe07041d48d2d126606cc184889715da)) (q (ReplayFast.packedGroup 6 0x1b32981d3f926062b9ab05d60b2c1a14a473e560d9d32582e29b852b23b557562af88b4ab93486474e959f23bd1a2e360868aab8724bc457810eab5b01942914c338d721a2a618cc3318620f7aad4c7a90e45120e9fa85490905569e7b1819b1eb1566e0ae808cab2f06cc04e4d699ad2560e8f88529239d55e63d387a910ed553610881bf083a4deaa94d1ed0b1e409265dc5650d76553465d9529245955d6689818eaacb3eacaa8c5271f4555362b286bb123a1bdc65d806f0f720f7ca94c33d104a1c8aa87c5650d764a1aa84c06b0a3d54160ca81f31b4916cea3a81f30b6553e6709858f1d4153de41388769b37071c6cd54f18336025a4d1d099134553be9989082a9a3065412554c98caa594a0c5c1c10315186e0e9861aa98f40ac8ff933121115236a469204a98b4f1c9474d21832a3484a3a54b789820942a51c38d0245523629491d48ba71bf42e988b4a907177c0c75475832a540aa2cc70f0c4d51464d88816a89707bc3185425871e0e441805355abe24d52460c5cf118125eea12897aa88f03d42d254458ad6086406248c9a8222324a1749a5a85e26942fc543b8b6207bc6645425802a005c064820d037a5962a08c5cf0b1e067c2fd53f38b8619329f7c7ad0f52191a109c5670a4226ac35f821704264eee9d1925101154ede42f92b2a76b127c27653b39b26415a872c4bd21c94e469c89048a72f1e642d25371829640924d2c1ef13494d962518832a6bb246c22e53498cbe457a99cd5d5125d4c2e0f985d50c594bc63618524a5c3163c8734d758ada0d244938d75018949969dc82faa487194471b52418cb218b22d9c24b01ca554225ac56d0f521eac1a48728849f153c2a8914e8293017c9d84133896a07f41268101049d016e073805b029216cc099511f838a063287ac13707bd41460ac80f1028941260f98ec09fcb196499a4fc992fa55942904ec1832e4e2265fc567197d38f60cc8033029603a4a3a4e01827e00a26c7cd570a52363a6e6c193284936b62e78dac9b97149c7964dc79046249a6ddc1e1062653426dac00d021936b60cc85fa9b4b130432d824c9b4312ec1cd845c9b3b072c6cdc5df0c3136660f985d50c51150e04985d50a8654f26c9c313083a07246df4d85835636126c6c0f30386047a6c2c58f2899062e2ef818a88b7024c22d4cd58bca33526bfc41d091135be2998d698a4e476a69fc4a109d534e6b06822e9a533cec2948f2a9a2f06b41264cfb8bbe542267bc66119e712fc1264ced835a06cc7f04ce9a10a54f4813433b8676030c250837c917b22f467481a7036a4122674c8bd1f923f5a670c1ad0372437a66dc1ed19aa07a2668d28301393336033954c9983173c0d185fc997f1eac3d6806b0a4932d665a81b9036a3f6a65ad0bd03663f92651d0c1037243ca64fc57b0b49326e0d081b31c013266068833b042e02f24d3c9a7011532362e785c91c4531ee398922098e7194432e8ea88edb36742c78c8e869b05749db414181a20cfc674834d0ada1c9c0a0837d0eda13a44184c11863636f2603ce3b0e6238f2600c6510cba43d258dc7ab0a49269e0679595067626ac2b3962f00be0b8c16f85210a3e4d440a1924292bf0c6caf949299d36232e3988e9c8fcb06bca2647518ad60cfc9bb474b8aa2116e2ea88b488ab47c429b8e88877b173c2e49086877317540f98178870b0cd417e438380be033c0219264850314243004209866a3e0209ec393071e063203fc07f18e635bc68b8d7707060c0c01c8099112e2464140813d1a5a200c3ee8387070a24a465f845b08aa06cc25e8cdb12be326a09ec383060600e404c838b111e493c44b891911ba0a042f6807f077a1d441dc874b070e0e1409e8237180234b422d8453097a1f944d388cb163608246038c9e841305ec0ba85d504112c6e01c8099112622b444b89190382177c6b48b1a980304f401c84f7011e0e241c5838306060264447887b009e0a0469681b303422c6c63d8cf70a6a300258dc95f191904f61c183030072026444b8919027a3302140cd17050235bc6bb8d9b27660e0c18180390132225c48c88dd070e0e1458d8cb5194633cc2298c0786c259ba58dc3831b3659dc18180390132225c46e8b1b19f61f746088535180e04f609e8c838d1a1c0a608c20d26b6151c2b694830e6a326258dc20d19c2320c58d9483296e3042140cd171ade0a046668ced230d0a061c183030072026444b891911ba330458d828119a234a46084cd187060c0c01c8cd09a5334e42938d292b3e1cd469f4d179a2e0c441c14d7583de204c3164d6f862a0e0a6b4c38b070e0e140d98ec099db00e46764d658bbe4fd26b1c4bd1abb0274b0584529a6b24f43134d238f3216aa68fc039060e51649354cb5996a4ecc0dc8ca2996b34d40d08cb4998333046704d138bd2521a687c05f19ef03349b54cf3993e4ecc67b4cc1925233021c1c7070d1a0e0c68b813d19e532fe1848387070a1f74401845b08aa068425e8cbe9a070bfca2282fa99a3026444b89191252334267fc023030d33ee1c3838500720c240dc960e99db0c24494960b01310e0e03f838318e533a62b58219018533762b580c499b3203c2444cd581e6063a65ec7590ed21a9a0a0c33f0ada404c9a5872706f60df40618141095e0ffc9214c999b7659dc64c4cb78f5a050c1ef4caf890a) (q (ReplayFast.packedGroup 6 0x2b5c56a842d15b15bd60748c1c986f303c39a8c36ade735e46d787351a315bc608f83fb024952263509488addf14e47a256ed87920f5427756df8a6a5b7ab75c5392415542673785331d31380603585670a02542497d8e00add3065482f511f919a092a210c0f30842447ab73c87910ea1ee441383deadc35b848f756e58f361dd2b71cd790ee95b8632a91ecadbf14e48dc4b3d902a2cf2b6ec72d21d55b6e351964eadb3077c30c4c1198221c22733c6a11ccd5a2e2938e6eacd71cb48dc562f8e6246f2ac1c53123e1545e2c383b2a4d348b494d83809b83088c062471baa2e224a104c0cf0e360824293852b1c8d082638d8507019e3704104852b18413706293871a9823200c60847bd8a5e392238dc7bd0a5e1c6a6d9c5db2cd534f60f9953d0baa560a38dc7bd0e3614c4a3e91f08f7b1c6c3de80cf28fa2c5267ac56b2a25335e32c874a987f10340c748c58d46143a406c31b0d4636f23dec0cf1d111c6e067871b1c8614bc888471b901a14bc6a382099e0246a44628cd70a5608222c2c6550ab307cc3164209819e38c46ed8e8b035e156418d8335070a56ec104840d003e38742c288c7112a57622c2c3b927fe3a340f78cdc8ab3033c6ed8e311d1606bc60f85590a2e1c348c3830b2d9e225c447889311ba24b42948e8f070a56ec188828b051a1b342c2840d1bb638c474581af1c3a07a484c8c1916ba1c6c5b04585ab760a34145828500460c441c2803f019e109c383868d0d42492c151850b0eea0b041ca85870bce16149e087bd187d335e8d4852b019e38c46ed8cd712be461a66bc1ad06165b3c44b8919019e0e14188840d0e121f744018459097e3a4a462d1a919ae14ac01f80cf1c62382c6ed968b1d16163c67a831b0b1e00fc06783850412103470e80e90b9e17e41a388c5115a24b4086829915cd33d67458ddb1c625a2c705918703da0e6cb678893112a22b4940810d289a03940748e8d1c3a1794111818899af46a429580cf1c16376c4af803f230e0c2cadd9493050a1a34b104c5184463352568c31b04111ab6079911e89fb1ab414484fc901b033c73742d387e60b4a3b0c79707610ce6ad991a8819f2034067962f1b61033e067880d00be2b446be876106720cd405e820d070a10a46b487371b650ce6067880d00be0ce4b2d8daa95a33c044068c5115a25b6439680cf00be0ce4b2d880d24d23702568c80d19ea1874b6c80cf00be20341ec83dd066a02f4117872d00be033c19a80bd0672596c4068cd7070a0c4420e817f1a7a06b41858ad0adb335f44064339901a0ce46a556d59132259a406c80d00be5b54b6bc4ff008a4ceab6ac3391a915b4e10680bf0a8e063a1c2c31107095b460d096ce8e9717540f98195011e15746908097001e223c49e874b0e1e18b2b67c03710e5336626e831b19b1203619a880cad9b1cb47a256bd8e5a44c2b46c39b05453b1eb468ec700763be2b46c037006a3faab10c1b30736588404e56658a4e14cc8f44ccd8ad63332934c56b24d1310e6218c4107bd56ee19a948e8d6714143595583918625843165517925a142aa8ac5331e8934a669485270a663cca6b7cd6f2b054cde99b808a9e333c640cb8ef29da73b4c75e81a91dad418e0cd90629f9b3f340d081b91fad1d4e3a99516a57b4af424252e186365a3295fd2e11fc535a618d966492ff0b040454339866a0ce429986cf019e5654ac1480d80be033c05e8311070a0bec253880c8673033c19c897f1ad1203600c95ba8ff71fec4064f91835e409a1c1c761257d0ce606782e301160e0c19c833500be033c05e837f026e10040b443399f221b3c29985290672473a7c8d515067235a27bbd6bd1eee06b47c840f58b3203d408f4c9b9936385c0cd8e06a44f55740c6447b88f6048a76ac1f1244e3b52b65c461031d32266448706ac2b0a1443d4c118e624642041c1d909ba0c6c407848b1822585404156c983f60932ae3c5df03b2571ab63c1a30cfd5b16411959cad874f6c68146638cc6477a751c78b10213a7e07981bb031931ce6398e9f0cae3a8a093d4db0c321fdc09356c186221c22b5fc2e30636020a952c5d903a64a92b5ec1af03723dba668c03903723344b5d42818cba1f8414056bb8fc24db2b5cc1f31ec55ade274831107015ad618d8cb29f8b154c7e256b389d20de2644c41d0e12202c64456b181e65abe0dd811caad70a3409b956aad5b07c476a56ab88d20492b54c33315915556aaa8280ad4f1c1c2f392f8ad4b13441c056a38fe21dd23b2c7650b495a8624181a31ec55a7e1608378ad3b068c70f55d38ac2175410195d2ad3707ecaa354f58086021ca7a808aad3310240b4569789461c9a676cced230d5a56630925719d5528e1c994a2ad2713941bc56918ebe1efab47c7ab0f4e1bdab46c4df07015a2e0d781a71c1d5a26916837aad0f0c347c05683a4da1efc3c786189acb3594827567b904659e619b8726acef4f2400f923eacdf0cd49475669a426088c84a566589be0df29a8d37121b9363e6c785330a4e35aa948c527203932662749404934f06e40d09084906b5194ace92910eb220d219cc05f193258bc0688567197e56544d3852106724d449284d579aae14ac60f56638906422ab2cc52723b9594e8f7852723b158de8f985351d3558b6ad985072c3f045c73e560fa3de14d474b560d87aa) (ReplayFast.packedGroup 6 0x178c2b488230e121c1c39087fd2a95311618f95fe9887161c3f24c4183464e3261ec9af0fcd30ee016809c8d13017c66e42b985721a243644be983e2551a5f3c1df01e65aac67d4b6f839e034c95147738f1e54d23b2c4030f1a21b43df44c5847e131216ac39f11fa0b523afc75f06120c1c884475fa2720c2c87e442f8eae1d92208c7730ebe16920b5c16b08222dbc5b3842f16d12dbe220843516dd2f8661d8be717c221145f4411b860a046a5f3c84310b22f9a61dc85510a620f45f24139826e04e405f4c379e2e3b140cf8ed69863306c907865123e9306e329865723d9304e90a91ef0cba4822607d52f2631302606084ab017d2ffe0e794ce97f3073c0704bf78346025a5cdc1a1061202725bbc661296d2c9e028964695ef1e3c3df4af395ee0d6c5794b1d894612743ed4b0f80d6159c29043d1918605da14ac043071a0e4c0ae96ae84a70a541298b0f2e2a50946728c472e065154447925306421cec6a6835107a20f3c58e8c69069e495cacf8d40963b1bcc39a8d50961f5c1c6844ad78aaa4bda499c04324f5094eb83825291e306f49ea476d8ad24dda129c2532e011856064929e8723075477b4253852a094c00a8043072214cc1e883cf163a369cacf95e687235c5468c8c4f191e01f40668b0f19622dd403e94b90e6a0e449ad81ef26621bcc6e143918e6a15b46d74253852a01f41c88c750ebe1dcc1c6839300be033499d8253139218542d585a503a6047230ac75f0ee605742d5425380be4cec2a2935b019a15242c388f11266094c12e86150ed924ce1c689c3136e040c64748f182ba528a1c8c29500fa1d7c3b9838d07260e440ae811d2946074c2d24391968615540559715167e5094a0b830306420e4401f8527189234ac6438099073606cc447889324a622b40588009000e5884284810c8723338c63f8c452d2a49544994295852a23c41c88ad700a21554b839715167e5094181832101622bd444e8891164e2ddc67e4b27806214e404c8c5695af0f441e783c507a65c1c607873b164d0e461c88ad72e0e2dde39d8cde95af530c67e4391a9862b5cb8a8c572e0e530c56b8d25052a23c4a2a888f24a60e44a0b8d6a95af5c1c56b4391964a495a14ac8f12e0e0a54631839117f2530c39d8c78872314e428986a318f10a5647884ff07220e4cb7d802900d60a5460d83d1079e0f141e9852d164f144c3518c30852b14e428986a305292bd6351851291e32d0c0248c4f15ea23c40258b7718c231fc671855503662c9c9c64b7791e231d45bb830706165c1c6824b7795ea00ac2aa8099164f223c92992f7164b0c84a124af591e2012c0228049005600545fb8c0917fe304c185839b0132223c9298b252e0e30245fc83d1079e0f141c883d3071e0e341738c0f01ba2bd4165830118620c8448e925718352c961e883cf2e0e2c761a7942491e3011447896ff0de630da587c38f07265b4a56bc73b1a3123c6b7f80150a7214bc6af8da7123a5bca3b8c6512cbd1bce1c8838f293501f65a1807c886f15b491f936301850a561e883cf078a0f4c6c78d6b1a9a14bcb7d8c30816f1a8c381407d9a5e334cb8a83d1079e0f141e9838f00fa06b40d48197036230f46218cfb18a501f621b955d19a612ec1c8838f06020d441e783c509d65c5403e8b2701c6037c05b83492dae557439a85271aa101f621b807d2aba334c25d8391071e0c041908b3f06a20f3c1e284eb16ea1dc41e887dd0e020a541a486cd11e2026c44b88f506c61cd439d82c10de63722478d7152aba1cd462d4295ae2a55741a8838d01be2c3c59282950136311461d829724ae23c41b14295912e223c47a891924a60d8c14a9694886f01f4aae8cd309760e441c7830106422cfc1a883cf078a13ac5ba9715071a312467581ad0136225c47a83630e6a0b046b8834901be2c9cb898701164901f6aae8cd309760e441c7830106a20f3c1e284eb2e2a33e421b80e301725bf403e8ad7163a078cb8581ec963b0e3c1c68b7916d12b5e1c78393032206b40cb8187188101f6b8a955d06a20f3c1e284eb167e334c25d8cf9086e038cb7e8391071e0c0405c850100d64cec03e856706920e4c380854b163a061c56b81ad032e3b4a58ec60903d92b5e1c7838d16d22e6c5bb8735052e340221bc5670a020e3c1c68b27161e2c744d584370a962b5c304818103d133e62808b3f07220e3c18083cf078a13ac1e8838d01be0d3c5938b0f163a159438084370a962c9456b860903da07a4b7e926f03020b9c574971318c207ec67c4b7586062cfa5a1c315167d2b965a180a115c92cfe1c8838f05fd2cc6598824104722dd2598cb3f047a2cc2593c38f071a2c3c58e8439164d5c561c8838f2b9d5c4e57b8297161d5c4627f804926755c3e92a95bcae1b010c1718088ae170e3c1c99482ad1b00ecb4657098082505aaaed7071a3104f61e783d3071e0e4c0c3955d02795586ab0888eae0f0e441c7970586220bfa95dc53525755c0e6a497018a6a30923e6c7dd0bf9116e2ea81f30cb21544016874b1a42065400780ed01d64e344478895249e24f422d88d10772366431687cd049a123442288170a5e26d44a785b6adff0e44add541787220e4c2809416adfb14041c883930086505ab7dc05f2dad5be61f196f7885a4c6c4b24b7996f210e45b74ad98f0a4eba56bc38f071a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b6138816c8d5b1ab42109486a2f335bc8dc50bf808202a203dc0df00f603127c8c20311913bce7c88fe09dbb4b34849819903463bca765cecb1dba3d0220ac495082941be4cc879e887f10fc9d74667a72a199a832c05f0179418e38b95a48f4320fc3d0416d810205b282fc023060126c632a865121591e863d789b10f41410e7f290e6847b08f40b990469f9b410c7e690c9032e41ba821d17920be066485c4fcd836206948214ee1a30e06dc0d28fd29bbf38846ef81a11cc930c6770918a982730c46094c3780de15949784b5d96ba30dc7e681b520c530de5ae8c369dd73bd41048eeaa09701946b75045a08a461a22ad4f108a93c66ad6851f0aca13d2771d04b1e323b8a825d0bf20ca06b482550bf8342065485f52ef8f4e1ea443750f1a1e242fc8328199232543c6977904b034a43c2977c1b1032e426a115c4a1244e08aa36fc68d0db61b7a5afc1ed2906078a5aecb5d16be3af40d28ecc96bf06749774b5d83663f3241cc83917511b4e5af86d316b9489e91381869703009c18046df94621b7c55a43fb87f60eecaac870296ff17dc2fa8a90968b2d145c08b7f0c4a2e0a5c0c6230c422e025a2cb47168a187c5a4537f8fa656626d3c3f31295101615980b91b4d0596202816501024dfab89c5d51a49552e2e48651252535ae0ae8d6aa23f07c433f911e98c33184aa5494383f617242aa865f113a25844a180b2ae1716f49fd9438ae0706aca9642bd8a3a147c34282bd0eea51742f493e4a6eb1cdc8c89609104617842f195490e42145438186c126e95c060e594cc829b155427b8d3d102a0532b7fd25529c552be01c94af29c55bde979958aade70c74a37942180325082ab1c041018e02921a5c1fb24f504e62b6805f069602140438c090272558ab0ac89b0e45577eb0a830090370cdc17e477b8ef61b6c3d8449b8e2e20f424d87b11362206a949c58f2bbd0cae949832aadbf15b42a556d3900602da7b2d5f5208e42447b256a38efe5504a9bd537132d0a9638387090d421a6cb51429d806201e2002c2a5000a0a72681c7d91a051dbe3b787690bd55abe09b959d8c7608ba1bfd59d06fd5aae0fd81f121395a563e58816ad131bac2c156858e1a48dab3dc3ef0efe5bdab3bd60b2371561e0ed9586acbf0f541e382e6acb70c5cac0564789fe55242a55645aa921c1ab04c569293157de025952f0a2525be0ca896e8e97196401c874a92df19fc4478c028f9352949268b548a8703241c880c2829b07c42aa80e903261964a9e867f0a8634f44b788c7119a1f2424d871d1142092cad294e3029a584c4da55e78caa577aad1d31f112a23440d386592b461544447893d24a6023ca7181fb00ae3414059814d06521c4438b85d1921622d431789510ba216daadac023031d561e18f9644924b2fdc0d18c848f03214421984c3124a1e023f7c3f92c551fae3f587450fdd518e36d95b489970e341fc83de898f12b4a3143b589960ed4263555d84ee13aa97ac42706012f3e3bf92f52a812f3626192e52a812e2e5c58bcd171a18945e94b8b979e2e2c30f8b8e979f18843118bceaa9701940229433010e4abcb3e95acaa87012418b94cd0b5e075c070553980d65654a2280e2aa6b0114a84c0650111541e16482d12261401e0d781a7200d51260f9944895b310e456c44c587da1312a78d6df2a11533e11b82088d6713fc35954b7869259da02dc1f700b53f9611b8fe497fb0c545fe4c018cbe3002a58c0f32a71528e2f0950693275bec4c953558ad24d52828c06120a10d36066834ca93b1e3c64f4b1987e62c62341c1370d05333e03e8ccea6fb067c9be53df83be4f7a148c03b0521500e2b49402a653325c99452abaaf24aaaa4dc89d11225152a4bc14b1abd5226164802d28aa492c44980092bed520696a95bca563169c0f68ada9da33b44958888f2b0d4aa606c965aa517177c025859f2ce24aa412e928aa8e318848c5400b8abe024492988b50016538aa24d53d0cb2064c0a594faa87301947e453fb844a108c66a53f98692088c344533380be192c0669332a7e30c44a50537b83e22d1a19dc69b2911019e9a58067067e0cecb445377a69601aca4b418383060bfa061c56d01854d8e18b80a50a9600640c282fea60b5b0c38552d7923a005457a529f8b0e2312942c72125e62eba3adc76f0eb616a2061d32f0692007c010854b01860614180527b8ac2550a91fc30d2d0909e60ae81d104f144260da928527f13b5ea3893f89da7414c8a282031f05372600b801d010d370e00f8019010d36be2c78ada9b4f12ac1a74d8fa282457c2c78ff88e3700e438d809c9ae300e4a24850a9ad7010c64a4d5f835654ca6a6c203285e4934aa346078cb620545758607165535069e29498884317a42104d2ba78a049a692c03529024c14a784d05834e4b5c98f4be797ce599a680c803296133f60fd86510b9217ec4a9895d24a6234c059835b049933e60de94ce99d7161c3b84ce38b0e527266fc0d1067e4fea66ec0652c11336e2b4872499a7063c23581ec9963336c9bd4c8f8bca321e280943898ff011ca664c79997a1c0a63ac04718d3073ca664c639d82233c46688c324a63b52630c56300ca1484b3e808698af00e427b808f0b9e315a62dc59f2549315e45a888f17ed314e2b4967a989f029400c8d02989319c49f84c478bc2) (ReplayFast.packedGroup 6 0x511c08e453d83e214f2766c5c92efd3b1639b9166996b32d476281ad036206a4766578385764b1c3904eb98b1e3ae457357818f561e9c5d555cbab962b9abbfc6531a7554a6a9491a8aefb53c4bbdc45523515de6ba58512adff417c0c655d1adfe4c7a972c6112879401e08197749e2f4b943cf4ef1893e0dbc75fc27126dd32d665a8ec51d7e06dc7784ee7878e0f241e283cd07965742762cee7200e3b1478b4ee7996a3b9abb4d1632c773eec0678e98a6370f741ed82e3278123f609d81370c990ed698d83b4873f04a4248890286a71e14149839f11fa0d4a665c36b199558d6428836109853fd6b1d899491ff05fc25388fe88fb11f43f74c3d84ce4dba1b8c3ff06e213aa118c6db053208c2489c91318791e7e24784c28e930fdc23784ea86a70d4cb1a415187ea20fc0968151116e22fc95a89a10b6a1d243cf4fd7aed25dd27ead14d033e3fd276fcfd703363b7a765cecb03363f52034c06901895dde30b816eaeeb0f9cb1957738bee3f5ab9bc1050202278231ac6352e6d5dc6836907b0a4e420abb7d5651f2d5db618f8ebcac0358047905031820240c2bb5c4030f7d497e138925e8fdb26543f65769ac7623da98bc3f708de13b269fd3171a7d0aee39082bb0e4d3b160d581b11d895d9e01b830b013153ce15c86c90a0a00a2470c5c90aaa024432f894311c21c4438780b32ae218b23a3c48f05520faca7946998fe21c0a34bc6970e8e1a62bb2c7c72d455d8e19d96deac2f19ccb0b5417aeb63402245d41f062a122a343d42d0b2e167498c8065008a151c2ee975f282e1a1c3ba576189c23122badce6728d5066e0cd81b320c20ac4bad57258b0e5c92bafc7ad0f5614726d9cdb30e155d7618a854b067636f2a44c30729115d6e0cd81b5211d3f5681881a31fa95d661e583c704655d5e08283a09097212c2f88ad888f711ec08f4be78096167c5f3433b8a8e0ceabaac8052ea70c54384574baa925822b28c0272b47127424f8300a8a70c7c9f5cfc90e112f3e1f48bcea53b1e542d250058fe21ff49b94fc98ff2202c9b9434185160d0417d4f15862e15b41a482fb05fa007c01380c5030a152a768c0c907213ac602381c3253a54940704d3383920c64b3a4d318c7e3ac2169c2a906b20b4a3a7c5970a1d16de3a785b69a5f06fc5fe4d2d88d61c2a496c58f0bf6255c496945315cd30469b395850bf90e068c397471cc60e04a908f148703461cba38e63019e0254768918d0702530c8bb406385c603649ec80628703461cba38e63019e0254768918d1f1e149c8bf959f231e0c441c04b7d8b0e59421c0d7471cc602ac04a8ed1231a2df406c90bb0a4e45fc032838106de0b8c27b8d331a6234b4697948f05fa0064145849d2a122f0c94d813b02b2147c80285632b46462a5becb7d231e0e04a908f15298645dc27b82e31a6634c46968d2f011610048c3852722fe01949f58043200a0c441bd849f066249441ef90bb0276568cba5851e96fb530c8bb959f16e745fc293918687030b8cba9952129860d44188838106f2461c06c833306622dcc608918896e71b3c78a91770a4e45fc03290bb0ac200e46998d2f0bda06bcaec888f1126224492988ad128602c405987312316001c0fc91910ac6147c2de8fc907be40142d381ed07c21ee42c7810d16e62f345be575386425d461888378ae9f18b4ba6c32126eb204c3934ed19da214b48bf4ed19da214cc8bb4ed19da21cb48c74ed1ae8e398c6998d2f1da20b6485d4ed1ae8e398c2b2933f0d823e3c6998d2f1da2462498c942d0f323502768d7471cc601942b2851f0b623c542aa81af1da2462cba38e630aca01146998d2f26e931860228c60ae97158c8c557478a6a45dc29c918d28fa14bc8bf853522ee5d1c89d5749869254e2ba3c7350e76463c96b918cae8b160431e85eaae875b0c3845741838631fa4c9c0cd132520be431882e99970ffc15982e687a32d5410185d501d20f4444e4c5d98ba32fc665573f860e429a15bc2b7069d3026604822eae7b01bc3618520ae770c5c17d55d58afa16a2ac6c3172ac504d609a816880cf15b40334bef981e166ca16484d8cee1db433e43bf81225752122c24502022134ac683bf17dd5ce6201886d15ed5cde2518bae80f701ec07157358f1e5972b99c04301093016096815488e311c46025731814207b2239c85f08e613b2b97c17f017208b21d7c79107fa0ebaaa9c47310d213b2964c1290482329a4d7c12d0aee040c2db92c902a525262bd84d491ff11b4aa945938f060e8447f8883129226bc2c9874f0fd15cb69768708ae570c7caf953bb83c23bda031d72b00c601849dd572b810a021c16e9250ae5313a462457278fba34eab92c68d26115c8e30685a4ae43182c2d2571f83463242b8ec5c90ca234eab8dd255164d5c661298d78a6d31f749b4551780fa35e2588d517162126a64d4935692670e341c98932ae2f0e3c1c684e1090d59de24c8129120526c685989b121614c2601c93090a15588e28184ff0c2e16b2ae1c7db26e556962378708a90f0f541745483893e0dbc2795395ac4610fa1fdc3fb08de11cc384537b8a221a9a978c4a310c613ca975c03d15ce163cae14ebd917a3af476f8ecd03263bc296cc19926f54b3696692eb1fb94b360cc81ab1f9d3206b3b960b19013af675e92d91d7d3af60d581991d79)) (q (ReplayFast.packedGroup 6 0x1c2422f978d2f6a15243ed84a309e609dcbd443a38e121a4c359978d09fe006c2a28025079a0f1420083f726e60d7423a831f09b22ef408e96012f6d0d76bc697b50a92006c01284f1261e09dc1318189023a028c3b58b5d2f4d048e34986b32f1a13fc00d812307460d741e683c51f92292c27897a1015209ac052435d8d2612b41db978d06ba0d645238a37137e214ca41827714850e8e0918707076e0b0434984ad0d66006c01085450a02100c965835d06b20e8c51b89bf25e64ed492f808907810e8e34984030f4e12b41db86b32f1a13fc1ae83590e6628dc6a88fc92769048e34986b3004e11dc09184032fa5048e359869308ee4a641db82c10e0230d4be1978d0a0a151428086f102461b34393849f276a4c5c1e283e108024efc4ef83a3157220f455a43a389fe140c14b87870d2e25d449f8883132e0e8c07e87b512e21e542d649df94d620f45374971952e20f454d47b582061ed44f64123876e0b043808c350d2611dc25686b30a0a151428084a30f9e48e498b84ed078a10049df943d06b2006c012812309fe295452689df14a20a5c7f5469392e20c54349497192e21a4e3498a3d076e0d7425649dbaf5a5e324b8c971062e0c0c2568693076e5f0cbc685490a0a13fc2a2850114be0f944ed8701150a0a5c3c3869706b21ccc672910f19ce3be44ba8a4f222e521444182f315a644541d18ed71ef9276e3818693076e0b04bc684ff0036008428097ad0f1a59744f287ef011201dc7354971af1a14142a2838d19265eb4bd8870125a21ea4a4247ef95165e3428185012f5a4b2c427883b150e2a0c54685192f8a2a02256c6b309591a4e35984ad06c20eda1e0c4ff07823f246868c170592339a256c4ff22810f066848c15059233921dbca5b07821e2c3d383b70a0a13fc00d85030a8a0094936949125fa0f1420389db1f924efc5128a130b4a289c5158123085a040c80043c18fde5f3c2828501078212b491c86ee895b5e3451697b0878328b4bc697b114b61c04be786a10a0a009c28192b905fd0ede52d8a2d2f9e5e342818a29076e28d4bd887a90f9e1c1c59f92f8876f28b45148a5b2f1a0edcaed97b0876f28b452d8a2908fa297c3808a850f0e1fbcbe1978d0a0a140491c84ad150e4accac586810e1a1a4c4b889770d620edc1e091391512576e203926ca273187427f850310a62a0c31b8a81129629fc751c7952e41296e51697cf2f1a296cbed97ac94b728b4bc68a5b14511fbe51687ef14525e34013942506025f2c7518a1310aa28c2751d78d14b721445194a138f4e14142a287d3277e3a8a3f7d7cf0a0a009c2a2942506025f2c3f787a70dda5f6ca4287d31d451fbebe58027060228b4be797c32f1a14142818a5b15125ec484c889b2572576c30e97d90fde1e544298a5f14fe2a0c1f492450c6e284c0388a8094b75f3c5168a5b2f1a5ec4be5802706021accbc690992bb65f643f7854909fe215442c835b14d62aac89c90fd248a59441cd94091fe5296ebe5802706025e342a28a4f108a296c84c95db0e4a21543758a56afb71bb43815651897a12fc8544a2d8d66009c51683ff2fa65944ba957d98a8a1c94bebc6e90e05594651683ff0d66009cb2897bb89da118e231847705fd28d63768706945b5eec51a8a2d2f1a20f4b148a30af9b094c6a257bbaf7628b435987a9094613b47e48477167d5eee51697cf2f1a0f341e284031f9228c441e8a352f761be2516c6b32f1a28cc424883b109e28c451a8a2d08065f3497857c7af8e28cabeac0272fa74ed4be484ecafa30c5427657cfaf8613fc8dc57cd84ee26f2be5c027062a0beabe4c49d06015f1e4248a30a5330f2494c57c58c6e16fa36dcabb0db62acabe1c6b309fe5e3439c8737227d5f063d487cf26e53fae0818feaaf7f17c450157a18ebe3c4478183051df14f6e28284ff2f411ace9ed83110d655ef652b884914b15eee2828545277e1f3c97153dbaf1a13fc2a293db1a8e55b43988d52a5a35e349688c930f9e5ec2bdcc1ef29b9292e281870714961f3c97c4b1d8a92100c58e84eeaf6b5ed4555884915595ede505884914115ed64278853157d4f6eb8393da9497292c41e8a46ae0b009cb8257b1af62211442a8ac0a7b70c449ed57b3908a214456157b1951a20f454457af80ee27babd6d7ad1516212454457ad90aa214455f57ab90aa2aaabd4c9d310922752bd3d7a710922144504826f15115e9e5058abf04de215454553db804e140c9ed54e583f65372120d41129ca0904a174a07940e146450057a580b252babd1c6d50db228c2bd0c78d0d4d5e7e15a86ccaf3b274438989d694e3297c21c8a70aa1b543453f579b8c1a04542d34a2f945e1b8c55a4a3baf3228ec2278a7aaf3310d421c8a48af2f006c052847501455e5600d939caf27270c21689c4a7b71c1c38493db25f15e46006829aaf1f0c6c9f5476b8a9213fc3ac876aaf1b47d427f8501265a46f2912c73b0e6a4892bc5c77d0f5d4c1e27f801b0a0600940ae9306a85300e41849429013114f60068009249e494c29e57898ad64e0265cc9b319715b867f296e0a6230f2c988578780ca147a5bccedb1d92067c79b4b7196f210b42228b70af0b06ccb6755b5883a0c54ada82feab8b06fc1068bfca847107418a95c48ed71dac3fb9422aeff155c02c81fb015e53ac9c454478242) (q (ReplayFast.packedGroup 6 0x27141f787b1091a10cc7fa4a858a0614049cc412d825a040454547a382021e8c5614a819eba466a521ca1114860b8c50a4a5b8d9e040441b85050a021bbc366870d0e81290e28085051422160c4e88a430daa1b444e993db139d290e50885010a0a160c52183650e11290e4e884ff0a8a14044e087250e2a4724b3292049423284450ac4ff0a0223de08b88f69423006c010808693cb12343c049df8c422a9216bc3f305ad276e222843314b926be53c96f914d50b5e16b92dd16310fae1f5848d086658d247bd62d1cdd239624684330985238e512844514510d4e01d83529107128c52d48578c9e215a29ec1950a7921260ec9616905f1e24bab47ef84aa5cba169c6e305a511ce25184728f4b0ff4aa9444b863657fa122c44b04891156283845488e3019478c425784ae11c23b2c40325e11b7e0238d8c880b0db42024635870244ea2e9c8650c6916ce2c08d3089e71594b9e44ad89464eda080c7dd0201105600c9476880306542d943e1aaf25b9a1a9c30b2c410b56b4793c0805f00bcb3942ab8aba174a14ad66529190a4e0d88cf684c70a54650422b860a30aa0b9c5050a025a22080d78d109205ccbc687a304c61b7c251810104565ef414984f109e610ac1e483e107fe0fdcbe38a6b05561d941a98073095a5ea418f80e28557141428086cf2f461b2455d429384c6274c1158173004e1e92115c26302e608ac1b789d28457098c0b9978d0f461b7c25187a9020213c427983c5045601ccbd4945301c508ae13181732f1a1e8c36f84a3020213cc1fb8a6b0f0a1404282923915760ffcbe382ab080227b4bd183e109e210ac988802505aa0a4c256954508be282453c80ff0f8e5dd447b890d082a2874bd480b904551d9613181732f1a1e8c36f84a3020213cc1fb8a6b080227b41ff97c707c213c4215835905520d4c16b84ad11ca551447c876514111e961ba82fa8ecb03fcbba46df90922b02252c6930245098e252876b02e6100c3d381010f46048c1318b1d09de0f3c25193730f1a1e1a131c4a50ed605cc3d1812304c61d943c3426382e6100c3d3810104c64bc2349c9cf0a122722266ca4315211296080817308065e343d18ab725e21e9c251836789de098eb8c978e82e704b4bc6826313b604b40b98a5f025a1e8c546888315021dac53f81230a122a141d4878d0fde28a4b2e83e513ca01dc4d7426f8406411a0b9d49113b50406096978d020205cc131c84f150505ce09681011552040409688e30ed629fc2a489fd0c3217dc4ef89fd14fe006c01289e5023e40c2080c8e30a92100c1b3876b04de09dc30c869302e65a4408041738f46275a080c4cd085609bc012876b04ea09dc13184030f4e0084441814507be0a9c0b989c5292204020b9c02708be1294a9d4101804a006c08f854903121b7c50889e113f229840b981012ee51b7e1c380250036047c051854903121e9451a882f0bee279c50a8a8f07ce04a4bba84950dbd20be76f817313751e961c389ff13e22764500849507ce04a480386df8f4a496a349c26f004a006c13a811f04ee028c2a482630312193c5ae8aa686cf238c3d185490a061514280836707ae0f3c25184a1093a296c2668ab114fa288432487910b8a29bc552843928e116b627f85030f1e16b21b3c70906ce238c20184ed2f1a152423a93170c2e1b7c378884f140628dc5bf90270e7a3fea1b3d78d0f462adc26888e308060d9cadb882e86cf1a4c1b38b812f1a1e8c55b8027294e54ea55bc84f15612aa613689c691c7238c424978c855b0ab44e04aa7954e09bc13b89b8954f009c00d8021004a280c13595ec953717b42d648e3af1a04b45448a9b2f691e8ebc687a311c52a6e13b89d294b715241ec849d2b8529562808d6e927f09dc27948e3907a20ec55f47a382465e34471893f0ed6295452d87650f45296e41d978c94ab20ec54c493f9076210c55648e3825a5e3441d8a8a825b5e3409688132f651ed654c87a38a122ada096c4b12f1a04b4bd646d9abde2a8a096c7b515865e3428285030a0229541d4878d259628cc95c8abd127e0fac1b082ab14f61e8c36c88832cba0e1c2468aa313de04b448188e32f5e0b5a52ac7b502465e3455b893f0ed6142454c476b89fe006c28180252e6a1e3c57b860d07fa1daa3c3cab90a122a6a306c4ff0a0618343c34a518a0258b250dca1b0a122852525c4af04ba5aba521c509154d28de5328105152128d6b9b8a6101fe279a42bc85710862a32517c857150528b62a484ff0a0618643c785aa847b00940c88549031a29ec556823d143d24fe428893e94571464554484190823d2a509c549004a06341e0818893bf09cc4e349758f2a25c627f85030b49215e42c88451561211e42c97aa9083211c55888411555211e42b8847158124fe42c8aac9107140c28097c48f6b2144bc647878f1e16923b5c11d0b551bc62a4878f2c451b7ebc6801b004a047409282752e6a5ed2359c02708c51a5e2a2849f2d2d1a4e01393c889b313fc8dd44ad94922124523423982e608e4823447780360084043827101110f0631d889a876f2d744dc43a38dbe28ba091c4ff2f86048c256978d0e7a46ba1aec027062a0bfa091c69302461c0c350976b02461c0c35087090d261acc28183a307820d7497c83d92fa10d76bc697b5076e13c41d5827506b90f0627f97cc876f) (ReplayFast.packedGroup 6 0xa5e1c687970ee908c627684ad13a21eac2318231026204640b9885d106e141428189d7138626f4249954117ea2674220979311d226fc1c787d305e61dd44e08793052e0b4a118c4630b8a1eac098811902e6217441b85050a0615143c086e90e4e5c6440083651386273c4df844104610d9609882f306ca5e4c89d45c5826204640b9885d106e028c36d82750f02126c4eb89c30e1a1234431447d8db611f413a4463823205cc42e81310f561e5c2828503071a1dd43e984630f8620dc28085c5132a4c544eb9063102e5a144e045c582e61eac3cb85050a060e343ba87f302620fbc41b84ff0f621df417789c8895b04640b9885d095913b608c817310ba1b3c256c36b13a112963e7878b28b5128655c969514ed126e4e282f306b62702239d7192009118e249848d14f905464238a8310a62a2208cc1510232273213dc857145d0546b8c815084eb0d7c4df415181465e34abc900502e504c605189c68233028c42c89c68147126c0988173004e006c01080251392118c11b84ad0cce046497483f708e626dc07e89d701461e9427689d310d657b425281511632272a051c49b02e6199c1fb847313ae4ba425681311392046423186e31372006c05185490a06151428083d7094252c49f9827b1376171430582751395199e2568173026227243ca849b0036009c010802512e2182caf686670d660f1cbea4667804e009400d802102e604c44e4879508c625c430595ed0bda270c11b883710be275c25286670d251ace2568173026227243ca849b2f1a13b41e284032f82274c41f89d6895b1acc0b9446382e604c44e487950dc626e424d801b0146009c23185050a0613c443484ad0eea0f1454344ad879a0f64275449b80361b8c051813102e6152428280270a0600842a280250936217c43584e909be5c644e495ed13ae26e43ca84a510d21dd43d5956d26a612b2434c549004a1f4c3f9818d2081126e0b9971910d21e54be0849a9087210c41e8aaa946f13fc2818ea290d304c44e447a18f2a5f02371c173026213fc28189c90f2a18442d2469382e65e34652886913a50fce51b8a02874720f44298ab086d7141428089d50d8904c60b98505004e006c2818021004a0fccbc686930f521f3c09895ed2e32214c3ba878b13a504c60b98693248a26ecad789cb0262128c1f9958b0c3a1f3c3d4836b0582141428197190eea1e4c3c583a31b4e274a349c3f309375e340b989d7107a58a44e943f386d605cc013801b0042009442f886b10d2275caf689d30dc60fcc3be84a509361e844e089c5071e40144eb8027004a006c01095ed094a15242a293532ada14142809237095b5e746e244a594e2290a1b5c58702e626f41b584ad0f02275c2528173004e009400d802110d657b4256979d0ae647ca252c1732f1a048c41e89d325821bb4349436b937a161c0b984ff004e006c0108545004a0dac4ea87210dd21a4c091886b2bda15cc8d4436b8d2e0dac1ff8173004e217cbdd436b82e614142a2850106d61c9c392885f0b061ba42524a87879e13aa538c61d0c3e2b4c4e54a5b820220dc27f85030e061a8454d87ea94232a1c53484452c69238e4718a3282e705cc5084297937a270c14b89ce9487188c4dd49d5803600842a280250a020aeca7987208db726f41b089c682e71c0cba98173076f0fe4aac417382e61c2417989d50e061b2455b83b702e6040443885010a0a48e436d4a3d8a0a140c1c696e48db7274c4e886d50db528e651e84451471276e4ed8a708db7040441b8a8d138d0ede0b982b314860ffc17486cf1996275408088370036008438497db13a602141fd89c3076e10ac22f96a30f8e27121dbc49f003600840428aa50a9200942758c3d26d60bcc0c68d01076d1b4636d86d10daa2ad2431c7cb10335144aa042758c4a30c20b9c54502e61c9c3c08a4313aa275c4e089d1020220ec3e289b512f2266440c89cf0d9221c443789d30ef21b543d8954107ea270c4db838d0f3609d438488830e911b2637693da82e72754080817310ca218c0108027003600944e095ed13a62c743bc8101106e14142a285010e1a1c9415a86c90d9e296a58ec779020220dc3c089d10e2a1b5452dc7af133a26144a5c5730e7d1e0628285012f3d05ce4ea81011486009c00d80210a8a00944e389c106b62c744a5878102e6218439289d12bda1c548ae865922e11e064e0835b091e040441b85050a8a14044e9877907de1e0439282b50d921b3c37487b12c06296a3c0c3ef0ef2040441b945f138a10cc3c084c3139e248cb3e899913a21b543d8494b89fe271cb8c81010f52141400d850300421874411881f0eea2e04430863b0c6e274c4dd89cb142a0fbc11d8131010a26e4bcd86e11296272258eca431382271c1ad971913aa04043d485050a062c74411881f0eea2e0433890ae9703271c1ad810114861524013801b0042009443c95ed02e61e3c4e8861313921c542f8916c963b27044e3835b091e04042a2802114861524013801b004a2c745c088792bda05cc39289d128be1c544e2915d22e210cc328913b109245b25c0c101106e21844e9877907de13248378922963b290c8574b198a92140c2a285010b7e170c0a1864895a7140c28081430b892ade3c2877914d52aa627f850122f12a9600d80a32f2e30f2547c7c7091a10cc2094a8d93a6)))) (q (q (ReplayFast.packedGroup 6 0x295c2488a1d0c761a0a081c3e30f120e5405192ff020623e42c983b5135e24842fb823f071e282450e8a570c761fba082c24501fe01c419781652f5a028c282850106a20d6c1b0835f020a291c52b8a3124720acc55d83e913da0f0496292fe87d302049c343c18b0e10ac00d80250a0211ec4f68103098a28745428aa10a324072082c7890856028c3708ca5179e265c07e858f020604144a093af07821ac44ee89d908d6278a1e0ca2313e611ac513416588565eb40518abf15161b84bc58bcf134203f40818105259e27bc505827307820d441b0816514650f061f48a8b08560e545e68965092229ec50f846b195e292a1c7c35b0f3d0cbe12280ff00e25eb428285030e120f0455f8a8b0dc20fa41c79541085a110c4ca89a114f6282c47592b5259e1f5c95c82f32b1e1e6452c8a1f15320d6c24784c9047e27bc19787b30db10cbe30e81fb28be1c3419743c180e20f045448445071d0fae27f8503272d0f063c28395014600842a2838f088a11444ed89fd0fae0bccac786e104da02840628a4f01be036c1a8837300e62404471438f8a022dca123c395089e28e211cc36d05f501c605184a310ca09dc0808abf0dc20fa40388a7b04722ecc63e8a492f32126a11cc2390e1101c643281010a0a140c3eb92b911360f0495087990c3a287c5518071153108e64328101014609dc25183752a8a117c92f93111416284c53d89ef0472567450f40ff848a152401297b52f1a21e41238abf155a15cc370877f07d255044cb899f11f2220407f842b09c20e8407e870908ea117c5058617031a5db207fcaad0946028c28280270a06461c07f8a49147611343eb92b92b32282c3cc817f05f62a6450f8ef1259227ba07fc3950146006c01283751d7e27bc1c78a0b023a03fc812438f81460dd475f801b004213b2123d7b52f1a21e425182450146006c010824715561b841f49541132e23e41f5870906ea3afc4f4838f08a2280c553843e871f0c0c3c283950d1a028c28091870742401c293838f2612028478943ebaa82265c47c83e90f0a0e5421583a1071e1184bb28a74871f03f41c783f2848f5ed4bc688790946151412280a3003600842b9824707d6461c2288439089e282453c8a4704d602843eb82f306ea0dc4071958f00f602221f5c5732f6a5e3443c85490e1211d430b8a090bea47b2123c5732f6a5e3443c82450dc255044cf8881048e0fac1fbc45f0e110fae12287852f6a1b84aa0899711f20fa42b9899f1102091c21583a101fa2504bc688790e1211d41c783eb14e627fc2fa8ad887d70fa4417884b13f50e3e2a4847c848f5ed4bc6887909460914051801b0042461c2288439089e091c1ba8ebf071e13b44fd438f8f52140c280838f0fae4be46b74247814614140138503147627d43eb92b92b1e1e6417d8a0f147e3bc496489dc848b12b40808837048a128c43283eb156e299453585730dc21ebc4cb899f128225ac1fb8709020220dc051801b00420dd475f89e1048e27e4276c26b087f02841b8808901c5091e2fa82470cd50fde08088370e1211d422f89f914ba17d421f43eb848a56941fb9558848b12b408087a90b8a09141f58a5e848b171425684ed14d612b42e284ed0dc20912276c1010f520fae28284ff0a0228f43cd881d2ab21a9c1e483f905a9091625685c50f52140c384824507d6276c1c787d725f10fae080883707de1de43d88995121a028c276837322760d6c52682f30ccd0916080883707de1de43d8868d0146141427f850106060fac51283730d4e44c41758799007e00140408a6111ba278444b8245013a27e40508d2887d72684967899511d61414280836107d629741798a4d0552123c19692350e1a1b1450845c5895a171455b8a5f14d6040441b86e107de1ec44cb89410a0a140c34987c714ba4ae43cc8a610856040441b87eb0bee27e423587088d6309cc0b246938856040441b84ee8ccf2a3c52e44ed94d6040441b85050a02289437b8361247213b452645c58f5228f43eb835c89df1de41f795370f6113b63bc83ef1e2e1ec2256c7a914da28f43eb84ad06ba1e6c28284ff09da556435383f90ded13b63d48a3d025a207428285010d9a0f24aac44ad8f360fdc256842b075512b61fb84a3014612b4bc697b504ee569427744ad90ca2ab42b995a5230d126e96d8a3288fb1e64b11446394e6142453b436593fe142450242d3811258b2156c527229509d63c997192f8105ce27f85030f325c8a098ca970a122ad208cc50913d5028e08c978d014605cc4e3813110aa274c118c78b2f820f14adc413182325e3405189c7108a275a08cc11902e620dc433885d026208c416983ef04ea0e343cb82ad08c6275c2498365098610ac80283cd2c55118e354850509fe1b3c35386d086cb247c98a8923133204c424982d307de08c441b87b10e8a1c4c40b42ad84ea04c40b980a308f909d608c817310ba275c16982310d5204c408c817310ba20dc24982ad04ea126c3e589c32f3a1b5440c42ad85a608c441b836513860ab44da89990daa5502156c13109260b4c1f782310d5204640b9885d106e5e744e286d5102e55045e6874d132a11044bb89bf0d620bcc15643658262124c16982310d5204640b98867106e270c1f7850509fe10b45e686cf18be1b42169c11902e6219c4e94231823205cc433823113a5) (q (ReplayFast.packedGroup 6 0x27f44228a0c84731e9c3c585050a061dd43e98fc92e0a13c20b4c0710f4e05a43d1812d0946100c1b3876482d3152428087090e060c0c34681690c32161c98492711b963cd20b4c5011ade01c438186e70d1a1c24181962d00360084bed80892bde1edc3dc81190f4e141427f8503004a1694092816907a61dd418b85010472281c79691d72606407211cc5451d7a2ef465a41519516297c22889fc82331404b1680710f220ff408c83ab00e21e9c1c693ea8233046403887a7071a141428187910eea152427f801b004215142808c931f922ef42378465025a1f6c1d78861103e208430b87030d920224af7896d2ca60564117815102db2804501862113e1054611e8b7f2c0e3d0208cc071003602a418f8c92820b4f0c8c3410383924e7207dd291204901c614a8709047201c4b47829505660412038c23901f60a540b68105020601c405185490a8a1ba452882e5065e0d7c1b58151163213ac321811886d71514390847306d6028c4018549004e15143d686770c9a101417d436b81461524013802504da09840c496c286bf0f641e79004865f0a543844239852a08e438442b3967e401211cc4ff0a0a317c08140fb820a5c6414a8709200a009c05182390a025e04b4780fa852b040c380816d020a01c4051802710e221bc13b82952b460dc214ac0a302da01c4082887110de0dd4197829504ee006c01085010dee0acc04482d5124e0382197c3c907aa5572159c0a30a0a15142808ef126de1c9cb064295814601c4082887106ea21bc13b816d052a0acc1ff948706e10ace051887106ea21bc13b8027003600840448ef12f924dba0b6c105106e040c03880a30a92141427f8025056621c44378277099e137c197870908ea1d2422f8165031a1f6c0b6838f0d4d05b623a801b106e028c13b84df099e1d2422f80250a92063426d85030d9e4be41ee816d023a0d7c27f959286bf0d7c1b5432f82060e540b2832e86bf0d7c3bc877d15310e5628284ff0eae5a3c353432f820a01c4159887109be133c43780a304ee20dc08185490a0a140c012832f08ea1d2422f818d0fb61dd41c7c7770f320dac370835e86d7006c01281250a92186450497951d790d7e22f847506be29845368a5d13f25e2c2fb939486bf11d400d8025024a152430c845f031a10ac5e79541132e2504bb689fb13fe282c2c793ae865f1c24159c805020b01c4051978d0f465ec408282772e320acc1bb83ff127e13c41ec8fc8856701c4b8c81030f461e4c28284ff0d4e5e3408280a32f6209dc3d185450a025a3c7e484f106de1c9cb7682d4852f0c9401c94c08233097c1228118852b1404b0541038a02040cb16410590860e8c560410394aa040c381879500e2028c27f8503052a1eac37a8081020a28dc3d586f5014602041e684ff0036009442089752b265e34308880729590a560b281030e061e5403885050a061dd414a829710825e343f98974852f2954051829701021be214bc1030e061e5428184ff020b16ac3818a550036008404483bb05c6028c0128105023a11e49864295820628dc381415182a221dcbc64105804229544be87030146006c01286f9020a02041bb86970776201408e826b09d509d6b298245848a2ac44ef8a20848b091450c861f142d09163118625153904c627f85010b4e4c1cb1641198a02594a081c0710f0e04c42a286e1107a1c0c081950d07de124c08c870d2ada1c9c13a85090ef626544cb931511f2205c3e187cb048a118c53082f3246228fa13ac49307de20f4549978b132a4c5440b84a10f860bcc1228a4514ce0d7c2208bcc823301c4082836b0f0e140408c82950a120a5a081c0710f0e1404081850904ea04141b58295052f1c4c54a427582621c0c0388787107a5e34435810328c626744c284cd0dc21c344a5410382621c0c0388787107a5e3443585450dc2028c27f850115265e2c4cf88810232275439386970df20dbc1ff88051de213ac08182371632045c1fa8c05153d04660388501020a0dac14a87131565041637c87810ddd040e08c89e681ff4aec6ab407180e21c0c27f8105020603fc3d04103820a2174bc6810300e221540984105820612c43e780710f521414281850102a25e3408283e302ca1e844008131099a1b84aa08573133e26848c3896b259e10b4220844308c60d94ac78a1b048648ec334835b0c3a18842df8a4105e6294a0b2c4ff0a0257a2082c7a90f9e09140388a670a120414530410382060592122c5050a060a5a0b2c07102620416b8c87a0820701c4b8c87a12a1a217cbc68853099a028c13b885f00e21ea428285030a0219f46b7962d0ff61be417184f080e309d403840ff8c161042038c5050a0609141ca80ff00e20cbc0818105152e1e6495c8173090d0416081832f0856091407f80712f5a13fc28186e1179e041407e8d231531041612280ff00e25eb4197842b02060414aa08bcf132e25040b2842b0d1a1c2418f87eb29963d120b2d541132e25045e780fd0a0a140c3508a5b09de4ae43e38a72820b141427f8a8b14fe1b843cc9541179e265c07e894114b61a9a081c32f0856091407f80712f5a059408182b31511040e12280ff00e20cbc0b2842b2f5a041408182b38dc232945e789970b1e25043f5410387c61e24215810313da0acc491892111f625041d0858f0fd50ace051838f0986) (ReplayFast.packedGroup 6 0x4648da81af0cee19340b98aa903de1edc1259373119e1f6c21088c3081a4ffc83641198a925b62080c4ff004e46a427f8027022a028c08c8501233a00942968a151552020437c84ff0a02009c8ce852d155228546a48d4b0246140c0969141019e5dbc802810125f2059440f887082cb13fc2808027233a01640518273218e051c3278549236e19dc94494ec825b009c09185490a061cd40a8900525f220743ed8871093a05b208cc02709fe35246a581150246006c281802102ca46e41188a1501120b8c8a081190e6a21740968150846313fc01391a882cb141428086cf0dc21b5c3728abb0b0628c208fc1fb222606bc01b94dc823b13fc28080271a92352c08a801b0a0600842df8bc10c6e28540b991a901122aa41719141023305cc55480270246151439a81510e424014beb4115822a0594013812309fe352c802411582e62aa40b28025004e048c41b80a30a9213fc2818613023a21e443781150f5246a48da857302322a44135877d2f16265c4a38231153a15dc2ca80fd023e0a92118c4ff004e04748d4812310de05cc5548a150a0614042df85c310464c6c0a8818d8e6a450208ec1731552009c09187b7023905ce01384ff0a0257ac540411d8f4e059450a80270246006c28180210a024dcc08e881f0b7e1c0c9568089251a1b9c01384ff0a0246a48ce857314562a7208ec1650f4e4dcc01381230a9221d43ed840311061f0408e816d804e048c0518503054a040422f8ebe82a3009c26c411d942a006c010823c822b009c27f8115155605b48d541158ae62aaa03dc1fb11c1009601384ff02ca352c01280270246063411c93730fe608c428184ff0b5628540518549003600842a293df0c2e04540e980890d9221e4441837725a500960c6823926e6009c09187f30462140c27f85ab142a028c00d802502e601ec040811d07f20eac384846506b901ee1188173031a08e49b98245004e048c3f987c30a0613fc2d580fd142a01cc2f6801b00421514044816112da05640a8807b110621941ef82a70576091c55f8a6d14661b843bf91a923761cd44c34247804e048c41b8ab7048e09c45188a0907ca114412c4271804e048c41b80a30dc255045e789950856114498a8ef113ee1f1450642478a0a14045358a2504e21b8416b923706b2293203dc0270246141427f850310e24ae4243807b13b645da03dc027024620dc55f807b14da2a2cb3d8a7a82a3009c09184ff0a8a1404b9c88612b221b9c390827102a22a8c5618247157905463c2815084e3009c27f850114d2298c53782478a321c4c8d24151804e048c41b824704b211140a842598fd25814b19424787c60f945144245804e048c28185450a0216fc2e18143103e4d8211cc79904630634013946b024506364ba83eb0e0505b654b85f1157d04c640f92f8825b1c0c40e92f8823f11d4b98411982322a6450585f3155904665bf97bf13fd03ee6c9822c804f009c07d410181460dd438440ff9dd63cf4a678f2a80e3094c677402782021404b1680710036008408c8089080e009c05180d30f161e9cb8c93730fa6152427f80250f7e4ab43fa87f301fe52b4177818d1d960d9208cc02700e2028c2a485030a8a1404b36825902b619242e18274820301c411880fa81ff01c407d878b004e028c00d80210a0209ac132826d02025e3408c83a9011209ec07f97c08233040401380a304da0994135801b00421404169978d00e2101c57b82b28203009c051826d04aa03ec03885490a8a140442d8649163209d207dc02700e2028c00d802114a203ec13280892fb6295207dc0fb020204b4528802700e2152464983af10924c1a07dc027014604040968a5101a601c42a485050a061514012850101f6057412c82731ade57bc51681890f6e1914b2982452572121c5ae816c81f714046b7801b004229440448071004a047451685ad0a021bb41b28a3501f5040601380a30a92006c012850104ee09c413586170202138408c811d2c5a028c135807104ee1bc42a4802504be062430b847701a61b245ae83648233009c27080a304d609c40388403003600943c883ad0262047a080c549004a009c051826b04be062413b827100e204043d18a1f29222ab450585490c2e01c4282801b0a06009408e8a6d0de2091c54c92b925ce29ea013c071004e046414a87088233046401382390e0e009c19780710036008428083a905a508e603880a309022ecc1af870104710d7e240978d0c1a4b943e7827a8473028c2408bb300e21e2cbc697192f8208e2197c027020201c42049735048e1efa159c4cd10b2543214ac0a30f4604b41ba8764848f01c43c5878d0f69009e03887a70a06545c52a8027054908f6bed8088804f0c54013407b95160d84519402780e21e9c280951714aa028c08c80a1200a58b43dc801b00420094013836901be5f6c05c82f3277202240ac8b5e804f01c43d385012a2e14142818a550f6e1dd4051811901424014b1687b9004e006c01085450d325f6c3738089057e0c4403d8301084a43d20b4c1691516091c52f416982d229b42208a4882d3112451c411980e21e9c0b481192a2e401211cd50d108a1e1a08cd7192f1a01c40b4878b02321e9c2a485050036140c2a280250a021dd4be08fc9277e1f4c0c6823904f659743b5811d047a041451a85271fa2407c0d29002847b))) (q (ReplayFast.packedGroup 6 0x149c7a084ed2416534c25044938a4e124c26785010a0b530c7a245018a4e124c79044cf8a5e3772249c4930a02530c26745038e6a458a280d14109ff1cd48dd449389de124c8b144ef8a5e534c73744eda36a530c90544d9806600fc72444cfa2c61cd490b44cd89764ef2264c34905f5131e4699182898b15a4ab692770809130e0d8935d299112b618b8c108947161ca96447d808e11f2250c52f1ce1126e1459274892714bc39a8eaa89230c141cd87e108b9123e8a18735238104e602080c70271121e0d881991c2d11f623e848181c251da23ed5871e2911ee36f9413274d11d6049956e87df1a3493e43b58ad210421c4c5c91ae90b4e869846b076a11d41698311066e523c17e94a10572046439142d387de0ed41c482d308d611d47778045214e0c4419b948f29260bf43849441050a0a3415c868d0e461c9495c84a90ad2226c654885f06f20b0492585110616161c2cd918b1fb61dc485e447786361fe43844475a1d61cb487642ed86fa0dec14582ec88e72b7c3b08ad4886307bc218446f883e0bfa1fad44107e90ed685783b508d70e24a6183ee8037006cbc4446580365d7209ac01b0269118e00d96de88bf006c9b14451803633d2227c01b2a25111600d8f508887006c99d443f80361f42208c01b2701102600d926e880b006c2a54029803600a21fec419068a0bf21fac01b062a5d542b696df06922b2417e82fb083e0a3415c87750e52178408a43f38036017c2b696df06924ec40c2830105721c921f7c527218d0fae2f296cb26b10f468cb93368777006cac443ad803e523a1d1c02301e24992169c389008251dc16980d507110b4e16990ae85af1cc4384880322cd0b4e1d182d301c2010428682d301c20e8c1d682d70082006cac483172b0251bca2083b12176429c182822d1fc63d941cd8b86875b434c16983a307760eb407080410a4e006cac490cb2172428c1828317294251bc27890d1208e08b425e820317110eb616983ac87770c5c39a873d0e12200c87d43a385a603841d183d121563db41dd801b2162330c020807d2b0e0c7c9ce8fd90392411c6a690b30ad2152c2f085e30a4e42a4a20974b0eea1d6c28a43bba15642dc39690b529860eea1e8c3a305a603841e88c4529861cec39e90f887cb44c41f1c03b26f90f4662283d10e7a436a1e8c5270e7a43421e0c40d05f90eb62938f70874742bc1d682d301c20b5c1d194c307821cec86c43c18746530c1e043a3803649bc02083d10746430c86a90d70b92194418b9741299a3f7c0c8892c87a7163c2fd43a3803649bc02083a30a4e42e486585c90ca2428c18283172e82533438487071fba06443ee868d073630442fe889d12b6495c46e835900090f461698f74879b0a1414d43ad85a603841e683ac879f494ca3f43cda9860f34855852d21690f36a6183b4878314b487543ad875a42ac1ddc52721510eb615982d321a603841d18f75008253340c883ad076b1cec87543ad80360c5c02c904700fa1c1c2938cc7075a432c2b4854b2702178497c43ad8b9e1944a3f83a9982222721d1c52721910e8639690b4871b12ac980834e86e3340c17f4313a84e4ffa15bc2ff09560ada169cf0106e20b4c1c683130b5d0e7e00d96df0bb6177419dd52f2529060600d935f2dbe06049e642d385a60cec1b842d385a6031c71785271c590e562e486510bf90dc6ac682d306e10e3e1ab8452871b031c1c4c2d31c650dc671487351c750c4e18980c286770d2420a973a84f7006cb6f856d2b1209ec19d86b70e0651acb7b872086d7426440d43698f5656a2033c56d019655b40334367a0260d9615c95ba86bf15b4809956d0d6e09ea1aec19d07a10cbe18e943680d3542c03442ef862e528216bc73521d90b4e29790d285a31cec89842b5a16e1cec87b42b3a1da0a9e39a90ae852b006c3838709067e15b480996df2e961f44963952f07b60f241ea85e7020109ee00d856d2ec6521213ac7f128d909ce2b4967884e31c7c26342598376590a123c97b1e690916066906484870e241c5887a847b0ad437492c6847739bc0678f96847322b46da42318406157c0d194dc83bb5d1c7314173809616a20b6cb31048608fc11d8b3282d31e649d441658b9e26420a8c1dd2b02177c091412d873636d4b464123803603cc0238189296208cc9f3942a821f420c8128fab23de529479a410b8c3a07ec3034003821e000c085411d80b2156c60e800329bd046600d953b2b12226a08ac01b1e15044e1f6839f13110406117806881473b94823408199fe0c02013d50722de0b441679104804b00b4010c1af29c9006e01280270246045408088670036008450a8173047a2aa2012c02702460454080886710c2047427f85011a92352c01280a30a9215142048a150102044c79080d5271605cc8d48aa922825dbc3db816526e6193447e87db094e1cd41ef82bb02a1044e50a84ff004e028c13990c7028e048c430864f0a92151408c9177035a044c32681ef0496233c44896cf2225044e27f8027014609cc8639177035a051c091886710da193c2a486770c3205940898f9702d2033c1819141013612ec9cd411989fe009c0518273218e051c091886710c2193c2a4854502324044b4c88fd236e19dcb33906d03e6341208cc4ff004e028c13990c7028e048c43388611a92352c32785490a8a) (q (ReplayFast.packedGroup 6 0x1ff4381469982721a6439e8f488d3315b412986a30e065264ab6898b0d321ff44028349073a1dd42be85e70a2a4eb400c830089db04e475b44cf924e133c9d8411f911e03e649e8d7481cb047c07c84ed237244c48b180e5071f0eec90840e5a8aa223c929954703de153c02c80b10642224c456889712322374183852f0a2e5a6ca3f8e9905a6424c0228d2f0bbe070494596ff2796463481a840d01ca06cc1cd838f0d9113b607c81391e8903e608f80f90d62530c8a085170de213b416986f5a36e444c01b840929be41b2276c54f0dea444ca2a84ed111d1bd68db86f180b2145c8899455006e0c1c44792532a8e5a6ca3f81ef05a641b469785df0382063ca0491771a02103480881b30736358c8de46b18d6203e2312c019011113b62b4805924a624d40589547064207bc392940127a103e607c84a18a5e396207cc4a1023e13b412986250a5e51544479253016e1fdc404839d0b4a3a5caa381ef00b2145cb4d947f18520b4c70f877501f24f2a312c73d2da644d2250c1391e1204e47908139023e14bc351946b0c49047e08f920b023e1284a6191b48ddf19142d8949f0a35047e08f9163023e1284a6191408d6706e4b5d411f8d66047c377854f00b244c4a2a888f24a602c4190873d24221db490c46ef823e1acc25080590a9e530c88994550e7a223c92980b1064246dc3b691bc8ddb173c1a380e9081a577a08fc6b30942016428b811f2262515401b888f112a08c492992812a8e5a6c0f782d3237219442e48045212614446978587231a06e42fd411f8d66128402c854f0a2e530c376811f05a51bb632885c900b2153c8899455006e0c1c44b888f0462237448c925320da02c4aa3832106b60d640f78d2f22ee06e465585872d0240441cd845327060a6a371c28506011ace25081391e8a1ac609c94c31e4112862978e590a5e3a54250852f0ae62c5439e80590a9e3924a2a888f112a494c94080b106421ac43598e730eda39e2359c6a3016e1a0c28785130fba171c2c3804b0c0258240da8e108d63172473786838d4602dc671850e894314bc25046258e7a3792250c1391bb90f96a109524827314b41f280950a2e12849e78138894314bcb4594d316290f961f284a1012a145c29681390a5e0f943598e9481af035c1c8857781ae0c749ea951f037a1a0a239c39b08e50f9604a85170a5a04e4a3d85770a5a025428b81390d664a5402480950a2e14b409c852f07ca1ac43518dfa87cb4a5404a85170a5a04e429786250a9e3834371805909f21a8c70f831707c91ba6a908e128dcf1cec8b246e3809206f4a6646e183ae1b7e18b94cd003257ccba146db87622e5a36cc56906e2101236bc40d10351b56ba587068da3197c16946cd807606dc182839b2f221b26182839b28351b160ea939c8d67034cb2546b1819251da34bc46d1a591a4e02080c72cc24e7a341c0192e8519ae40192ef282d19a618b84152609199e18b84152e85193639a8f868c4b025428b86250a4e14b409c8b1516de46e20edc31903b659d2325c73b1f05192619b881b21321c8a321c73b22bd120602394cd039e120231dc73b1c7d18de2b483b50926204435b9430869b192c172834c8c4b011c04a85170d9e31a409c46238ad6370230fc7350e7a4732308c67d09e21334591460b864210da267c1ef102618ba09cc1390a4e133a2f9ce67080905462ef81508b8b177c202439f819e3c220e6c7351e8d063618a8dbc82a30734a114139827206341dd852705a60e7c2f9804901560b4c2e2850d2422463432c969b114223442978e992a42458cbbf90490352424c0a890348be702ac8db865903f65a6c45088d10a5e39bc02095210a1a45048bb9389209206a483681512021171603e827b065e1a8ca6180b701c2315430892a2873f0b4c29383bb00fa17142f98fbb1b560e7a2f9c5c500fa17cc13d94c31bed17ce2e2957f00e601f413d95770d4602dc7dc8f5b01c2059c62a86590296182c56545c580fa3e5c8dc827b896a09ea281cf97041245020c6c1390b8a149c2f9852f031a5484737957f1d3106360c6861f2986140a2f9c5f30c46548473b957f1d55188e8dd861f2986485a30fc0ab2a8517ce2f992172afe46ea2f9c0730156550c8dd42d78e6a0c5c16b45c58a4e14bc18b861f0be6171474c461f9f2e5634737460d8cb2484a266c4cd22ce12fc89d46079f2e17dea618fba8beb3a6c1048df68be70124a1a42f9861a107417c418faa8e495c0f7832120be063a2f1d3b903de1a222e2d5631f75170e7be80cf21f916b69d187528b57048cb3a45a58ad21044262412d80760c140964583801a5a32277cd3303920384951412d835204b209cc13909de160c2cad5211e89160e29385828b27005caaf43eba6b20fac0f64583a986548479044ef89de3d1409c84ef0a4e51f479045778a4e13b2277d5fb0a4e13ba250c5272369124e2b4843f0989019e18e80cb00ce4dda09cc5270926128409c84cf8a02133a2a2c4630b8e530cba5840916ae3b749ee450583de0522280c5051e4104e6169807d0a0215148dc916302724634622854b8e7a486209ccdab0082197c0d881392ef23eecbbf92108a9310248494545a986197c8a08545271e45dc7cb81b12efe46dc204906d17d207c445088d12305151662285198e7a46f2280c4ef162913b62978e6e8943) (ReplayFast.packedGroup 6 0x448a3d3c66121b91e9665e875c8f471954bbf475d8ede17ac3ae86a68f4303cc014479f81be07b4567919715a91e6e0318faa8f1354c420245858aae16123c3c789230d0a5614a87871d1d1e66ba58bae8f235b8486e4789899a43948564787852a395c1658e468f0b018c79a4781850a461c3bfc31509910a56a83915b059e44020a0d01302821eac14a477d8a2e32023bdc3d5258e4bca3bbce070372383a3b5d1c1036a405a3b2c1af034e40ea3b0c1af035a4652305c73b242d164611b9183097607bc30583628b1720dc33d41338b22162c099925c896b41441ef42f785ee00a217cc311291e0bf417c80230516108c0c48cb920a207b21fac4b507ea0fca3abc3151f011d4e3968f4687eb0c541fa474d9bc6033c75d47498e6e44d23a2c3370622524c17d870929421e4c15c828d09251c5662882f70d111bd610695cc8a5b1cec88140638a5a018a377c5170a05172e74d85b5819e3ef22a7c72d22c914be352869f1a55140e06c849889270cdc40d84932c29126619b83112792206c1be82b909a213a494387230ad21f5c41844199b6618621afc15120a5018e297852700c504e693f96c2817b0c4405e40e5866e51ca031c06302723d14072806302721404a3e8dd680c7149c0314263961a4f4a121d4c31c09018e12180e500c651f48984243a226018e072854f006e0d7c03191b904c6090c185850300b2537c20c81af2af6537444781ef03f6494c92b832121264844377918c8833464c84d923f243e112c63d424386be018c07291b904c600dc2a78099112e223c48c92530dea5a6c98e92572a8e12640f78419035e0c8401b808f09f2016412194df1b52424c90885e52c12485c2da82f9231910661af80632415098e01b80e50a2e0b4c131830306161bd49058419231a2c5426e80d92422172c5fb954d2125172e4479253249e495caa3832103de0bf46978279081a424c2fc9034883301642a782311b56463484984831a5e40d40f785ca84c7145c16980e52e3200dc04c888f24a6140c29792570642482c6d58e99008a32741ea83c704c6484498c86a5258e1f0420c92190e62336c90b44198ce21062131c0451b560164118909304c640d43b885870a21173611e87048b9706d4a6e40638e8a018a2dac93500b213e419387110e2a22d428d85cd0b9616d44a68951121e242c20b84b9072e114a3a2d47d01c91bbe2f282f887f709440a393a487d707b456e423b8ca2172434140638a5e03941af823b236a00dc031830306160facabd94df111e494c92b832122ee3e0483643eb81ca0d7c11d80630616145c16983fb1cdd018e02c80370272153c28b80991cde223c1719253126a495caa3832103de018c16994df2d365dc48db85e507d621342b486ee87d746dc6a5971923761cc48de8311291e0de4011801f00320a2c94d83eb02b20222031cd4b05c65c6406c8c99237a1cc48dd806327b202349338015248e4942389c5e52b6908ee072947d04750b6e2b582db05c201a220cc4d329ed08ee072852f047502f606883852b760cd400f837d017a1374384820d131d0d7e01b80e50a2e0d7c169807d08321c4ca6f91b90e8a0c2c849815123191d1601b94df0a5e02644478dab1d32424c92980452632144492b8597064254bc188842705f91c4e20c86f581ca140e297963a88330d7c28b82d3006e039420c830b0a0651f4a6f838102a241b2281c0e506be1064185830300fa1bd4a1b85028deb03941af8419061651f437a45f38be61c1a281c27b0a051bd628182090beb257c8be450392be3e3220cc35f00fa145c169803701ca02644479253083214bca6f969b0a061bd4a6186a318523a5ca708e1e8a0751f48dd8731084b4fc48de441980fa106413d86070a5e37da20cc3510832530c29785f48833140c8dd435f8e260d7c07297190a5e1094181830b1d3236ac8c6804509ba0764407848908323272212c7130a5e0d7c0729719006e026444792532c76495c1908e991b56011498c8511193a165ca978311084a0bf2389c35f23710feeb5f917686bf0394a3e852f01ca0d7c181830b07f65afc1c043fbabe639821afc52f01ca0d7c01b8099111e494c92b83212d160364b5f94052b360234808838104ce0fec1cd81b315a91bc61cd81b3000518de19f836926250d7e07297190a5e18dc067835f04765b4c49446378c0e37da250c9a3124d0396293863701ca1282368cbf720b51a76351873128d6459a31bc63701ca530c8b14637a282039639a863701ca46ea34cc7f110e118de39a80e5242e530c2978e9a8c0b05440cd44ed82a24432072c0e509da45022fbc8912af513b68b1852f29863962072c4ed01ca17dc30286992371181607284ed0bee14bc73791b50e7a46f43028dc7236d181627680e50a9e1814a2a805f111e24f432883888c0b13b407291130bef17dc34e96fb0c6e36ac23185dd0bb654bc5ab86050e0518deb7d8045096a18da34ec52f0d323a6231bc56d0a22144c2ce869d1a8117de2fb852f006e04e428b86372df6515444a92812986482c6d586c9242252e436885448d935bec02293330a22310c16946379d323a54612873d1d3a02dc3ee88050ffa398c31b81b92e3a3a5a2fbd13129861ef2072c0e51f2e039429785f71bed13b607281391e4204e4784813909da3d1234cc25304f513b634c84ec8d63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4856952d22b104b6031805919f210240208103230e06dc2c787c50b1e06dc18b927d0e121a343ee8ae72b9624c449785c911ba22bc09690e08f8b4294a9691268f671304330824c8d270c540c085438e0e091e2f385e925f106060df942280a7194c79f401b87c6018c00d8f371f5a118c26191ab00a603e62958e8a80a7031ca3d86928037018c07c81810f0a1ecc00d8fab07c6018c27c84630da600ec2618e6d20d644fc029809301d20b24123888900f2052c2a190c4848f00ec0098285062e132200dc7b300c6006c2958df480370f8c2a180630a5615b4ab684630b1e307c70e8e3101d22c84746801b048d1ece1f180631eb2382c231852b201e130e3518c550afa130a0c0c0f907c6018ca6181810f0a1ecc9c78f948f670104a3c858f0d2631b46388f731ec603a45908faf0ad20ed43d7c405048f178429441819eb24e3c76440f987c6018c07c87cf0302091c4bd8faa848f018c7d5840907c6018c2b684632ada179c2f4824709861df66a28529a5f249f2261c6a3016e34dc62a424780c6091c2958e30848f018c0d5852b1cae307c7238e8d25f23614381870712b61f74181831f123236848c3418180c63ad412380631bb6014c77d803b1e0e0b240718eed0356052c03c888d11a22ddc79f852b1e3e02dc40280c281f30f8c03194c3030214a407c8f851d6a3dfc7ca8f730082040c2c78409230e3ebc1cd84bb060a3614261895b12ae1f7446e88ad0e061a3409640f987c6530c031805f018e3c7c77693f91e72155c2e48d850caa03e44a9477b8ada07bc05c93750c5914a637a8cf91d6906067ac8ec9018f031c0c04503806e537a1f1c02506cf018c8f6402587c6018c28b836700b21ebcb8c877b0a52140c01287ef0dde00dc3d987f48ddf391c8269127005a08c2012d64f2e3201642ad80630efa00943d98d91226254c401b940903de53740dc8806804b102402c855b00c6009401b87b323fe008487140259c8e429401291268daf47bc11890828a070f8c1b387af0a521a5cb8c85030dde018c36b80370f62223c40c90dc8f632fdcabd90468daf018c852811d2099140e20483e306ce14a434b85170a0601642ad80631002448c01b802121b914a63bd87af2e320d9c02c855b00c6145c29487b10f8a1fbc3d98f3b211247fcac3831d281e080c87886d68fdf593c34f804b0ad255b4bc1882927fa14423e2c0ab00c61f1479d940f1d611f1603187ef281e1f123f7c0ab1d621f162988dda8f6314a41f1877d80c6456c2988e568a53018c3be85288ef70d9c02c809100c613e43d887c5103a205c01a95c1111e224c929924f24ae0c843bd87f921111dee3d8806306ce0f8c34b87c5102e570444787ef0ad21dec3fd47efa4a6495c19085170fdd20763e283e306ce1ec434b806308121fec40e81b52b82223c44a92532502495c190877b226247fc40f918706165aec41e9206903f0c6c22587091042481a3bdd5c1111e494c92b8321112a4a040da8063103e1dec298882f230e0c2cb5d8e93107b13a41888831ad3e1efa417c31b08961c2474988218fba4db23bdc0630ef5207e03185311d1920760318817a05614c47054807a47e461a3fdc0590ab6018c3fd88070a62438cae891fe900f3a34ae88e308f8b0f8c34b85170a061ebc1b387b12e3201642ad809100c613e440388bd0f8a00dc04b888f1126494c92792570642205c40c80370ff2411a40cd253008a018c08e87eb195a5de240bc0631fc204747e9480786ce1ec402c855b00c610243fd88072ba24372403c4091003018c8f747fb9fda3bcc7f09029006e53923fcc0e90bf24e0c43f47b187c61ebcb8c836700b2018c3d8915b1b2240ac79d9521063a503c747870721c6052cba58d5f23fd1ec629487b10f651f163e28fec8feb422411891fe8fe715a43f7c7250572529a36bc6d706251fae02c806329c62fa484347e9a01e39b4862949723591f6e0ea93d48f63018c3bed5211e690d9e1f180630a2e0d9cb8c877d22b61ec47d8477d8efa1f6c03185311be91f6e1b385292e32145c3d8c31102811dee2988e46820315b419f87272ada118c809974b0f121dec11e92c7175e0f6c1e48cdf02011df62948063019e3eaa294c3e30d2d0d9e1f180630a2e14a48ad83671f6114a61f186970efa018c06785291f291a5e031915487c7018c8f6806323e21ebc3d880630d2e0124b8a94cd03220f8cac381cf230e4a546be90dd2e961f468f796e12efd0f8e34b87af0f62145cafc8049062e5104a3b806301a61b4c1f181030812461c1d887cf0cee0c141cd879117710f8e18b80590ab6018c27c87cf07c6420a3e7c06320491f2e36280e12cc11f1685296f520991a5e28b95f90f621ebc3c2805900c61a5c3699455111e494c92b954706422c940f7873923ea1db498c8d7d23de1edca3f953121051efe17d8707050a546a3dbd1ef29c651fc86e940921051a5e3db87af008a1e140318697230e06e404d88971126237445686d305961b3481246d380c6448a34bc7b70f5e01143d8878500c6145c18a975528821eec89182cb28aa223c929925706420bec17e8f81050a0ae4925868d0d2e1b4c0da87bd83463f4a3dbc78500c61ea23dace1d2b7e39b23d8c06323e2018c7d587b10f67018cafe47b18a2e1ebcb7d83f48f5f018c7ae91f087eb01141fa47a9860e) (ReplayFast.packedGroup 6 0x130c0318fab09df0d246dd8f148987018c75a8ddb189609ec2988f3a87e709bc00d806307e60426020850d230e0eec9e7958d062e3dcc7bf8f63045a3ebca5081f3060a04221f9c0630a2e3ad4625827b073315b41f98349062a5d540c68ac906821114963872884df018c8aa801b04de0e640318f350156018caa1833887330e643c2426f8156006c03184c30f0a0eec27780e123de018c9dd9187077602ac11680e72a8e0c5c45094a115c6234413744ef80361b843c244c38156006c0318785279e0eec11684c301ce551c45088d10969130e031801b0f0a01042869187077602ac9e7822d224e421c870830503e203d225ac0410a1a461c9e7831701ea52841374473a4f208aa1ccc0412e010d9eaa18c8084df0c1482690a52256065c6d240f5808203d4a6641098f0e13c45748b89062e037a07ac317008251dca50930d0f0e2e22073c1fb04dd00960cd81a11fa5006e1cc80631f56006c073869706ce0e6408480250232018c3d4806301ea07042ef8d0108e5125601a959688e747c41e1c73923e903d603185170786074c49991a91afa03d21e1c06323de018c8418bf32049046628b8d6e804b018ca6191a900c63eac0318039004a5304592832102ae223c927809507860464239810e82330f0c929954703de070407b818f2796340408c84230e461eac35e93a324a2164a1e1c5472be20f0a239c157111e494caa381ef00b2018c3db402586060c2401244438e065c9430943c3880a1c94733951c8733006ca5a836780c64374031912302120d9c34b80631f560164400949b29c50d9e03185170036039c1b383992352545c1fa4399a9865f3413d43678da61a5c00d80e700c6145c18383671ade4374a8b97a504f63eaa1b3c5170212594a088c39b1ab9042600d83bb01cd03d6022815d03a603d42cf93470b7e14ba012d5f3230d006e03195b100c63a24031958300360d9c03181090d4602dc40487f7073a143c2cb8d7d2dc5006e2f6801b004a018c74496db0221039e031915501ce1b4a0aad4e702ae4312073c0e700ba010c1f194c306ce00dc1839455111e494c3cd92572a8e0c8459281ef02aa057464a83990ad24d541a68727003e20ac4148d2705f50e663cd805900c61b5a1a6d2532a8e07bc92b832100b2156c49a85690e4a1c9c35486bd1056146c4be85b10969055692983e329861e6caa381ef24ae0c8402c855b126a025402e80df109a0c8c9f7940302aa20ac03093a329e90c8e02c806306464374a5791ee86474314a7191ac85231f4486e4155a4a6551c0f79257064201642ad8935008615a4a01872510561af4042897d29d104b607981bb2959039e36983e300ba010c02f84430ada55b41a6836728aa223c44a893d11a2017c03190dd124e05240d781ef0f6647d441191ef2dc2155c1c4405d80c647b400dc06322aa017400d83e301ce1f3cae0888f24a6495c1908035036a01640558095011e018c27c812d01ba055414883070dda41aca1b80b7062a1f748c381eb08e50a4601a8059011e13e4888904d286e0c0c376415580ba006c03183e301ce1f3cae0888f24a6495c0da8321112e246436983070eae461c1cd8109016e1f741ad845c825b018c1f180e7298646a2073c06322aa018c02e801b0f9e57044478893115a01640da94cb0b1e023c27c80e70da60a44074908281cf018c02e801b0f9e5704447925324ae0c8c44988ad112e246446e80390ab601640da94dd03de14ac2c794cb011e13e40b8812d046e448c1838291001a039c69791870de20e6c14d82c706ae055422e8453116e1f1c4868416825b017400d87cf2b82223c9299257064206d4055809500c61b4c3ab918707360d643cf405d80c6455402e87cf00c63eac00d95c1112a4a040da83e30ada042435180b729321f742e385ff0b0e143a084c06323510176ad9801b0f9e5704447924f07c6018ca61805d1f2a04244d2906a8213018c1f194c30dea431402f95c1111e24f49fc812d23590176039801b0f9e570444a9281112622b4447806300fe532c8918307098613bc3be858f249e00d40da808f09f231bc7b185cf01d22634a0885f9052204340848129092a01741cc83c28efb018c28b856d29724d6c0f794ef2ca513be2618063006a5704447924f112622b444a92810b1e420c12090dc8987163cae088952502018c28b84c30dea5592261c4c327f25592261d6530fca4372096c5570b9219546ba401b86ce006c031812d0f0a45541f187c50f46018c27784c3062e50dc8d68d4d20d5130e1f180630ad20ed4ab68405098617843be44ef87c61f143d1805900c6102436984ef037a0c5c93e8d930d42461c1d881b716a513be05580e10fd21a8c05b8c5509de19dc3ca918707620e6c3c88b128f47018c3f7852b1c3a173c0cf87a28fdf018c20487ef037a14ac74685c90fea227492b83212e760064a6647f58b1e4d9c4958ae70d1a1c0c38387dd063e17fc0db91868fdf163c02c80630a563a34b818e308f8b018c705852b29a6403a096c01b07c61e1402087cf28f2018c020812d0fde530c02c855b0f8a41acb7a90c48fdf06449ce8ee08f8b018c3e283bd0f451f162b484050b8e1e8e18b858f0e121c1c3ee868d2b9504b602094c300c633e42048103230e06dc096913f218a1e8c8d6412d80c601040819187036e102467c80590b1e)) (q (ReplayFast.packedGroup 6 0x30dc1ef42bb85020394acf816f09320aea2a5c32107810aee34b91470e7a5d548e5428184e603940b782810576152c0b780e504e60a047cb82bbab3e01cc00d86670d621b8412985650a6644c48b1918d212636aca2a873d0372223cae492530cfe4844338876d10460c8439082bb2c321b040f786470b4a16f43fe933d18911ac6acf80650dc203641c081b90a664dac2d381eb1b5e40d2140c0e504e60a04358454bab3e31da140d59f00ca1b4c140854a8c331adc905454b8a66152c8b142818c320a04370c53324150a0601c83810372025c44a92810a6644c490c903506160a0498146d3ab3e1a5432286d30c87190c90546d3ab3e019429992110ca21724949903509e659fa35bc73b1d891ac6072816f0ccf199cacf91b90d2f1cec8a04667ab3e19148dc8737237909ce13980e52b3e0dae784873b1e8909ce24c80e50cce1a5c7a1827306220daa34bc5652ada0364129833706224f2440d967906f6134432280230516226c4d99251042215e2333c5650c3a1914324c3111036226cb3c464581b2191224cc0d909ba1262322c4e909311866021815d1dce04b224cc33706220df2072c5bf0932186400d80e502de3cb48ce8253003619140ec914b1ac2505c32446458036191416c90ff0612442a322c01b22961914324c73d23bd19163398644845708ac8c346459006013422146198b7e006c88e801b02de039424c8f2d0c3246721f1c39b03660f8a30cc073003619148eb801b1f461b3c8a594550e7a223cae4849123b21864b63907a8c33358430c46458036475c00d8fa305b2055c44782530d9e01cc00d914b22fe1cf40dc95c90c8a41ec33f91d90ad2208c39086b70b4a1a84358464583721a54b2986510b9232ac2c3858f2d02407230cc2530d25126600d816f0932164e6b7919a8933006c072816f0932006c29991da8933468c39d913c81cb036424c80d901c905be0b785930a9b1a1c9f243c58e6e448216cc30b0a9905bea6182d90b260194a169319264a13cc352857b0b5205bc0ae83c505d254d2300c4f30b9b4abca9a82e9079617020b7d319285a0194992869f0aca5d7c0b4857b09e60114a61816f02ba54d417483cb2ef217022c9c5930b7f006c8e7459380360b64a61914b0b0b1cec8ed455b834641522a6c3072275124e00d8f2c86ff50cc9f684f324c10b66b8380d9008a530c249956d05b20dfa249c0d9008a530c2b2837f866e0c449e494410e120df415c828d0926217c391433d867a2094269837e89a30cf4268837c86470e4419145038ad2311c20243b785be0edca55851489c70ec43ce86a516ad08e61cd978506a608e44494491900a5d82237c31508dd11f62ef846288f7163c1cd83e3af22043219cc8df12b90c8e18b8667037a029a11ec1b7097a1f849b6891b092103de18591008037006cb8c851701ee1d141f140f781ee006c197952100c60ce2082d5570c0103de07b878481f30b6c1bc40f7803603dc91f801b01ee257c1f1831b286e5c64031851709c608f4082833f0ada404c06783690e4e1af423e801b12be0c6c1f1943700c603e423d91a8847b0f8cb8c80630ab6016411e9123006e1ec44479253126a551c92b832303de0c842b49355109a1c94354851b0b6219142f083f289c7006c07b895f07c60c6ca1b80632d7e0ce223ec82b05b6135c034447b9026018c01c87b1111e24f429583bd1c3a38c42c28e8c8647551c07380630fd6438211ec06321be4494281908481ef1e1407b83e3003651f407b8063047a0f8c23d801b2e32145c0828323069b088c18894b686470cdc188948f06d2206c00f828b124e4ec444d93c705c25a4a07cc06301f246aa11ec0f707c6006ca3e80f700c6461c23d823d19c201642ad83e300365c64891803706165b3ca6e8323111e07bc19c8337291e0da4011801f26b20d340f6432380c6090c4479253064508f6031912300360c4440d842707c6018c8c3830b06220cdca4987090f7e1a8416096b3102103de03180f71e69063e32d8cf281ef006cb8c85170e8a11ec2ef846300c63eac07b847b00c6461c0c781ad19da4294abb9671061643140f7956102ad063e00d947d00b203dc23d85df080a15341dd8063230e063c18591272222429401c94e4831f11ec031918700365c640918897111e246492992570642177c28b83110e0e4fc40c787090d421a6c20687dd0926116411e94fe81ef006cb8c85170e8a11ec00d97190a2e03da091c1232aee090a07bc5df0382340407b833706221c1ca4796ff0e121a8434d828b0846124c3d5823d07be138c1bc447b8036145c0634291911e090a137d2510119031e19b83110c92206c38480c70e0d090e0ab809d006e4442091c157013a30ec7638037006a090a082d5651f29031e9bf823d06f101760d28eda803709bc02e801b18ea09bc02e80c708fa006a063c06322aa09bc1f194c300ba006cac38bff020a031c0e18409027a42fc09185e90bce57c497c8703253a11ea082c26f00360f8c0828569080a17842ab410580c609bc02e801b17fe561c082918700c656347d580630521155e2b4956d2e2a0c5c1f9452f9822233a00dc01b0f0913e62b68349124e0c543928ac9195217321f9c3b525f21c1a137c26f07e6177c231879a89870ec43ce88090c310fce137801b00c60fcc78384ef1f090fce00d826f07e6) (q (ReplayFast.packedGroup 6 0x153476c8f231e2207c432c867f119a3b040c78f0327e23ca21f6c2f508f2159422783ed08f20bd437f80e5208e431c87495f5264217546928fe287db11e417a80e50a9a3ba217ac4792b3e0bd463b847907da0bd4129869b1f2d0fb617a8f9704a611e407284770dd90bd623c959f00ca190c36982f507da1b842aa85652a2a5764447853324a6493c9928ed50e521c4c84943ed88f2567c3c683ed241510be2aa95bd111e494c49e96192e9a18ba1f6c5330da50bd6369864308f2567c07283ed0dc21554129959f0aca019432f95152bb206bc01c8897111e224c44a853311ba494c92788ad250236ac99284f32262463476a87290b7a0c2c84984b3008603cc66a878727f60bd414283df085e058415144b3a31a07b481a93590736163c9c243ed8da6190c23c959f0e1a1e343c8807f0a6644c490e91931b6e0c2cbb381fb0cb252bc0d6889511a2063c125824d27121d0425983ed2c26260a3c8c5331e991e36369864308f2567c2b2877d2bb2223c299964924211e1e02187a08efb567ca8a46d384a61b4c23b91b508f2190c369825308ee1df42aa959f0aca01943c3933f264a1b043c69131006e55ec4479253249e1ca476a871320e51e3639d8737228246f426f96b5100a208c353878d10e11e1e369878584a611dc790477da36a159479091b7222600dcabd9649111d1b4e23c86d304a6567c34d91b90e761cdc8a08c5323791ca60f786412c320c8439346d38da611e407286ed23691b4e23c86d301ca444c376c2530c211b4e321847901ca1bb436944d1a386134484e46ed806e15940d78097111e59241298611236d1b4e129847901ca1844790464388f2567c07285790c851b0e97092ad10e111de23c959f0aca0194072942d26321a7c99284f32ebe05a423b80df28661ac693093ec8c87190c0728479218e094c34dc565008a199ebaf97788c87190c322c0e50c8a11e2321c0e508f2190c12990c70cc7567c2b28065285a4c6434f932509e65d7c2bd816908ee1732321c0e508f2190c322d59f0af1190e072847904a6431c308c56500ca0114a16931929321a94992975f0afa54c42d4813f245e17040f483cb295915e629990ea89a31e2498c447988f216fa24ed7592c2111e600d8fa301ca127412984d12986006c18b927d0e121a8434d85a5223a1f7402094cd05a6548400d914b233a15e42868c45079e11e433b8fe523b208b40fd8b9109824cb22bcd4cd03220c5c30894a123b2198c2bc46119fca47642bcc1fb22fe0c1425d9389119e233448a925308b2152cb0c449d80363e8c00d80e509a2447400d82d30926127406f8579062a57cc8a5830723ae197c58197550cf915e601b82d300360b648bf8099035a225c44a88f511a215e41dd91d70cbe18443b68321229612ec1288363028e25fa2bcc1ad23b2452c0fd86592711127619b831110360b8c1bc8cc50622206c171833706f21274258948f0032007c16994c3003619142bc8c530c851916188881b05c60cdc1bc849d291e006400f94a10c872f0c04445798af20c2c8bf45799fca00dc8bf8099035a22548ce88d12d92594a268c4d10b7d13ae0fd80f489a3134400d91da89cf12ec68b44d189a2006c39d914a89a30394129801b2a421d1419b831110360da4a47801905720a3494387230ad21c2438387d70952226c3ee87fd0d4e54bc654937b0b3644747968cb523ae476401b971c89330f24275442f8d1a5552082c58f020a532a151c0370e360a8c2c393aa879f010408143c3835633f2140d5eb1ade468a072d47b01c909ce2999162846b0b2c347830724960a1418a8ece84232b9c4ac83d282df47e49038cd123fd039613980e52b3e01940b78211046a257c14083c31e6a448c4af86ff2b3e47c47d5868f18ca4554165830728aa492c447800921060f3c8f743c3a35e46cc39c913e846b039410886ff04e6567c2b282351e6a448c026918707863ec484481a12da2223c33f83bb23fd08d6072823504210ba68ff90890406531a108c2731f56084413980e502de199c174842f2b3e1342217c49904210ba624884991e6a448cacf91f100721a3c8aa8d7923da0b2c18394cb24964094004842f0dad08461398fab04e60394acf82e9042213468f883c387864552108d7190aca55b406c83370622206cb3c92870c92523c1bd84d121321b0c1088023136649442bc42e984e6461c072959f0c8a3cd433391f1224600e4acf80650d1e0c2c321804302ba13cc9b5808923da59fc16082e92612492c27383f90b0e002409086d704da5b12333c16f04e646a2321d1ed26064092140c80f03b2319437f946b0ce61384b0d887510f21a9c946882511ce58f413e427381ca15941398281009a567c039801b0d6e458c39e95c8867b3f9c1848fe8809b0134202428181ca09cc11ac3bb0dfe567c2b2864928d619cc40184e9046a21e41e5878d0f8108d606c946b0ce6200c274833d10f208d43c6928d281509ce072816f04e60a0215dc5c925250a06acf8fbb0a663e5a139c28104e603940b7801b05761264321464783463214adf4643ab3e01cc33386430a6644c48b1909328aa1cf40d1888f2b9219fc323466784a6567c039842f0cce482cbaa86b68ccf14cc8b190350e7a163cae487710c8f1244908442f837e010c0ae8c952d625a0407994bb041e082c1d2842f193e) (ReplayFast.packedGroup 6 0x15b416982f50dea0b4cacf80cf0af210ba072c5b1099d02b6072847903be02b437f82ef02d65484020850d27ca0eec8c385c7045a03d48268f7f224e44040cb81f10abe192c25a40f588f2077c05686ff02d6548407a81091f0903d6072847903be02b437f82ef02d60eec148822d03e2010428691872a4203d4182915485230eec11680410a1a461ca908f6320ae421c18284ea82d70bbc23c80ad03be05ac1dd86ff09663cd20f1c56527e219220b5c0ad03c60eec0b541e385de11e405686ff03be0394822895f01be0dfc83581951e3d05ae0ef81e300e205ac88841e383be078c6368f9502d711dc0b541e388f202b437f81df01ca078c4af80df06fe41ac78f91ad227e19fc183829086ff567c1bf41e388f202b437f81df230e05ac8358f1f235a0c2c33f829082d711e405686ff00ca0394a1693210b2e4c940f1922f02d502b60ef91ed08f2077cacf80ad23e10b7eacf91f0815b077c89183b70d1e11e422782df015a4f94b8480412a420bbc0ef959f00ca3eac6be908322aa07c446090252b0e461c182932509e618fc319926308e619848fa8317188d11ce0f892d901422e32227c2df08f202b49f285c72a420edc28382ef03be567c072862f0f4a461c227904d1efe44042399126889f19dc116868f2dc23d945c942df85de077c05683cf230e102423c95210aca0b7a1aac68f20520d548ac42df836247bcb708fab22aa07ec32140ad83be47b40ef84792b3e47c416f83b705de077c23c844f224606bc01c856500ca1a3c2598fab299655ec447932509e65d7c6bc9083204a494c92785bd03e214f402195e11a3e001c8aa80ad06421c9c41583df13664c8a259d1ef1f5625bc84142df83be47b40ef84792b3e47c417781df096618a416f91228c5317940ef81910362508c8c342df876e1a3c23c84b303be1594032844f29964c94279975f1af240942de80430f0e0a149fd8d1f07be45540b082df011118061cd92ea8967077c89181df1f560edc01f82ef03be11e42b2844f2af6223cb2491ee889f077c79a43b783be11e41db9709089e46a2239c19903e2157c32a864b20910ede0ef8473235211e403283b72dae11da1dbc479285a019499285652ebe13cc98c959f01ca07a40b592af076e037c35843b7ae0e591a0b5c1df230e11e42b2975f00ca4c9498c869f285a011407294332a6a037c1db837306ee5c1c384816b0fa605a2239c1df08f20fb62b291a905eb0194b6b82f529310d562398ae685df039486e81df83be11e4acf86291f75077e177847903be4f942e395212b3e0fb437f83bb096618a489896ab04e60d54300464b919e233446192532bc518061dd959f24210d5601f855504a61594032933f264a5d7c36085b10c0225844b388d7114a5864057800906aa0d64a0a948487db0bbc0ef952108f2567c03284b30c520fb4325920b27ca094c32f909322c636ac0f881990e7a4c9490c86330c7e311c57580a1168d192eacf85070c8b4f943d2927c87db11e4acf862903be4f94a9082530aca17a42f386450c9636e439e9221267e1b041f687748c9711e4314959f08124844259865f08f2077ca9082ef0c52567c1e786450aca07ecb2488cd12a6460c6c2974120111916acf91628c5f0c7c31746298a660bba259c4792b3e039487581df2a42039439d90ae85df11e40ef82ef04a6113c7cb42ef88f2077c9f280412a42567c07284b30dfe14341dd8687085e0bbc8a3907322f6470cb5581970cb219fc4668ec085df1ceca90873705de459a217c42f219912ce2aa81df2a42094c23c959f01ca113c2598629237e451c32f864520e607c439e91cb188a318c8bd46458cbe567c6a79521228e094c2b28171079e1024268917b03f606c4321d3892c922332317d3e50f4a1c1a314c47903be094c22795210d2d18062aa81fb0cb218a22bed74f2c3112ce129844f2b3e12cc866444f808215f422744b38082094c25990c70afb159433344b3aa4210bc227d3e52a42567c032942d0afa1804992442f8e7642a21f6c7fd24e10bd698c975f2a61077e23c80e505ea077c1f6842f2b3e1bfc259856500ca14cc7b38c03111e24f4303844f1f85181e2a886591b3216c499244b38a663de2217c4b307db077c30384790aca0bd422781df05ea094c1f6895f08ee192a1f6c3ed03be11e417a86ff01ca10bc3178f7d1ec23e6c7c68643006e34841858897001a237436e86e5053d10be7b88f6b208e3dbca169319264200dc0d085870d1a08e47aa43ed83be0bd423c854d1d65077e17a83bb0da60fb423c82f50dfe567c072822d0c8a14ccb55842f12be037c9f285c70e2606544b78991159a077c81e4713ab3e424a217d59f0dfe5aac01c85550aca019477195bd29ba223c003924f264a16c4217909d02ee171c202442f8cb210ba322c64507d91bb664295bc8da70fb4259c77d08f10fb617a83bb09660fb42aa847905ea1bfcacf86d322625aac01b86ed238641cc6908195000e5372376c54d08f11b4e23c82f50dfe12cc1f6862f0da6257c8898555006e1bb40f8819529ba025c9f28007111e171ca9f46ed8e76414a369c47905ea0fb425986ff0c5e1b4c32191128da7223c36981950cfe46da369c6ff20d9190e01b97672dd2025a317c4790a9a0bd2259c2f5077611e417a83ed0f0a1bfc259854d1db2065c78844b38dfe)))) (q (q (ReplayFast.packedGroup 6 0x31040d1888f112a19fc9408f930d063ea2078ce1b124a37ca051d62d014502b629a8e7e8147006c05180ad0812453a056c01b015a4674204947d23cd02b620485391d01028e00d8037014639548a6913d0ca2172429c9151286e0c0c04c889525021a0a051c01b014639fc8cf853928fa478a051c01b2bf2028c08b8e6a8147172432880370146026444a92810d06476a051c303061650dc91f918480e302b4ac680a3224601c41dd80a323de0524078824f03be02b403880f52b3e028c8f89455111e493c44b88dd060e11f4935800d28ea420a0efc14900e203d405693e50d0e0eec23e80f12b3e028c067906b235a44fc88891af032a07cc01b83070596027444b888f11ba493c39c950123660034a0a946a82130a143bf40718146448c05191ed00e2052407880ad014603d408481df2b3e08ac8f881af060e347c39c800d046a371c8fa423586fe421a115c071029203c405680a301ea077c06782df0caa06bca2a889511a2225c47a83070596347c2c887808213052403880f5014602b412781092246017c3c38285060e515444b88dd24d60b7a084c14901e2093c03880f5014602b4891959f28aa225c46e810923f2409c11a868f04550426acf80cf02120b449fc91fe85a3033c11a918727f20d52084d455112a4a04468889711ea0c1c32a8d8520560b2c11a8108849f028c05681df819e45520a4c0a31e6904262c8918680e303c411b80f5014602b42b681090292093c0389125209a44442e7869b285a077c89385872bce3fb2127c10901e2093c0a4823701ea567c05180ad0ada0b440ef91ab235e0bbc8d687391b8e46ca0efd6fd03bd0bbe30e8043060e00dc11b81af0f620ef432a8897111e225465588dd249e23442c3942d20d646bca81840105960034a8c42d18212093c183803701e2052411b80f5014602b475e809d111e2254927928105a20bbc8d496fb0d350b461688ce885df03c411b80ad01ea028c2b68d8703be46b2168c7e50b0e50b4835953d201d093e078823701ea028c05680cf0ada34640ef913e829303d405183ec821303c411b80ad01ea028c2b68c4b03be3c7a078c0f52b3e028c056805f019e093c23e83bb05a2042485290ad1dda5cfc87190e105960bbc7f0804306d60a1401480f11a720522177d047019e42b4b9f85052661093e05180ad049e52d4852424f81ea567c05180ad00be093c16882ef060e52d487190df05961a3c9818fe106d600341428787208e0dfe218814886d71a3c92542efa96a3bb2168c0ad014603d42b694b5199e077c862424f819e52d485640f58b7e028e05180ad01ea093cacf82d0849f028c00d911c81eb033c88140a3815a563405140e5a27a530c8a840a3815a039407a824f01460bbcacf805f019e09cca2a888f127a14cc1b585330e7a371c90c436ba126181c90842ef849e028c05680f501ca08dcacf825300be15b40ef82ef28aa223c49e873b20e6181c8e1873d1b8e472a0efc69b03bd0bbe12980cf0ada0bbc34d914085df08dc12981df2281028e05180ad01ea14cc17742f5981202fa177d59f296a43aa051c0f504a602b405194b90d36431a051c0f504a602b4051873b2b3e15b4a5a90cd03bf526434381de8147028c07a80ad019e52d4858854d2151028e12780f501ca02b4051873b0bda567c12980cf05de264c8dc42ef83be10ba051c5ed006e567c06794b3019a411c3d8842f014626c42e78895285a4a049ee424f81ea567c05680cf06d5077e331861081eb006c05680f502d61cf46e391de82d7033c8a540f5815a0424169849301ea094c00d816b0a66077c8ed827b23ad077ea2a889511a2223c49e805f0cbe06bc0a481ef04960bbc0a384f9062a1894264416b815a033c08482d301ea094c00d816b04f614cc8a840f5815a042400d80f50776475c00d80cf05a6093c0ef9455112a4a0446882530cbe06bc39d82f529860d2400d84370eda07bc3d991a685eb0eec8d18d6d0a890a463b691de83bf094c89e8d11008a5de207ac01b015a039408482d3049e094c0ef9455111e24f40a481ef01ea530c13d892720d246848cf88130b9e154492040f584a603d41fa8399233d03d6a2a889525021cec07a41df84a6033c0ef913c849f094c78e81dfa9860fd2084d4b5015903d66b691a30d92479a072c0ad27f2042401f80f5015a11f402f824f2b3e14cc0ef8291243a3d342a8865928aa223c49e80e526490a4632f82f528aa223c44a88d105220d240a4875703de460c8c54291927a197c02f829085eb567c7a241dfab3e017c0678f0d22d645bc32f957b0aa2077a127c10901ea02b423e805f003605ac1279455111e225449e88d1069205243ab81ef05de47848c0865909cd0bbe32f918323160a462a88388849f03d4056847d021205ac00d805f1e623cbc2a886590b920d240a48d750eae07bc4b384c71e2505ae00d80cf00be45348a7824f05224534aec8f04821302b49fc80f5015a11f40b8825300be033c2b681092b3e32fc17a816b1e4a13448df82ef228d05ae23e873b228a450c78185510cb217240d78037023e025a084c47d00be033c2b6801b021205aca618f1d227a46848cf82efa8aa1544148c65903bf172408f416b84a645446b68f3323c6479c8d183070cbe06bc2e480450f12506465541098d9e1cec12980cf07ea44f207ac0ad0dea) (q (ReplayFast.packedGroup 6 0x479a117c2530e89078e00882530aca047c0b981e303be1bfc29a85391f76424c3e48b55113a2244a2a914726423ff210cd05b16aa3e220f1c0110aca094c29c838f03bf1aec39092f32ada1014bad844482e72f64231806b0b664ec20a0ccbf0aca1a2ca42411f8776078a080c5650dfe01ac19f8291269a4a3c39384af045e009e0a18bd8802301c40088e49002244b4008801b223a004429a8101023e009a080c535002204040a080690b9219442a8856526864b5c35d83211efa1c840ef8ad68283004429a811f22620504629874882830044897411fa5ae444a080cbed00d314e489840278a5a44c2008c07100223a5400880690a7214d490592d723690046038802702820b440a086cf004e040401b80690aca094c038801b06a255b408f81730ca21724a78801106061c1c38487890fba5a74b8e40118aaa00dc3868099111e1b743729253127a03c49258205040e002400882870512027c1df8321065a1c9c47788ed1026253c48385b70c4d05ce74b81730aaa00dc2048e1f0346173c5fb8d3b111e1cdc3ee9253249e3a7476a97291c6505ce32e8c531d39047e013811f00e237da0a0c027020201a403881730aca086432885c91d321aec39088130282396210cc5651d321aec3908e590e7a3a5c4118e9c82e701a401380712a1e3a62013c5390202047c01b80690aca094c013861d0aa219442e4817326864b5c35d83212ada1c8440982192a1e050411a92f7113a228444889632ece18b429a913b1da61a4c85442358a6a3e0a0a0c5510282515210cc5c90ca21544abd8141911e24f40a04173804e1944080811f00d21594038817301ba0bac29a8fbb2372458c164945515f2223ca4c925315ae0c8439385d315e505ce2b2956d0a6a00dc1298fbb00a208c410c90930f125264381850f0a26179c3ca8172843300dc028823120e60864bb3923f22f508662e486510aa215944479253127a2b5c19087271026189c2d883ad2649009e2b9811f00e208d406e810100d2009c10c934325ae0c8429a8f9715ae2274448945522810866175921122c60b2439e8af90ce24862013c101023e00dc034802726864b5c1908535218e55ec447925315ae3e5a013d0eb0202047c11a80372af6223c929807101ba01a42b28fbb0aaa0144058952706421c9c2a482eb004e45bc10c8af910ca2bca11ac0692a1e0cdc2b2956d04a61c9c11a8311103603d4a4984052eaa12a43cc423580e2587208fc10100d201c411d824f023e0b442e486510aa201ac01b8351269608d44b088912af6568208fd13700e200dc16d85c90ca215440358e5d023e515216dc5c90ca215440358bed269a08d471c85f712c1093e03491370a7201a4080823b049e01c41a486510aa200dcaca928f01c607bc1068bd90b6233244b0889128aa1b42127c5c90ca215440358bed269a08d44b088912afa43aa11dc06900e208ec16d824f2e923a5a127c565067e2fb4393928f049e3a9216dc57300d208ec16d80712e9201a4080823b05b60d240389595251e4d0c071826104aa08341758027213a068c5a842db8aca0cfc393928f17da093c908423b820201a4038853904750b4639d8e58847708ecba4873b1cb508ee65f806b0aca0cfc9a68727251e07bc25782911c6e197c11d4291867e4a3c2b28727049f19045ec423b806e094c71b957b035e223c44a924f11a214cc1268e73293204542e3844b1a76462c3ee84330e064ffc3c48e22846b01ac19f934b0ef64a3a10cc0e30cf22be2080c069014614e408085351e41077e40988a112c6050631385b11791040696b8f4481eb55b4b3c83111036524c3c4909881e31554929893d0af9028e0388ddc80d301a400d91d680d301c4078853500e2028c2498069003603d408081410cba0d2411a414180e203c401b856d0036077c0a09455112a4a0408b94990b8e1a0a0a0d13d229e0504204855a83bf094c00d91a31ada45448f394552e96102444a90812502519c660410181ea124c03880a300d215b400d81010cbe1974169873b229e459c10c84910d2a1282080c0370e76094c00d8d11227a453ca4c974b0812171cb2790551faa519c69d40f5892601c4051806901e2006c29c91db2296515444a928101e901a601b80f10476077c29a856d067e1c9c1b4901304a6006c08086370d7a0b4c32f957b035e2254940814123421d4441591a705b601a41159175069a1f84660906884570c6c26b4141a93202dc2e3972682030cfc129801b234608ac32e856d003652640a081010b8e0c0c18d964f0e061f748848d3b0372400a11dc0f1006e14e429a85c90ca2094c00d823b0c6e0b4cabd889525021a0c8ce423b8036468c0a081010e060c0cb2787dd2212408a0efd0130d9e0d92051c01b01463cb48eb801b00e239f40ef8fa328aa223c92985550e7a4bdc190823585224762115d1e70eda47aa0efd4550e76225494091db01eb08ec08b40a380e2006c0518e7f229a14e48f1947d015b14d48cf40a380e258b4038801b1e5a028c056914b003639f483d91d91f46310444792530036155497b8321233a15a439388290eda1fcca1b80b70d460c6cb2640f1803639f2056c01b01ea02b401b853501e103d62a8801b006e03d473f8fa5229a41f48cf80510406537429c81a123c646040a4c31b286d03d600d80372bf203c42e4865120f6) (ReplayFast.packedGroup 6 0x1c41488049062e51dca66870701c209b412a93ef2c8d0a4603880110236102410b94f082370044080811f0692085c148804901464f942b28071062e51dca668371014a5104070826d04d6095400f83b11cc6396418282d10b0217ac21f87d902350b462b2852505a22e2c74b4217a7ca159435d82170e42007c84c95ce85230a441a4c11f02020044129807106860d241a6c31702a90d2603894f086874f942f385e90aca55b4294433f9cf214cc75642ef836206dc70142db9ca614cc72e40a38202004412980710146047c16d83b505de0c5c36c8c4f03ce0064a66826d04aa0cb69f7817a83cf03840f380a685df004408080a9823e01c424040a5808e02a45fc80a482f7140c0bd42db8022028c9f2831706e2159400f8709087e17ac2c0932485a31c7c84c82fc859703849cf42918c8a0042130d3350ca2410a10bc5650d761c8429287d52e8905ee38392e30e1105562d79675037a03820a0c047038602a208fcf150021028e008811f01461e4c93840a380224f942b2956d04a6047c05181911a261a14938870101520054290411fa4fa004208ac78924f9028e2b2956d27ca17a42f28253022a1c1c38487930fba344c7f885350145045618b80108213541c16791468203004412983e50aca55b418e93e50e1210fc38387931022140c080810904a6159407a410999761d72080c7090e0e1e4c12994428187197c92140a3aada094c3c485e71a264be434287250642028c2aa8051016222749b3853923860e548df40a38a723e72026c23f0225004600891230022006c8e780111e6a028c061804d002201c4a8780dd02020c1c8aa41018aca1aec979956d003645545a183150d762c14367870d123a325c08082c106c21bdc2018b0082032bc408083f9080e25dc57f87ed160d030e0089187009a1aec9a186cf00e2006c05180c301ba455408482c91d110426bb3889711ea0c2c190870d06860d8c25e873f130625e40808afb160a0b9c1fc82f3162e10b458f41018d6a1abc14386812495030ea87804c814744dc026c011009a028c1658f1f00223cec6268c4b023e3c1c14887391e7d0136051801100e201344af880f052a0bac061810101ba4f9417783071a2a0c0c5ba8db28203028c06186f308c6176c2ee8cbf2a5e0502061c071014601344af82eb00220a54165913f060e0b44165801101461bfc6a28d47009a118c1dd85db0186066c8078ff117b24f1491783a70b421d9a061c2cb0022028c026895f227e0c1c0388295006e090c44b88dd01861a34084829e818700446a28140809b00dc05186ff059615940088071230e0c2c0618101052a0bac06e83bb27ca17742ed811502aa068404e8acf112e223c304860311ba45540bd8739042e51ac977804d0d1a54bc14f8c6d0a7a333a10bcfb50cfe480a0bdcfb10cfe47fa0aac6ff210504568358f95227e46b40d08c851735040608f80a28187028c06180710202038c2b2804d07760d2408a40a38146004479a40a380e2028c1758011052a085c0aa80dd04c245520aac15505b601c405182eb00220a5410b80dd230e00dc0bd8d811b063eb48ab9085173606844478acf0cfe07ac8fb804b2ef105ee16c91870aca52642e3803703720264567889503d64a040bd93f70b0e515a0bdc0370132223c927889711ba2bc434687012496001457e800d087205ec84142d181ba0bba130c30705dd055616d80111af2055210bc0710022028c14a82eb042e01ac181830705b257fc8ab9167265e0d247c093b101c654e482b826104aa45640d1865316a1085e00882d123d904562b2928f0e4e085c08a42d180e2028c1758011052a0b441a483150f7d0b461968011230e06e4035856500e2030c1a493b101c651845a5825f05a10cb6008915485bf01acaca948b01c50b6e165801123510b461ad8b4c8147004479a801100e23a2400882cb0aca55b4b8c80a306060c2c8c382d10daa46a2168d5ff0c91028e00882cb006e1594ab69719014646a420491ed2106068c2e78bf7112a4a04ba582d081470b2c00891f101460b3c01b8099111e494c8d482db05be47dc5aa8fac85bf5c640aa80370132225494083bd03460b44346924b00121b5c7d542dbae320554008908285a31c0c9b4850e82ab1594ab6878929321c0c289850f002a1e5429086c11a25028e2b2801100d60cfc9a6928f0e4e07bc4098bd90b62190416891ab02aa5b5405142d18b665262051d1ab218a028c8d642cb80e211520efc7e1052612fc0f78c3f08b1028e2e486550c55004600d80a3223a028c77e85650022094c0ef8011014601c489882cb0c7601c42b2825312be0b4407a8e4285a301c40808ded0dfe38544af8e41034256f4447867f07763932165c0a300d10a2600d80711cf9078e0fd81ad031d028e038801b03c639f414481e301450a262b2801104a6077c00881e300e20b6c17582df02e6037422a82d1101e0b2c12985652ebe0a2438142cb9ca639d418382cb05df0c5457842d1806e1bfc16c8099111e0b449908c9b1bee19fc70f42df80e200440f183bb1d2d0b6e08f801085a337c470c8c671cc1078e00d81e31e5a0044129856503be078cb774291a8d60a26352869f278a4f920f1c01104a6006c0f18289022e02dc35188090fee143c6b0839d2ae50a260f1824f803614e48ed423b901e36ca11ad14f0e76))) (q (ReplayFast.packedGroup 6 0x1eea15ec02d007239b215cd1fb0ca64802148d1af0e5646c2144c67517c10a0639b8731239214d4755427b99a2480213bccbf298909b616c833c84d359043bb41018ec2328a036c06d0201031e42880c684ab19743d341698f5a05a2120c51708d5053632c814c846b00f412040ef871603ba117c3570e8d085e21c8fd683cf2d0c23241bd84da09a40454183837234ea0b9c2810b2505be13582770c2d051607396b91ee5047e90c8533237904265bc81090336569c0288e0a823746ac32991ac82132de40cd95a7007240a47e98231204d040e08186530cba4562081d1690cae455a080c5bb0289017602e918681eb00e469d40f18c9e09f2063c83b109e2f92056cb7116ce2dac2198b6881472eb441c8ba480e31eb458d40698d3251b443840679e7605bc8d7405380a6461a02ec05d1e6e06dc764405d837206cc8134053934e017479b401b9e6e014c79c4011803601a403380711cf6004405183170595028e034801b00ce01c4afc91d280cf0044033972b00e2004403380a30dfe4f940b980c681475c64051406780224f940348067015a0c7c62282891af20b6a056c01100ce5c5408440a9a8821b6a033c07100d23a240088067015201c405687cb009201a4bbd40ad802202a4622958700d201c4033829505d601ac76880ad2e220ae433c816718264d4459c40ad815a01ac00880a927ca4ec4317863f17b102b60088d9301530044056804927ca02a418b944105a102b600880672e2a047c056807127ca02a418b837103ce006420a94cd04aa09b432283b5065902a60088067015102b60089715023e00449f28067015a06f42f385e90aca0c5ca6680152ebe1484360877508ae49f2056c0710022038418b84150306029a033c0112e320c7438387090f264f942b280670202040c2d2406780225c642b2831d0e1210fc38393e50236019c07a875c80cf0044b8c83e5023601a4033831d0e0e1c243c985652ada4f942e385e71a2654c40de86c10e4a1c8440984a501e201441909719015a157c05888a112c6148415e80150b62547c318836d03f62eac87140f180d23ec429b8f94815b46b429b91fe80d301c4078801b1cfa006c0788069002202b410b811700d20044056825304f601c4aa1421784a609ec1dd93d72de60c7419782d32b02085c29a900d289241a2056c0f1002201a40568071045e0d9a10bc291204241fc5888fa681e30044034972b0022094c03480a3015a01c49f286ff018f177418b8371189e006407081d7299902b600884ef00d1028e9f2856507760c74384956d29424efc360928480d30044038801b015a01a418f80a31c8a031c89894370a6a443a063cc450789028e0088069188a0c7c12993e501460b6c14440a3802201a462280ad00e244c406387371ca101a6056801100e2006c0518e4500d214d4a69910e80d3006c05680a300e201a472240a38022028c204821700224f9405185e104a60ed40568071018e302c18b94f12a5e1c1a051c01104a6042403880a3015a047c6f691311c9a004431d8e4b0ca24f942e38565063a0f9438481910fba0e544a9867f01e238540fd81bd1c4d04261a18216818f01a4056c1090022094c063831f015a0b6c038823519010b6e2b484050bc255b41f942b980220c7c11ac5690e0e55b4b234109802202b42b48405076a031c18f82530e12202c26281038d821c8431e851c815b00440638c45063e561c038801b015a31cc0818e7f1d02382474385c90e6e3a0ca1b87070e1239ac34687dd1d71040e0388011018e04040568337188a4f9414482db0e7a0cfa056c011018e311418f801b020604248f2873723c650dc0564109820600440638c45063e006c0849437057208d429a873d234d0b2ea1b81168573561c12987db00ce0b4c29a8291201a3e4c127c14b00a2357a084c24f0207004406381090092040c3628c4527ca0a24ac382cb05710cde024831f28824f94ac382d1abaa0eca165c73b2422424c81a944921d50ae662293e50512040414cc53922c5042600880c7188a4f9414481010c32004406393e502121b1400a8019264a16046c9846f0bd5042600880c7188a4f9414480710cf20422144c5650d764a12084cc45180204049f282eb0a6a04241448d930f490a2618f8b990e162e8c14c8b9d08fe11a46df41018aca311432440c78202031c144417b836e0842063c011018e15a420285e10aae004412980c7023615a420285e1076a0404038801b190205ec39d8d6d067505ee1298d110675046e2b483b5063a55b40bd40c7823e04040088071003645fc063811b057214d4a69919e85730044a69801b002201c41488651046a14d418b83050e0e1c2405286a10fba0ae41d8900d05a606dc1cd8b5315fe09b45dc42358a6a44f208dc11b229a1cec8f1411b85d63204024811b062e02942d79675059609b411a865105a214e48a842d185920c145cc411b869a3202063c01b02020044063853923c60cbc05640c78202031c008831d0e0e1c243ee801b0202047c8bf814102360cbc15c88f105a50ae60d882912992254c92996550a6a3e4a148c5352341046e3ee868d0062206c19b93c907ca1f4c47f8285057206440de92e30e460b4c42f885d0cbe0de408d82c105420a7c1cd84411eae40840fd8b908237236c94083950a72479a080c11f0022046c080856504a6) (q (ReplayFast.packedGroup 6 0x4489940678036004405e91648037004400d818300ce4804399915880cf037439980dd102a019c0c1801b106e004489f910101a6075c158913b062e0c8c63f86df2e5a4cac7fb85df27960e6c261825f04d62efc2238bda81a7040c8ab85c9021244ec18b832324fa034c34680a502f63fda084cf850722034c72b8247276503760338183003600448d8915d225203740eb93cf05623a448c382c9060a0c5c63f94cd0dbe40b400c85df0736535c2618b9681bb00448fd80dd230e08f463a902c81bb0044ac38d930211019e033873300ce20540c1801b106e44fc08882b122763c1c88082d91a2a3e14b8c855d0022055c447925318ce415c0e085df080a15bc06e8065031607bc10780b310660c84b7f842705125a04a6d859924fe1e1a144d13b22020af47fb418b8bbe070489d9101002259c40c584c31fee54ec0d9839b16d903767c28f0702ae223c63390570bbe494c06e8e5725ee0b6c19081ef2dfe59c4a9d8ff703662b82088c01b03064404783913f1f0a455c19b91871a2a44fcb8c810f0c8e415a033c183003600448d8915d1f663cf401c855f22520c1ca2a8897111e237492980670562461c25e81bd18ce422c0e085df080a15bc032811103de50a4059800906420d64008829b0f7e0e6c9f3878720590446b38818b205a10340d9811080cf00448d89455111e0c1c6cb8d9523f6019c8c3810f2d8e422a095c0111f79044e0088112807f0e6c0d99767112622b4447924f24a6225c46e803f01d2041c086812b0a1200141a982871175096e39e91068307006c097c73100221cf48b2411ba2da0aec7ff410f862a1a4c644401b81ae006a084d1fb05723ecc8458f91205902b62e4892c8037006c79a801b0067004408d40258a6a377200dc0110036257c41b8109230e060c0199123015a0364171812f011a566c6e48163004a20dc0e085df27965a0c12d825d17c1009601296cf111e493c08740adac1e3eac008895f230e20dc0de88150512074c168883328be4d9441692ed078e33ec3ac83ab2106068405642d192be074c0de8815230e0c2c16890832ce207bc74482dbae364d5a168c30b03420c445b04289a04a461c1858011073606cc5f990830382177c13584c328be4d9497680ac84d707042ef8288806704248f7810905020ba441b801b021200444af818304d60a0440a82db01b200cc39582d102ba412cb9942e98e563ec216dc45503050b468c3830b05d240ac15ec1c10bbe0e6c0d9828989862db2140c01123e509ee1cd978524920012135c1092245062618885f2830746a4084c011003604240c1811312be195c3988351002244cc0de80d905c6566c1e88635031240da0dec0112c6d060e008818283130e6c0d98b13037a2b520c1c7312375042600887370e62485a019c82d25da31e200dc1091e6a04248f781090066006c8c391ed00720b6a019c1092356444400d8033230d04260088109023504be9b295ab2809046e3988f468213004400d810902271cc490941098e6204249069133066e0e02084d1c1222e45f4019d76725061aca00dc01b106e5afc144401b8502046c00d84dd230e00cc79a84dd230e20dc0089365096213dcbb3830b112e223c033891924a604247468faf23ee158497b87e103720c8422c83110781042626e91872ece2254940888f24a60c2c2ae88150d663a2c7d68b55164e4bdc84281ef06420c4417d8b0900460cb413585c70311006e08d82810036461c0198f352ece0c2c44b888f1126225446e8919111622b494081091d163344746410980220c2c033925300fe023c01f84f7046e04246c48faf23ee158402892f70fc206e40578321064e0c4417e82fb06f2103414282c108b221ec14e847b025e044a084c6b323d9019e13d91fa80370a040339719106e00440848ddb00363ad479e8f39189a091c3498eda82130044b8c828100ce04247458e8d1d2237d461086530d261ed470e888f127a574a084c11b00ce0a04008971903060af427b81091b163ebc8fb85610d26421c1de95bf065a223a084c10923d9091e5aa95712ba506062a194228213004418d883703060af440a803f0ca61724949810918e23d640e88c0d2d420b42084c6530b924a4c0088183057a1574295803f09ee0144196888f012e042436b81810906151cbaf8d5a82135c640848c8b0302091ca49432d811e494c45a871125ed0b4669d885116f50af601f91fb1b2e0ae47d992010b92014494982312cc640b20c1ce47224e3bec7bf912519e2014432985c90dde4a4c2418fec82370a048d58f1f023646b40c185c9057a461c18d82d10597561469d428180220a0419682cb0e620cbc29a8e691d4e3a8419bc30b19a10b2e39882ca865b0a0441b873100220cb4197c5351bc50cb6008853518e630e47538dfd1d4217249498e130906191c71242cb8a6a393a140c01105021cc48e2917d238239dc79391170fc206e4018971c850300448388731238a47047cf8e771e4e354c88b803100a208c483a81bf09062ff43b597b880cf20dc14480110502461c16580668067391c8938efb224a00cc16dc1b90fc23b320c1d1ab1e3e046c8d687e10b920af40c142cb85960a42033c06722620c2c79d42cb8e5614dc748428180220a02144c0112ea64bb426e82cb05110b468d58f1f1a8e06d40d1900f090641aa165d7531016) (ReplayFast.packedGroup 6 0xce41b801b0cf600ac0c188370036196c0308011236220544af9187097e351cb8c8291015a08248cd856700662f9459583750be502b678f81ad1f2a078c467889122220c2c09140618306196c015801b106e004433c8061230e12fc05680f509e205b40d887e1026e5aec5f1895d25da234c5f28be1102a1e2c408843f03023ecc2b391d50a565634748418183f6063a0b6d1fb0e66455a09bc4bf0cb620dc2e487e117c64bb45f28815047a3cf207ac0ad030600ac0309187097e006c41b86790cb6004407a831d2e5a04dc8fd881517ca3c047d6815783f612745ca4137863a20dc008972d09ee461c25f865b0b9206c4b5d8953026e20542ae8aaf17ca22d43888bd706de2caa09bc1b12a42004474880fb81ba3c047d940f5815a060c0158061230e006c8f680f50aba205432d80110b9206c4b5d895312ba24f444c862d03de07ec07d81372cde03fa09bc0cf03625aec4ae8899066e55f472340fb836256f475a40f58cb600448fd8f3d0b9206c43f080f4815b060c0158061230e00448d580c7036202b4a908e6d01ba3c047ca40dd83f65954a75818e815b46ac0d88f1f2d76257444c96cf2221018600d88370cf2060c32d802b0022018406380dd01f6561c18f873322ae02b47fb40fb8056060c00d80610022031c41b867901ba157440a865b0e66455c18a8f070b9206bc00882bb1fee055c4b086270c5a16c40f781f320ae07146068b4481bb196c00891fb22ba172406e8f3d035e08f494995d90fba40b444a88d12a0a1ecc5bb908b03de051c0e280f302da0fdc0c340dd8b920044ac3902d03560fbc10840c7a27e1ccc8d840618636006c41b81830cb600ac008818b00c25484ac3972d037a20542ae80c701963bdc0c881c901ba03ec8138d3d210903ee4968c111fa625842ac40c7902a20dc33c865b018e364c0a240c781f62e52030c18b003620dc33c81830cb600ac008825b04d61cac03081371e6e5aa4568838510663b6c0cc80c6826f196c41b8011026e5aa45688385106642140ca80c6826f196c41b8011035e5aa41c28833018f031c5c140618aba5c6418d88370cf2196c00896a9106601846268f371e763ad42e481fb172a18b41168961030207149b38d851d91018641b88330aba19e432d80611f5a06bc5c185c9252657647ac888f038a24f40a2862c80c320dc419865b03f6042c5ca80db045a08cc7c0841d00c204dc1b6862505fd09ae008831b0cb647ec79e85c9007206bc165425f8abe07ec4cd95bc84b7196c40a883b23f63cf42e4823d8072359a0c5c31b003620dc33c81830cb600ac00891b1235620542ae818b2b0e5cb480781ab1a7a2e0c0e4906a831700448d8855d102a46ac41b86790cb63c7c0d796a910662e0c888803703160e14063c46108da031c5f5418b9e3e17247ca81fb133655ea0c1c01b0056437208dd72d17a500ae39e802a820332fc6b94033905a1f5420240278ace26ac01382f480570404015865700360044398811b00663c3c0c583170305062e85b85511f1614d472f83170082143489d81fb217e51bc0c8905d031e17543254033802200cca9088370a6a24a208dcf27219e4524a90831d1cee560480b814b289241d40e580a701963e7c02894ed035217d2084d57500464bd2080c01b106e19e4015865700221cc40808109023645b478790b7031644ec27884cd0fc22f8c9768be10f16204421f856700c6454a0c5c31f0307558c29a8e5e82371cc405585351e021d32084c1010e623c9c780914882031cc432b8101021245b47878f8b216e07ec29a8e5f0306046c89d4183ab0e0f3c7ff88c920b90426398883702121cc432b81830a6a062ca908f4f1d763c6c0fd811b8362046c149418b8cae39a46f18ea11bfa12fc0d8831d0b9207ec297824c83070c6c29a81832a423d1a0c1cde31d42561c70980ad835602b2084cef52a42062a080c5510cae3e7c79391c1219e45240fd95211cee4c9c45088d1052649648be9587202d00ae084802b003600443988183020242dc03191530ace0ac489d81ad2b7a2254468818f03e6171482e41018e6204020c5c535180d060e39881090056006c00890cf2292033c0318e77234a116c2b385c520e90426015801b00221cc40848f8b216e096c15881832275042608487310056006c00890ed12be3ef40bd86348307078c96a976682f7078c0d6948082af2244ade41098e6200ac00d8011219e3e7c158917d03c606b446788912d9e445a015c731005600448dd91650203033c0de402b803620dc33c865700221cdc084802b02ae0404ade889511a24a040bd81831f82078c8ca41838d6618d20bdd0f30d6643020abc101219e3e7c8be91c103c6046e4aa96ba80570254008802b02ae45b408d90b701be06bc0e28adc82af0c6c01c920d022243b2015d0cf1f3e45248e091c900c607ec18d81af234a589473b82e3022200040159533028e5422088c1af2b0a5c72084c737106e19e432b822d0212044482e8f8b12de42da088c657106e19e411681112c0e01ccade888f0b9619fc84a4111812a036c57580e71ef63da422d8dfc821302548678f9f229241d48e091c900c6116c0ca911f25b2469473b814703ca0194b864067819e458200dc0670e66006a081c1a3209903761de85d52109006e06e801b017a455206ec73100cf0a0439e806681a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6435281570b510736a61942d263254d4032859b0d3e48cc29184d5036b0f6c2e640c1817e530c12b40bf817e3c2405f80c1025b00440e640c19e6a02fe05f812d036a081c12982050181081e05f8011025a06d40318253040a1cd48ee420580be033465f8212836b02fc1028232825b02fc129812d036a459c3398803083608cc33581d3040e451476990532e263fca103c2530ce619ac0c891610ce6200c20d95bd111e3e1c33f9058836b04b405f81b5040e46dc05f801104a604b40da82071f2e352c8de91bb064a505c0c881d903821d7c648906c840f094c1058da3242a505c339880303b2081c8c5420b8022082c121c7352435082e1298673100619ac977841b0322076410582071f1d082eade888f10064bbc33f9061040f0c24a358e67088506d605f812d040e06d410541bd8aaa3f120dac1b5032207640e095bd111e1cec0de8fba836b004430581b50e5a48620dac2530ce6200c680946b2c364bbc2a393c519ba35ba096c0bf036a090c8b091410072094c68e915f1f0e172432881fd252601947fc897d00860574096892520b104b6087812c848706d405f8011041f153c8b141b5817e00440da87352425082e2999210836b02fc00881b509fd081e39d91b8836b02fc0088205040e1cd40da42078e6a057402180631b623ef48ee920d22665424a2a82dd111e5b1c84a8d6b2d62083c10584ca840b02fc07fc01101fd06d681b954b241903fe39a860a817f45548f7820504ae06d468780bf2f9a46cc6a394170ce6200c0c881d9038241ac80780e9230e0c2401a8d472f9a4444381839b1cce184c2c3810d115e225412140bf9a1e47d4339880308364bbc01c805f019a35e48419025282e07648c38309266207bc05f946b2246151c34680ff0c2506d68f791a9040a47b468790250f5217242c781b50072027498188950d1a4a04a2b4205a3ea455412b82051f5619cc40192ef040e47bc19286731006106c891825b2105081e33988030836004490091b11b2a422ca0b81910dd908161408fab23de46a41928205040d096ea2a92552979081e89191ed21060c1cb8f42058d9e05c403f803909ee023c03991231af647b46be8d79060e51540878297111e461c92982ab037249ec9398207040a015c12d89370a75096e183890d1206105c1cb84b71ab9095e00891f30e5e47c2122d13f247a3e5211cd561013508ce139914081830ab48a0408780be021406080872bae498c2b6824507aa097441a422183a20a0a108c7ab0a4507f6031914a83c732fc6a141c98cb2431a0e1cdeb03e637a20ded09318ce46320c7c55f0baa065c3258ec081ff161c07f418b80c6475a0c3c0631e59060e5ec943b251d060643c827110ed05b60e18d130b55055e032857f0af611c401440c180be0334aeb80c0828b57e48f84137aab20492097c5c9035e1954655412383522cba08dc3390009044e9b88e8881ff06cc11c408580be033404240fbac1e46da07bc39b224503d6761870281c35b6c69b88c481bb4c64630942c817702ec09740cb8e624592063c011242d02ee00d80110e6e1cc4013d47d242d006e00d802723dd01862b09526807f0c2c01f403383320f4c4598e3c805706bcaec92830209009e089801b803600ac0c18061004e00ccb9580c7014f0c5c0e585df217e029c99580e1173e02ec20240c7a30e0c5c32d80112b02031c40a855d0e66415c69e8ff6818f196c8ae908b205a4e44a9e40338066009c03081830cb600ac00d88370502205406e82b1230e13c426680cb0e663c1c1818837099a13c42ef858b0022031a065c83700225cb406540dd8056009c14080dd0e663c1a06ec02b0036060c030802700660a0406e82b1208a0c0c2ae88150cb600e404e888f127a4c2c399905681bb0a0440a883700225cb4158918709e21334065cbcb0e6603dc78340c797ca4bb422140adaa0a4b546014033804e00ac00880c6804f01840c1865b0056006c41b80110562461c25f80332a420c74ac080ad102a157406e82090196547c05380150396009c80d8d3d20f10376008831d2e5a56048c380dd0bbe072c99584c3173e5d64b088b7b179611345ed40dda30e00449d08145045a048c06e40adab023a4481681a901f500ce1888061003600ac0c1803301ea04dc2ef80110562461c056811b29fa03fa08dc83700225cb410488150562461c25f865b00fe06b40ab811b02da08840c08bcb16c22bb4307817f177e2f5421c8bc48303177c8c3830b080a159c88d416d82da2e3a08dd72d02362f945c18b9502fe095c5ef843517b9055e8c388370412205425f865b03de07f40fb96710cf6055a0b6d187061659bc88d415783de0044b9680cf01560d445f28bb516822cac1bb836f17522f5c94782a907e23564195413786220ac40089187015a082440a84bf0cb620dc2c580112e5a2f946168b9503e659bc83c40f58056060c03080330036162c07a4123ae5a2d24307870881eb0c4407a40dd828a08b406e9365172103d600882b1230e02b440a84bf0cb620dcb96811b17ca03d40ab8eb481eb05ec1858f7e81bb05141168b94815b12fc32d8f3d035a05ec7d980cf1d2256f444a88d11a2e09440f781f30296422cb38902c806701840c1865b005600448d888150aba257c8c380332a420c74ac08e6d201e06a469e80dd20d63e540e580cb014d) (ReplayFast.packedGroup 6 0x503c18c81db009217b4b6e944104b6158c20285e10b520eca12dc53904b50776a69940f009254940c8830f03ba323c0a096dd0e5a096e0289035292e48420eec1dd04970124a208563293210442f08371003e0a34038877483bb014429c83b321d6128c90841498496052412d85ed03ba3ddc39680db1eea3eecb6d81ed02ce53647ad41dd8292092c12d80db28fa09949c681b903b909961888553111e494c97b832104bb0bb4a47424b8496096ea3e96cc84970524a3e824b04af1cb47dd424bad7a0c442a9872d03ba0c2cbb3888f24a64bdc3988321243213a4418414982921cc4396844b243108aea3e80630e5a476a10bc539242d06f6008816e80ef19442a8888f127a060a013c00f002214e40134023a426485c46296db0b0e1dc481b400f9cde008c06b80231e02431c0118233037a154c2f6865f04563f3400780311f2e014483680610b9e07c4b7a8c1d113a192c189800d26ce235c126824b0bfa12340a78077042e2794150400f8bda3f3432f85531efa014483680610b9e07c460e889d0c960934189824b0e62003c9b3814f08ea36b42fe88e50dfa1e0c21996308457561c0de83190cbe4b347cb822b1f9e01842e783a8845701442a996f520d906f678090c71d623e5c808805100c606ac0a59533233a323c8db400b8b92002a011cf21004639ba07cc56306420cc404f804f0a3e16f49344023804608cc07c81bd01b6444c8bb97670616223c92987311f2e46f456b831106421c5c21d837d10ca2c220ded11322ee5d9c185888f0e62494c7cb91bd15ae13a418883211061043e18882fc81f308cc0119113017a045c087806303c6154cb8c91772ece223c49e8731218e197c5878bd90d7e46f419a966f070a0c440c18143094e03ec94d80f8821f018c39691a300db1c342b392fb2b75008e7379719045608cc2a98023046e55f439880db111e494c9278f971daa2b5c1908d690eae41da011d66b2226431c26e8f9700463104398806d100a06f4836406d9aaa043c83b402380a2137418d855300c6223c449925311162b5c0578731064207bc1bc82c1053a051cb5482fb05fa008c00c841f233a0b846a591bd26525ad403692f884870c843ab4233802246ea115c11700c6078cb8c8b0f17b253c435f83352cde5aa40a1922d045632da110cc19111d08565a183150eae107417f802305160a341a7927507b20f1c255957510164af438540a197622d940508b0a84270c5c93e87090d1a1f7499c850a8417017c11187150f0d081e11181bf05e61a220e6c5632e165e1a0dfc5e5196106f60df83151afd066e03295ad129250b2090c5630821040e2e781a32bba56fa07fc551037903de032933f2b5a25249f040cd873606cc08340cb811637245f8409ba4aa49ea029c0cd00a6026c00880ca819b455404dc0530e7a014c3998280810f0c54a6b40858e6a1cec7e3405380a60214008824322cd021604d805304a6004404281fd010e083a060c72d22c5026e042805304a6026c07f808780ca158c0388671010d02fe8dd809d8a66485a04dc1cd00a751ec0299154810f5e1c07b933e80a73cd404280870322014c63285d9230e34041094053810e0214029809b23fa068c066409b80a60644338880509c221e404d94c30915026e02988050ce2138443a882710f20644b8b92ef013655340cd80c10ac6010c0ae827d042a50e4a0f81210f1e511a04dd4b92a9a00440cd809b017e0c1c04e40c18f7a409a05fc0c1034608848d5409d8206449204dd1fb0346082a043c085013647d463291870cde176400894b90cda200c680841b03a602740439083204a00d45cd80e9006a161c447889324a622b4086839b017e446c91e8f7e817f0044894409da9723194401866d0b0e19bc20d85d91a02074c23391870612004406080bf006a2e6c008888f24a6081c641871a813747d4baa9187010a52e404e809b040a0c241409025092a223c9298fab298608ca04dc085013a461ca5c809b1f5503de2de85b90d72096a04dc01123e60c2404d888f1126494c45692730002001c8f68257204a03dc086425b8d7e4cf413a83e084af40942c791a8813b02148c380112972057404e94c304ae158c99f95352cfa4c6212bd18705020c247d5809b111e494c119d23d0e5e474a04ec011046602748d44245896e095a04ed1ed0612091401c809d112e00448f988952502223c927925311ea01940ae80432972173c12d85ff01120b047d5832524e60d8c0038433289d096e03f83090b1a16246bd8fab064a1584939927b18ae001c02b80550df61bf4a278755202a12dc8918257858e0d8a122d2a7210508ce18494b904660c248f991cf052e3eaa119d469040d08868e882971f59014e02992a700b9084e0d081b3211a4a9c817420ba1164a9c8164207a36209148cd40f582ba0882066d54d2119030684590791ec60a5c83540bfa05a406c7ac8297201d0216a3d80bf008a530c00880c104a6033410391670ce6200c97780f50b3e165c2ce946b0d3e54bc9e29777080a02142b78087810e0372103d4c30022073406e808724490736008873502df018c8ee40cd818202fca618011041e018ca6180cd040a1612066d4c3002205740e6873b00c61cd48f440878d0e530c33988031a0205bc13292ab2a690216066808504ce021a060c0c122a9081602294c3285a)) (q (ReplayFast.packedGroup 6 0x1cc46f240f981f203fc07d8ea702f63aba07dc1ad2b7a2254468888f24a61cc4754865903f6052207ccdfd0e6237fa03bc011001e049c138803f004a01dc03180f9012639f207cce1f1e020c3cac08e331bee3a6c7068e971846309c0a6409388ce009203bc01100c60094138812700ee009e013873127e23a1a03bc00f024e09c401f80250126119c03b80f91c5501de18880ff045a036c07d8dd11ba637846e781970baa07cc32c80770c962bac571824d0c1e112457740fb81fe04e4ade888f112a494c468816501f6388c6f480e70cb2052207dd5bd111e141c139874b01f505966f590470cfe38da049c011001e049c138803f0126018c0c2802705a6386c6ec874b1d0103e670b8dd51cd21d2c8c5409388a200960938e950022003c0938271007e00940498e331e020c740a08165063a050432f8063034a323c07c8e08834b197c0d286e929f200f410941a58cbe13dc0d2807b01f2379a0d2ce1101f300f42c782128127049c0498e9481871724a2c95108127009401f8271024e003cb8c86350022024c0618e33062203e46f18ea70072044207cce3309ee03e46f0807b1b9d03e607f84f700fe03e403d8e96829302cc126832109620df207cd5d9112a4a04447893d007206c4047865f00c613dc6fc8bfb0b925c74a26951105561f8c2c486fb0e1e251431682670c4d030e71981b12c5a377432f809301b6141caec888f112a494c4688df729e2158cbaf8311018607bc112821f049a12c4b2b40c38ac65d7c18881bf084609f407c948f06f6007c91685bd0a3d024e00880631cfa0cd4add801f0c460e142118311068232fcb37856704ee087497d922d06f213940d24025824e00fc138800f041e00941878f01043213dc74a8011018632340f480931c4638946f48c111285024e64680c30022024c13981488127030c0f48c8d0126004407f870918221f7444e89610bfa254c92788b51daa1c3c9858df883d332346f590471c6e19fc0a4c70912a61f32012c21903d2009403bc0db045a2b340a48e371c4607c46fc4025843200441c280771c6a38840128ea080ef1034113896100c60cd4061807704d23a9c0138551030509a606183350aa6009471181831c350096b07802509b2335a03bcdd305a638dc03b95bc844f224446195bd1ba237841dc8dd2843308647328e35032e388210cc219090e38aa107c271044e0c3c093800f2e32018cba1828d0a0e524cb6087930d4e587c614820e844f00fc1388127001e009482082272b7a223c929924f0ae238cc74a8e1f1daa37da113c311002215ac19a83852b760d0484c801f018a08a41138429131e0e0c134827d919658da134c4e50d321c149568378834b141c0d0c01b1d3904e60d08e1e807f00fc138812706220044a50892881a317640e992a529b64b7c2cc87f7027100fe1388577001e00940938e95001e09c401f826901a100fe00780250c6a003c008963704e20c44093803f0e623a7413e8671061610ea01fc00f004a00fc0938e95034a09a60dc8634834b003c13880d18072583cb8e87dd2d8100fe007812704e200fc0128e95254e09a4ade8895250238341888573020900fe0938e1f001e009409381a5001e09c401f80d084e737f433f8ea681a30344ade888f2c1e19fc6fb403f824e387c0078273004a09f413880d1046e00fa140c57316b500fe0078533024e383431a803f1bed09ce007962d024e06940078011004a09cc74d427d824e3922139c00f04e2049cb8c84551d2a173c3988e9d062209cc13ad5bd112a4a046b895570bfd09ce2b1975f0b0e528c15241a59bbe068c0d28dd484e3049c72c426d81923b442b3845f135509ae396873123d5099e4a6897284cb4fc47a4425b80223d1a107c563027f10443d741278a6a003e093800f228104de2b181150429003e008800f024e083c34e9164801f049c007915e824f049c09b8e6e824f004409b800f1d2a3a6ca3e87310e5a5b044018eac80db1a7c03693c5027e049a09bc011026d06162b3966f070a0614202423bacd646ea09bc00f026e46d411d801b084908ee031846723390776b8c8cbf0ace10140ee83110475095e18d880f03b2106209bc00f026d08ae18695c684231eb41084137826e51f4b6088030a72485c3989218826f51f4b7540e1a8be30344028488801f003c72c800f03fa0384007914081c3003c09b8011041e17b45ec88c50d4615ec0708702843306c40d2904683b70c540ed4137801e04dca698298842b0c5c1254137802204dc10a82190d462314b6d85ed22c2158ca4c85e11a6e1c0a10cc0c10a7245ca10acf090b92194410a8f8b1ebe31040d1888f112a494c940872d04324a7c2fd4215805a0144118905d0e5a416cb6d88c519d63f2a09bc011191e458432885c905325b6c46282150b0e44ec7848771037209b4655402780c63a12007c00f004e04da0eec56704ae59ba09bc1370387004474d416585de38ac0d58e068293039c0e1414383e2059209bc72d28fa3a62036c04b27ee5bc409b4027801e009c0a48f01001e009c0a4822b2e324fa42f6806d2cde07bc12d8bd902862c3c35f8cbf118a07742bd82e12a16170212dc72d206a3d14875865f0296341212bc385030a52620eec8c50d461dcc37c41dbac8a5262036c04b15ea01b20a4c14903b6534c12b41dbae3208ac0a494d303ba) (q (ReplayFast.packedGroup 6 0x4592093c4672295046e008800108ce4fc400d921a80d3003c171806501ee0c440658068813b05b4ada408da7e21cc48ef40038022000c159814900060044046811b21da1cc4877809d05a6003c032821105c6439c18880f7019601a408a90e91fc64afc3b8411b811a000c2bc4115801e0194129804312fa53a4a844069801e0b8c03282530ac65e1c29085bd0b721ae494d83df0f721be4098806881ef0a2c07b40cb89a60ccc1bc409d85a6000423393f1003643ba046c11500070524008800f00a603641a8809d2d7e0b8c08d8635011a566c0a380cb2ece224c4568003206e1cc4b5b9038800706cc00140cb801e027400080532b3615cc06c8011019644cc8968fef0b4e049c3988771165244d4338912e8237052404e801102360004007805301b2094c398814d1aaa055ca39414d801e014c17180d92d6d02760d0814d002202720a6c18503421cb4398814d1b56055490c41a18002004411d4185830a003c0298011013a000439893f1023d0616000800f00a600440c291c90e6e066e9f891cc830b0004396873127e2472a065c00f00a60b8cb4780d924ce5afc0318253223a032c0b7c3111dfd05b60f782432c3105960008232829b0004007805301b2018c0b986e1242201942e4865126d64a4c81a4127824e44b20a4c149002243b4007814d2a420524153414d9dde05260a4800f00a65484008875302ca003c00080532a420c4400d80d902990596007859500a5055e199833104dd052600780532a4200440a48f4682ab003c029831101b2094ca1f41498e5a1cc400780532a4203641888149029b0b8c43e8f488293003c02983112a4203641298c59287e3d4a09dc58f0785041e0f894dc80070e6c01c8003020e14240068352804b16f40124139819e450200ac2370002005209bc001222503de35f8331057d032e046815b05c603640e080cb01ee09fc35f826e826b014c08a412d800246e2093c58f1fdd046e00091ba822b000486340ff8002450207cc06300024672072c52723ad007606c84dd04f207440ae821b003a589a000c011000102160f894d0803b00741314001810a05bc0318507010a02940078001010a530c9f8826a810b094c00794c3000201949908687285a4c6410885970d3e303c3fb80b700a6321c04295352cfa56b40da819a816f4c6434f80dd285a530c06c80852a6a0dcc3844085808a021405b963f02760f24363819a816f56b405b945c810b4becab384708003021400080630e5a003ca6191da804f009c33a40a5801e1cd439680e4810b00040b7407d8962134c27283fa8003003ca618115000201f48b6873b243d01f639a811522be000600780012986029408a82b5001e0004a618115014a1cd41d0400181f2003c02294c31c02003c98c86a50d3e1a34a16858701ba530c052811501f201f40328211008a037c0ab8775023600040cc81268003021488391711f1645cca26952d0d6e1b944ad80010fe22374384800906060a7a042c0ff010a1cec67e9222824f06440d581b1273a419c0b6900a8237003c98c86a50d3e029403e806504220114a1694c301ba045406f81570eea1cd439891670fe249c208ac00f01f2029403e80fba6321a9434f80dd285a019410894c3008a0c440ab80a30eea56b4957934106da043c3e996c081f3029400780650ac6147c2dc807d0422081420895f6816f0f2409a40a5801e0194108804500a64aa4b8380d9193a4dac9f683d707aa066ca2e92330eb62d5a051c4f5297e5172012d43904520d14947400f801e00940de400f801e00940e1406f991e0852011c2ff0e16006469b8514802b07248db400f802a094c05180f9001e008c1a88317014a0044a78804902aa1f2c12587350e7602148cc9223207e0d7484f402381f2003c011801129a60c5ca50861e804703e40078351062e0294a69802300de5d5407c8519001d01be18b801106a21cd4247927d0e12445c8e2917d202e1a343ee82c9060a06dc1cd811b0729008e07c800f06a20c5ca69801100de158c20280710045028e00a83170022094c65f856706821014051927d1cce03ea051c015197e09b42b38405062e0d04035801104a603e40078351016e541c1758127022a0124a20812d0ede19dc13086c7173214942c085c10bd60f2c3e1843f0fb21f543e08ba717422ea40518ba5087a125c95b8779122504b62b38cbf03b604da093d4f1016f534c2b38405197e0c5c00880f9001e2f642c082a50c3d008e2f082a52c5e46ea00ac015002203e40078735042d005607c800f04a6049c05b812d15ea005410886a318662314011874f0b3a1dd43fb870280471cd400886cf0046483205bc467016d049e00884fe8217399ca4240b78ac65264b6d88c5016e178469b409b980607c404d40fba8ba2c3a037c31700dd03e60128535038501be00f806f05fe535417d40258e6a0092070c0112419030e00891dc8127119c909403f927a030a012c02504e2049c01f800e80ef088c4d5403f80220c6caff827c804f0c6c07088050d865ad2012c02504e2049c03b803f0396024c03183e5004d024e007812704e20094283846727e2068201fc011004a09c4093803f00c6009a01fc025007e09c409380931c6603e48c58e69030a4fc406d8def232219ec08540f9801e049c0498271007e0094719818506224fc406d80f91bc6) (ReplayFast.packedGroup 6 0x90400a8c5d011a154c129840503ce42842e385df1cce44ec823946b2da2459c44788150cae34d203ec00f009e033c029845121d101a6034807d0002013c046806303c601541298093006e335c04c85670e6210142ef8e6728d641da04cc00f009e033c0524093802a000400787350b8501f60278451001e013c06780010e6a4512034c00f009e033c09a404f8e6a023403e809300d2027c02786590c3a005405d80991f7e015400782e300ca03dcb478311002a032c7db811500563d6a03ec09f013a1cd403e409f80d2024c046801500023e647be86510b9200dc04f8f71035e34ec3ee87352d823e0a04fc61d00aa0054000800f00a603641718311017621f47d040698e6a00547c380151f72027c02a800f05c65a3c00a80690e623efa04fc09900c6015400a800118d63e6c7c987311f421cd40348f82813b003c04c806500aa0054171831101ee3dd402a800f05c60194108825301b25a9413740938e6a024c00a8f870c3a00549f880bb1f7d024e00a809308ce3ee204cc0152aa1009602a800f0ace5e1c1298024811b003c046958d0e6a003c1cf808d802a0234326409380c600547d1408d802a003ca908eb680fb005400780531ed901560088055242e015403e8011001e033c373407f8b6a003a00bc011002e3d1a03ec05500f7005409540558e6a0152014c2ff272600a202ac015001e01cc3969768809f00547c34017ab1a003a00ac04f000601fc0d7865f0bda02ac02a8237012a037c00a8555002201f403d8131037a5764447889524a6493c4688ed5212a005c909867703f6026456e9183206e07148c74017802206bc6d8800f00ca197c2f68095046e094c00085630bca0734bc385a7206e16f4015858f25862ca456d80170c72334a03fc04f002a000c008808d012619640fd807f28aa223c44a925311a24834b0c835b1a2e0ac48c7409380c6005406180110126483204cc555027501c65728b84809f0004038801b002a004490d804f000602640fd85c9002a015432f800f04b601040988011062e5334baa8191231e30444679182813301c400a80112425013e00a8011011a483400a80710006052402a82370022003c02780410a1a484c8c781fb031e029c84a408d80aa00540984071802a094c008800f00f606f4032856300e204fc7a3407f802a034a03dc055002a04c439d80c680ab01541a8801500061554008800100f6197c0d7807d007257640de8533017e223c929924f1daa425403f801b24261d040fd85c92e3a2604b0c963904bd01fe0088db10cbe003c12981cd206e0c44015407d802a059203dc07b00fa0054070407d802a004408d965880f700540088001238201ec00d819a80f7004400a800100c6119c8d24055801e5484027c25b002b005402787350006015427b807d00f6458202ac04f0e6a03fa00ac0ab009e000c11b8055012a037c00a87350e5a15541298001001e458c03e81af011a57640fe888f1a3a494c9278ed500fe4162046c055000601f40d780150aaa1cd43968001009e458c0558237012a037c0318253001e43f468680a5006e55ec4479253249e3b54829807f8bca073404e8d8f256101f600a8735009e457a02ac735009e094c00780551e1207f40328563042204fa02ac04f0e6a0302027c05500fa15cc27b804f001e1cc4001808d05c65a3c03f81af2bb201ec44a9653242a4a04032831101ee032c0828115206501fe02a8003002a003c2aa8099011a01f4171968f009e08dc33b8573007201fc27b87310e6a018c008818b2412367c9078065062203dc065896f02da0454847863509be10744029465075e121204cc07d09ee013c00a8003225e01ec896408d80fa1cb427b804f002a000c905807b242101f60278055002a04dc1888003006e00048da8111236d013e02a8003002a003c2aa872d011a15cc398806304a60264171968f009e477c90795d90622223c0159253249e40e476a81cd212d013e001872d0e62005402a808d0ae6026400782e32d1e15cc00180630aaa094c188806901ca06bcaec802b111e225480e9253249e23440218ed500fa41ec1bc80f3064202cc04f81ef009e0bdc66a40998002003c031801102e6482c08f80650ac60c4429092fb0056028c81a96b50e0a1e1cb61408d80021cc48de872d025a003c07c80650ac601c40344055802a003ca90800300aa13dc0468f4300f63d02046c00f2a42061c03287310e5a158c0388f4500d23d2202ac00f2a421cb428040158e6a0554093808d002a440c01c807f09ee000c0318555056244ec8b08d1b0ae605b200ac7350e6205548b38803024e023439680030aaa0004007807321fa45146858d07002a00dc0fd8cd706be1d7c89d87030132228c0d6868d111e225446e94dd24a6234400480552c32345c117829e82ab049c046873102ae05520b6c1fb012206b4bb394dd111e225402a805724a624f446880b31a2e0ca43888717097217420abc039000608dc2aa831127e2524c158867b242a44d4346838112de07ec0d6830b212e53741408009038e0d4c81c4155800602340938731046e1554000831127e2524c15891190cf6471c3469191006e07ec66b81ad0616537483b82810012071c1a99018824f049c16b87351e12049e00795210e620992046c73500c6049c23380630119053600893448293004430641318022)))) (q (q (ReplayFast.packedGroup 6 0x1e1ca58955b043a0a2c2d640adae32032c05681f3013a200cbaa946b01c2399c273864f088501d6a2a88952502234404780bb09ee223c155889711ba23d418380390132024c00b96e11b0a17240d7812f2a2208f4051858d0b121bec4848755135a22fc03a824d04a204e40f981f700c6054c069805f0f0e0fc41f383cc80eb130425d87e6807f029400a809f00a6018c09680bb0aba00fc033804d89ee023cb8c80cb0a5651540348897111e159c47a853700f610140f385c71cce038445a946b027212f404e403f80a65df403380a509ee027c09680bb00a6018c00a8017012a023c295830728aa0b240348897111e224c2b388dd2a2222b401f80d32b8a083416f80e1037200f4051870f04b206eca2f82f316c100fe00b80bb014a13dc0479455111e544437d88952502224c45682ab112e237416483070b92026404981a3007e00040519309020617fc07d933101d21a4460d86210fce13ec442403f814a515400b80bb09ee023c4479511127a14ac034856700d617242ae8bd90b6200fc190871d2896031201fc0a50a5601a458786bf0d522f642d880fd28aa225c47a8017017613dc047888f2a2204e4258893d059215742e497190196026404987330e1e00fc04e86310c9e07bc94783450302057ca4e86eb009a52242848b36809b01d40268287055d04e61648307026f1c441b1412d813e0054052805300c615acb8c80cb0a5601a429b807b0e66027420884050bc24be43818c3328d904a68978231209d037e8b0823120b102360cc808c80c304a4030406d81a2316c2cf934703a6095c03640b7816e037c06e412b81e60714586813d083a04acb218763051a4de4255812c826b05843dc82e5074a136c20541258096167c0e380f317ce366c09296f12c5504c618a841d0eae0adc5fe412da7a61e1a02ec05d07d504ae07981c5083a04f435683dd07b2489a094c1f1212103e6186841d038a04f417f8019061a03cc9fa96870842071420e85e70666489cb2182ff07ba55aa013d719004d02deb8c942d00ca4c642cb82112a5e1fdc05b40e581c2039443940b5a49e48a405a40a980920c5ca6980f905d602a2093c309187504569f88114807b06dc01e40fb861603ea026c129009902feb8380be82475c1c0c44121860a0912019c5cf0065047e07e80fe82370a2ca5f4115a84a0be2088c1b103bd00f601e847a81f700d41f140f587260e8a073c58f046903560d1822117ed034635285a327ed009e09080fa803b074426e804301b2007401380f4819b057406c9432816b494c92780b50a9605e205fc31105f652fca0340a198ca4a9c068406181ce02fa020c18d01c100be1859785112e224c46e88ad0de22df42c1802b806e0332009c02b0006010411b80670026034c0888067046e059c07f80a31b26072c07080a10245004e0318051012208dc0f88061113a227c4458111118622ac031803101fe028c14e80e9032600bc6e6828f0a82004a020c041039631fc91580d5002a0c94033870d0146364c0e5823701c202840d4839b09762da408a8b628083596c020850d0146034c0f88067046e1c34070839b2a42005419284bb060a01c41c6927d062e52a45c34115a4ea127c24c411380620144164888682234a5ca95958081430ec43cb879d1b3901c6215823703e2065c0388d3f0141042e397807a816f4c8405b402b802e003c015800303ae4f5c00a97190196505c082c733013900060009528820300040a240ff8002044a02ec00100b903e6000829481ef00041de40e5800233b2070c001230d034e0009082819700046be40c780021d0a061c0010cc90306000853a817f000487040bb800247ba053c0012359029600091a881470004812409f800247ca04ec00123e902660008d76812700046bd408d80023f4a03fc0011c3901f6000905680f700048f840698002473a033c0012245018e0008e8880ab0004893404f80023eaa015c00123da000486e8001000647c49eb80010e5e4552012c5d50406507400080e902ee05f40ce840d19b2461a00bc00123d900560009154801f000486e40039e6a0006007804f019e014c00b8069005601540088003029a018c0808001007200540338b0f17b21afc2d8807d00f606bcaec888f127a009433b92130aa21724b8e81830e7a189c3ee921b102621bc43a86eb093e0452012c0110056013c033807d00c6009203ec00f009e005c000800300d200ac0a680cf00a6017c04a80110eca56f444a928100f640dc6c292932822484c2e390952cd2188c08282f32b6a06fa03dc06900560382012c101004901a6015805500ce013c58786b90ace0044031810104a6042c20240018002004401591ba802f00ac00b804e80cf00ac0de404f805601ea00ac02b002245940158015002201fa015c735011a024c03e804f001e02645ec85b100d2033c2a993490056457c27b808f2bb200fc447402b80ce003c04c804f00be0844012802a80cf003c033804e805701a4007804f019e024c9a4808d00fa014c04a80011b1e457c8b08ff9020600ac82c8315040d024e007804f019e014c153407d8e6a00040078139009d01a639a804f001e0264046807d0126159c034803919ae033c2e2905881331cd4031800f02d6013a049c735001e013c067845122c101f639a807d009e003c02a80cf00a60b4c5ec85b10ace) (q (ReplayFast.packedGroup 6 0x19542e481fb001630bcab4401f834e1584002803501fa025407081ed01ca0c2c1cd802f112e223c48c9253249e14fc93980af016207bc11f832108a61034087808100f9006e00d80730022001407e800f013e03fc00a811300cd006e0288073000a00d407e801b113a227c448888b2b82003c00b80ff00f2019c16780e5101a01ea00dc011013e158497b8321000a0254055807301b651f4188825c800b006c02780050056007c00b95c1111e494ca06947d0029007e00d804f000a00ac028801f002a49cc44e88910d4600fc020401f803651f4002401b8056007c01280150036045a012c01f014a013c2b0802b00a249cc192889d1352224418495bd0c0a038200dd3f108ce006c04e401f814a013c01580172b82532c447868d24a65034a498014800b01ec012971900ba0c84008802b00e60014070831505f613d418a82fb051a006400f82fd083e144c28881690a460402002c0350366025c02e802b00ce224c456889711ba0b3c185800480bb029403d85370055013e008809e804b004404f804f0056158497b889d1122570403d80170056158497b8531113a2244028801500d2019cbc280e108ce08ac0ec80bb004a034a027c01100f61cbc04f404d8eb21da421381088093037c8af403f8366049a015c0630022027c01580a500a600fc02280cb2e325aa464e403fa98601ec02980d90022037403486ab01fa038403384e307360c2c1888bbb02361b2a015c0630056014a019d70f247900ae07e803305820b8c03d806700560384041803305c601ec033868f2996005a019c0cb01b2022c6e1816302b602fa015c68f061609ea013c02717dd00a60d5808c8047013c0158023013e00a41048069019e159c01981dd014900ce03180cb0a6e048c03d402b80ce008c78080030046027c014820900d2033c0318017001e55f4447924f00d606bc19a8311070a59bc20681ef27fe034c568862302fe038433b96e106162d6a014c0bd0047008c001802900ce1ffc00780152b1a0c5c22895810176028c0b380ff00560c1407093bb1b2607846dd80d30172064c0f98b2c8057019c00a8063059202ec04f8b352cbe52844198b3d013900a601180032b1a008c00180330092019c014800f002a5c6406594cd0056064418280e12b0e364c05180ff01a600fc2b581da807f02ecb70953d03e653ea015c023000600cc02480292e32032c18b8341288200ac2b594990822076c2f085e524fe0dc2015c067002a018c164800f0cee5b8401540338046000cac680a500ce00a40078017002a018c01f830501c2561c6c980a301a600cc12a9755013900fe052803f00525df42b5971901960c5c20283410bc20a94033801500c60b240078017013a19f412a802a807f019c00a8063059200a400780170cee5b8418b834100560c1407095871b26028c01980d280572c0c5cc82eb07d20b9c3678b3b07fe101c1fc811f178e2f445dc84c109762f3a014c01500a63b44064897b0c2a038403380a3060a0e6c18b80a90cd200042d394a9176d008e0338029009a15ac00a809f08a252642f2802300b60054007801701a6068c04a80e3007e07940b380ff1589008e2b594990bca034c22880170bc2032cb8c95490b8e0054183805300c60b2401f80a3068e00ac206801f00460bc4a22404d802a00a404f804d00b7530c085404d802a019c02d800f0052025404f806301c60b24026932102ce03fc563805f05d5013604a805b01c60054183800f0cee5b84026805d062a2c0a02dc0670052005404f805b0216017e351946b0209016e0298063002a0b24183802928aa225c44988dd115a0134051805b01a657140708005873603ec5be800480b7028c00a805300c6005ca2a8893115a225c46e82c9060e00ac142801924961b3434680e1062a1c1a015d455111e493ca1781ef0bf210340748171112a4a0444988ad112e23d4183809506020bfc190831506c603840f584b1005610cc0a380f11981013600a8029013e00fe0258af5021500a604f803f009a019c00a800f014a02541839455111e224c44a924f115a4a042288017035e016c02f80290215017e2288017001e029400085a70146039c06985e5044656d40f6820716b100a60078307014a515444b88f5112a23442288017035e017c399809d111e493c46e97190196010c105807501a603842e7831507fa04d41a0802901ea0a14021813519660f7c3468159054501d610580d3001e005c0d780a52e32032c25d80750582010c02f897d0112051c0ac85e3049101d625d813706c61c6462b405b801e114400b81af002a515444a88d1112622b4447924f112e23d418380952e32032c03180e30a560b2466680692a7226ac03b8321277207bc06983630f6638f42e78179096212ec04e80a3081a038418a8805074a1212026c015007e003c0528067013e02ec03a810b0aba01340319455112e2254468891911ba23d4449830700725c640658099012602b406985df02a2038425d81ad018a17140518567073601a46ae845d00b610343ee812d025e0b1c16194551126016c44a88d1011e13dc44782ab11320c1c38181030d1a13f2097c36305360c84371412da8aa225c48c84bb035a0c1c1cd845d0fba2254468808f09ee223c15588f50df604dc16382c302071c0c221868d0c9e04cc98440c58bbe017c2e29671038e) (ReplayFast.packedGroup 6 0x93422494c880030004ba0800701c2013c00a83250002004405580d3062e31fc0e7800f00ce12ec0f8830500e20e345c4849b2e85001eac38001802a019c003800101c2003c182804f0146003445888a911ba494c9398009001500361cd84bb03620c1402783250ac2003446a88db11b2494c927891711e649cc93d931d1daa1174229812100ae07e43ef8387082e244400cc093114d00361828019001a002a00cc03b073612ec0d88305009e0434005800924e6227448a845d0bde17c4256400b87de5a32003c053000e0144031400780ce00540279273113a235c45580530002038418280a300c60e6c16480a9007a0292000c007001e014c0ea8d93002a00442f680ab063e1b14b3a8019010e028c03180670b4e034c1648001033e2d3a003c04f002a028c6c980d301d207c4b56924d24f500160278007003e00140518063005a002c00a940d113a224400d8bf72afa034c953800e8037001c03180050146007c00b846700d214c403d957711ed002e00d80d3000e018c02880cb2e320014051804f0ac2007c188801d002e0284007800b2642029200ec01b01a6001c031802d00a2013c2b0870d003e2fdc2e781a329ba225c447889303e208040ff88dd24a6493c44592f706420c9ca47810f050a103403380d5289e1bf437d80ed003a04042b192fa803b0c440168099012650dc05282750b1a142449d87551102242c166829d194e0a8200dc351000e018c01680510132024c00280a3009e158400f80950156179407992a701b6003c188811b01f203840d6801d002e55f4a6e8897111e225448c925311a24bdc190832700ce0c2c088801b120a053cb3b86cf1302031a00ec007003e0014051806308ce049408b400b832a0092003c04f00421c3400280a3000e0294005801d01b20334034959b00f61aac188811b0d962c1200ec0cb2e32019c18580e100da0072005c007014a0014051870d004202ac007800b004e01a49908067002e0c2c08e80e101f2034a013c0cb004d002e0078007014a032c00280a30ac21c34010809501560344a61807b00ce00dc9908017035e539c0058897111e225405d891924a6493c49a88d11daa034c01380f302561794034838100b21aac92b82390222146c19081ef013a16c408a4027ae32009a012c039020d001e01280390ac2008403980050146010c01586cf05c6566c00794df032a25bc60181f100d20304a6e888f112a542449b8939000e494c92788d1028e24344b4817701663b540ba80850492175c1948413097e030a015c11900d2019400280a30ac20084015800f12de300c05d888f08ce494c9278ed5002d00ae06c936a804b00ac017811901a600140518059007215843868021012a02acacd800f01f20e040d695bd29ba223c0f781fb03f207d492996710176495c0df8321064e1034213800501460084055959b001e034c07c8381035a56f444b8919111e0b8c0658093007213dcb8c809106225d44012948f00ce12c438282850616114c97c887b072e15d4077402f80d200ae01c85070042001405580650056028c06580d3005e003c07c800b0702005c0bd93f1013900beb8c80d91ad64f8c9a7402b8e1a001403297190146032c06980bb0f0e158c0e692fa8043001401080110146027cb8c80cb00a6005400783250136034c033830728aa1cbc14b888f00f601a492981cd2ad202ea010c04f002a016c052401f80c6007c052804f0056012c01680510ac202ecb8c80cb2642144428980170066166ca9880212bee003c2138e9e803f00ac00f802d00a2013c01780350092158419289a9060e44b40168051025100d6017804f0ac21c3401a940d064a22744d488912b7a06441838309015604c48864035802a00be05d801f005e00ce0168017124a034a017c02f2e32007c283804f0ac203cc0dd801706225254065848301c206e4af281ef2efa5a9ca04402f803e013c2b080ab006600d401790e7035a03e48c4402f805a01442b08021005d00d62b095e503f6003a019c0ab1eca581caf2402f86a202ac87381b901f218d200fc0bb009e1584002801f064a26a41838fef009e007c2b0832513520c1c184803309da00ba019d40d113a158419289a9060e0c24495809b2e7e0c0c016910d101e36f4346850b0b0e186c45c864f048e0272017cd6520c1007e00f81ef040600acb3880d280570014051401f85b6007c31a83032be5007e1858066801755ec447893d24a61584005401b80a2223c449925311164bdcaa78078800b0014007801f002e050c069801b014a4c7c44a92811b0a02ec2f280fd0002224c456888f24a6004404f8561034e00d401580b10166001c0f7810d2b6a03841cd806680570014007801f002e050c069801b01fa00042d381a70022027c04a8321064a1d5c00a806701c207b4188830b16b1007e002800f0036029498f888f24a6225c46e81a70022027c00f80690066495c00a832112be523ca49806701c20a14346830b2d190096188811b2ea258a416a401f8022027c23380bb12de0d2c069801502a24fc4070817b0139006e008800501fa0254055801b00c6007c03480b70409007e00d8063000a003c03380450022027c2b080cb2e3200d402c94df01a60094447925324e602bc058801503de0c8402696870a224c64a978597003d009601a80fd2b8203940a880168017))) (q (ReplayFast.packedGroup 3 0x18c0058c8f11ed002e000830f0362002c05380a30296524c02a868d0c01002e0d885c90caa0ea4b2a4009a8fa0002003c0670002011ca90958701c20c740a09525032205bc142800f000e018c069803100a20d4402785610b9e07c432580b50626307414988d5070e103c07594930d1a0a7c16682cf058a031c00c8982800f000402395212b0e038418e81412a4a06440b78285051a003cb8c804f0ac2001c06580d300c6173c0f8864b016a0144018829311aa0c4c04e843529265b0434687930fe20a843ba82cf0bc201ec202947d0ac6045a003c04f0ac203dc030800724a602d4993807e800f02ec4a988cd0caa) (q (ReplayFast.packedGroup 2 0x4a000c0050006000406b800f00160024003804f0ac200a400680150b9e03a40f88177118e22849938062802b0024069400daa420002005c0070145002600680010016548c0048d932e3201bc080400d8002002ca91800f000e028c05d824f00c5002e00095212efa00260078d9301c2001c00480012a42) (ReplayFast.packedGroup 0 0x80110045000600080170022027c00080050156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37655 : (runProg 6 (evenMask 217) (s37655,get4 s37655 0) p37655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h56 h82 h85 h102 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3197,Z7238,(R u1 Z3 1)⟩,⟨Z738,Z4160,(R Z7810 u104 104),Z738⟩,⟨(R u91 Z1426 91),Z5965,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2355 u38 38),Z6748,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z184,Z3337,Z7366,Z184⟩,⟨Z828,Z4524,Z828,Z828⟩,⟨Z1546,Z6186,Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z6851,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z472,Z3570,(R (R Z7504 u82 82) u104 104),Z472⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z4802 u8 8),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6394 u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 Z2797 118),Z6971,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z648,Z3826,Z7699,Z648⟩,⟨(R Z1253 u120 120),Z5171,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u121 Z2102 121),(R Z6606 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R Z7091 u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3241,Z7260,(R u65 Z27 65)⟩,⟨Z764,Z4252,Z7839,Z764⟩,⟨Z1483,(R Z6000 u104 104),Z1483,Z1483⟩,⟨Z2389,Z6773,Z2389,Z2389⟩⟩,⟨⟨Z287,Z3386,(R Z7399 u82 82),Z287⟩,⟨Z907,Z4640,Z907,Z907⟩,⟨(R u91 Z1585 91),Z6246,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u118 Z2578 118),Z6872,(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨Z508,Z3615,(R Z7538 u82 82),Z508⟩,⟨Z1148,(R Z4847 u8 8),Z1148,Z1148⟩,⟨(R Z1814 u100 100),Z6474,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2853 u117 117) u120 120),(R (R Z6994 u44 44) u108 108),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨Z679,Z3864,Z7736,Z679⟩,⟨Z1330,Z5356,Z1330,Z1330⟩,⟨Z2162,(R (R Z6633 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7136,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3271,Z7296,(R u65 Z62 65)⟩,⟨Z784,Z4340,Z784,Z784⟩,⟨Z1511,Z6038,Z1511,Z1511⟩,⟨Z2427,(R Z6795 u82 82),Z2427,Z2427⟩⟩,⟨⟨(R Z349 u69 69),Z3441,Z7442,(R Z349 u69 69)⟩,⟨Z989,Z4728,Z989,Z989⟩,⟨Z1626,(R Z6293 u82 82),Z1626,Z1626⟩,⟨Z2632,(R Z6903 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z555 91),Z3666,(R (R Z7645 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u85 Z1186 85),Z5041,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1882 37),Z6534,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R (R Z7016 u44 44) u108 108),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨Z701,(R Z3996 u8 8),Z7757,Z701⟩,⟨(R u27 Z1374 27),Z5443,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2219 u108 108),Z6676,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3102 u108 108),Z7161,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3296,(R (R Z7346 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z812,Z4436,Z812,Z812⟩,⟨Z1529,(R Z6114 u82 82),Z1529,Z1529⟩,⟨Z2451,Z6829,Z2451,Z2451⟩⟩,⟨⟨(R Z404 u104 104),Z3498,(R Z7463 u104 104),(R Z404 u104 104)⟩,⟨Z1033,(R Z4767 u8 8),Z1033,Z1033⟩,⟨Z1648,(R Z6357 u82 82),Z1648,Z1648⟩,⟨(R u56 (R u36 Z2664 36) 56),Z6927,(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩⟩,⟨⟨Z605,Z3752,(R (R Z7668 u44 44) u108 108),Z605⟩,⟨(R u56 Z1219 56),Z5101,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1974 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),Z7058,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z717,Z4072,Z7782,Z717⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z6726,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3174,(R Z7194 u104 104),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u118 Z3201 118),Z7244,(R u1 Z10 1)⟩,⟨Z749,Z4180,(R (R Z7818 u44 44) u108 108),Z749⟩,⟨(R u91 Z1430 91),(R Z5974 u82 82),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,Z6755,Z2365,Z2365⟩⟩,⟨⟨(R Z191 u100 100),Z3352,(R Z7373 u104 104),(R Z191 u100 100)⟩,⟨(R u1 Z840 1),Z4544,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1550,(R Z6201 u104 104),Z1550,Z1550⟩,⟨(R u121 Z2529 121),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z481,Z3578,(R Z7512 u82 82),Z481⟩,⟨Z1109,(R Z4812 u8 8),Z1109,Z1109⟩,⟨(R u36 Z1726 36),Z6454,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R Z6975 u44 44) u108 108),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3833,(R (R Z7712 u44 44) u108 108),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5211,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,(R Z6611 u104 104),Z2122,Z2122⟩,⟨(R u57 Z2956 57),Z7114,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3251,(R Z7267 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z770,Z4272,Z770,Z770⟩,⟨Z1496,(R (R Z6004 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2404,Z6781,Z2404,Z2404⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3412,Z7424,(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z941 27),Z4656,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),(R Z6261 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,Z6877,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z518 27),Z3632,(R (R Z7544 u82 82) u104 104),(R u27 Z518 27)⟩,⟨Z1168,(R Z4869 u8 8),Z1168,Z1168⟩,⟨(R u36 Z1821 36),Z6497,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2858 u117 117),Z7000,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z683,Z3874,(R (R (R Z7741 u44 44) u104 104) u108 108),Z683⟩,⟨(R Z1354 u82 82),Z5402,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2166 u108 108),(R (R Z6639 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7141,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3275 56),Z7301,(R u65 Z68 65)⟩,⟨(R Z798 u8 8),Z4364,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,Z6066,Z1515,Z1515⟩,⟨Z2432,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2432,Z2432⟩⟩,⟨⟨Z381,Z3449,Z7447,Z381⟩,⟨Z1001,(R Z4738 u8 8),Z1001,Z1001⟩,⟨Z1631,Z6313,Z1631,Z1631⟩,⟨Z2644,(R Z6909 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z566,Z3713,Z7650,Z566⟩,⟨(R u85 Z1190 85),Z5072,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1898 101),(R (R Z6542 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2917 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z705,(R Z4016 u8 8),Z7764,Z705⟩,⟨(R u91 Z1380 91),Z5462,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z6694,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3116 57),Z7173,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3303,Z7353,(R u65 Z126 65)⟩,⟨Z816,Z4452,Z816,Z816⟩,⟨Z1533,Z6130,Z1533,Z1533⟩,⟨(R Z2460 u44 44),Z6837,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z3512,(R (R Z7469 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1037 u82 82),(R Z4773 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1652,(R Z6365 u82 82),Z1652,Z1652⟩,⟨Z2677,Z6936,Z2677,Z2677⟩⟩,⟨⟨(R Z614 u108 108),Z3760,Z7673,(R Z614 u108 108)⟩,⟨Z1230,Z5116,Z1230,Z1230⟩,⟨(R u101 Z1998 101),Z6585,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),Z7066,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z721,Z4096,Z7792,Z721⟩,⟨(R u27 Z1398 27),Z5851,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6732,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,(R Z7204 u82 82),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3207,(R (R Z7250 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z754,Z4204,(R (R Z7823 u44 44) u108 108),Z754⟩,⟨Z1457,Z5985,Z1457,Z1457⟩,⟨Z2374,Z6759,Z2374,Z2374⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3373,(R (R Z7378 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z892,Z4596,Z892,Z892⟩,⟨(R u27 Z1559 27),(R (R Z6208 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,(R Z6861 u104 104),Z2561,Z2561⟩⟩,⟨⟨Z489,Z3593,(R (R Z7523 u82 82) u104 104),Z489⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z4829 u8 8),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6460,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u56 Z2810 56),Z6982,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z671,Z3841,(R (R Z7717 u44 44) u108 108),Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5261,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2137,(R Z6616 u104 104),Z2137,Z2137⟩,⟨(R u121 Z2976 121),Z7122,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3260,(R (R Z7272 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z774,Z4304,Z774,Z774⟩,⟨Z1503,Z6014,Z1503,Z1503⟩,⟨Z2408,(R Z6785 u104 104),Z2408,Z2408⟩⟩,⟨⟨(R Z323 u8 8),Z3418,Z7428,(R Z323 u8 8)⟩,⟨(R u91 Z964 91),Z4672,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,(R (R Z6266 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2616,Z6889,Z2616,Z2616⟩⟩,⟨⟨(R u27 Z531 27),Z3639,(R (R (R Z7548 u44 44) u82 82) u108 108),(R u27 Z531 27)⟩,⟨(R u85 Z1175 85),Z4910,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u36 Z1828 36),(R (R Z6507 u44 44) u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u56 Z2867 56),Z7004,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z687,Z3880,(R Z7746 u104 104),Z687⟩,⟨(R Z1358 u82 82),Z5420,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2170,(R (R Z6648 u44 44) u108 108),Z2170,Z2170⟩,⟨Z3074,(R Z7148 u104 104),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 Z3279 56),(R Z7316 u82 82),(R u1 Z89 1)⟩,⟨(R Z803 u8 8),Z4388,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1519,(R (R Z6076 u44 44) u108 108),Z1519,Z1519⟩,⟨Z2437,(R Z6805 u82 82),Z2437,Z2437⟩⟩,⟨⟨Z387,Z3472,Z7452,Z387⟩,⟨Z1008,(R Z4753 u8 8),Z1008,Z1008⟩,⟨Z1640,(R (R Z6321 u44 44) u108 108),Z1640,Z1640⟩,⟨(R u56 Z2648 56),Z6913,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3724,Z7656,(R Z588 u44 44)⟩,⟨Z1201,Z5081,Z1201,Z1201⟩,⟨(R u37 Z1960 37),Z6562,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2925 57),Z7027,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z709,(R Z4032 u8 8),(R Z7770 u104 104),Z709⟩,⟨(R u91 Z1384 91),Z5491,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z6715,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3137 121),Z7179,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z139,(R Z3312 u120 120),Z7357,Z139⟩,⟨Z820,Z4472,Z820,Z820⟩,⟨Z1538,(R Z6140 u104 104),Z1538,Z1538⟩,⟨Z2471,Z6842,Z2471,Z2471⟩⟩,⟨⟨(R u65 Z434 65),Z3545,Z7475,(R u65 Z434 65)⟩,⟨(R u85 Z1069 85),(R Z4784 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1656,(R (R Z6372 u82 82) u104 104),Z1656,Z1656⟩,⟨(R Z2695 u120 120),Z6940,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z618,Z3775,Z7680,Z618⟩,⟨Z1238,Z5136,Z1238,Z1238⟩,⟨(R u56 (R u36 Z2017 36) 56),Z6594,(R u56 (R u36 Z2017 36) 56),(R u56 (R u36 Z2017 36) 56)⟩,⟨(R u121 Z2943 121),Z7072,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z726,Z4124,(R (R (R Z7799 u44 44) u104 104) u108 108),Z726⟩,⟨(R u27 Z1402 27),(R Z5922 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,Z6738,Z2341,Z2341⟩,⟨(R u118 Z3186 118),(R Z7211 u82 82),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3234,Z7256,(R u65 Z22 65)⟩,⟨Z759,Z4228,(R (R Z7829 u44 44) u108 108),Z759⟩,⟨(R u85 Z1475 85),Z5993,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2380 u102 102),Z6769,(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3380,Z7383,(R (R Z270 u8 8) u38 38)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨(R u27 Z1570 27),Z6225,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2567 u54 54),(R (R Z6865 u44 44) u108 108),(R Z2567 u54 54),(R Z2567 u54 54)⟩⟩,⟨⟨Z501,Z3603,(R Z7530 u82 82),Z501⟩,⟨Z1135,(R Z4835 u8 8),Z1135,Z1135⟩,⟨(R u36 Z1773 36),(R (R Z6466 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u56 Z2816 56),Z6988,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z675,Z3860,Z7728,Z675⟩,⟨Z1321,Z5320,Z1321,Z1321⟩,⟨Z2150,(R Z6625 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2980 121),Z7131,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3265,(R (R Z7277 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z778,Z4320,Z778,Z778⟩,⟨Z1507,Z6024,Z1507,Z1507⟩,⟨Z2415,Z6789,Z2415,Z2415⟩⟩,⟨⟨Z334,Z3433,Z7434,Z334⟩,⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1618,Z6277,Z1618,Z1618⟩,⟨Z2623,Z6897,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z546 91),Z3654,Z7633,(R u91 Z546 91)⟩,⟨Z1180,Z4945,Z1180,Z1180⟩,⟨(R u36 Z1837 36),Z6517,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u56 Z2877 56),(R Z7011 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z691,(R Z3980 u8 8),(R (R Z7750 u44 44) u108 108),Z691⟩,⟨(R u27 Z1367 27),Z5436,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2207,Z6660,Z2207,Z2207⟩,⟨Z3096,(R (R Z7153 u44 44) u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u56 Z3284 56),(R (R Z7336 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z808,Z4416,Z808,Z808⟩,⟨Z1524,Z6088,Z1524,Z1524⟩,⟨Z2444,(R (R Z6822 u44 44) u108 108),Z2444,Z2444⟩⟩,⟨⟨Z396,Z3491,Z7457,Z396⟩,⟨Z1021,(R Z4757 u8 8),Z1021,Z1021⟩,⟨Z1644,Z6341,Z1644,Z1644⟩,⟨(R u56 Z2654 56),Z6922,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z593,Z3746,(R Z7662 u104 104),Z593⟩,⟨(R u56 Z1208 56),Z5093,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1970 37),(R Z6571 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),(R Z7045 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4052,(R (R Z7777 u44 44) u108 108),Z713⟩,⟨(R u91 Z1389 91),Z5587,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6722,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z7190,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3316 u120 120),(R Z7362 u104 104),(R Z162 u8 8)⟩,⟨Z824,Z4504,Z824,Z824⟩,⟨Z1542,Z6154,Z1542,Z1542⟩,⟨(R Z2485 u104 104),Z6847,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3564,Z7485,(R u65 Z450 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4792 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6382 u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6949 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z642,Z3787,Z7691,Z642⟩,⟨(R Z1249 u120 120),Z5146,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2086,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2086,Z2086⟩,⟨(R u57 Z2947 57),Z7078,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z732,Z4140,(R Z7804 u104 104),Z732⟩,⟨(R u91 Z1422 91),Z5958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),Z6743,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u118 Z3193 118),(R (R Z7231 u44 44) u108 108),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u118 Z3198 118),Z7239,(R u1 Z5 1)⟩,⟨Z739,Z4164,(R Z7811 u104 104),Z739⟩,⟨(R u91 Z1427 91),Z5966,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,Z6749,Z2359,Z2359⟩⟩,⟨⟨Z188,Z3339,(R (R (R Z7370 u44 44) u104 104) u108 108),Z188⟩,⟨Z829,Z4528,Z829,Z829⟩,⟨Z1547,Z6189,Z1547,Z1547⟩,⟨Z2511,Z6852,Z2511,Z2511⟩⟩,⟨⟨Z475,Z3572,(R (R (R Z7505 u44 44) u82 82) u108 108),Z475⟩,⟨Z1095,(R Z4806 u8 8),Z1095,Z1095⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6397 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z6972,(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z654,Z3828,Z7700,Z654⟩,⟨Z1254,Z5177,Z1254,Z1254⟩,⟨(R u121 Z2106 121),(R Z6608 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),Z7108,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3245,Z7261,(R u65 Z31 65)⟩,⟨Z765,Z4256,Z7844,Z765⟩,⟨(R u85 Z1487 85),(R (R Z6001 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2392,Z6774,Z2392,Z2392⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3388,(R Z7401 u82 82),(R (R Z295 u69 69) u102 102)⟩,⟨Z908,Z4644,Z908,Z908⟩,⟨(R u91 Z1586 91),Z6249,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u118 Z2579 118),Z6873,(R u118 Z2579 118),(R u118 Z2579 118)⟩⟩,⟨⟨Z509,Z3616,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),Z509⟩,⟨Z1156,(R Z4852 u8 8),Z1156,Z1156⟩,⟨(R Z1815 u100 100),Z6477,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2854 u117 117) u120 120),Z6996,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z680,Z3866,Z7737,Z680⟩,⟨Z1331,Z5397,Z1331,Z1331⟩,⟨Z2163,(R (R Z6636 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7138 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z3272 56),Z7297,(R u65 Z63 65)⟩,⟨Z787,Z4344,Z787,Z787⟩,⟨Z1512,Z6040,Z1512,Z1512⟩,⟨Z2429,(R Z6796 u82 82),Z2429,Z2429⟩⟩,⟨⟨(R Z350 u69 69),Z3443,Z7444,(R Z350 u69 69)⟩,⟨Z990,Z4732,Z990,Z990⟩,⟨Z1628,Z6304,Z1628,Z1628⟩,⟨Z2639,Z6905,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z557 91),Z3670,Z7646,(R u91 Z557 91)⟩,⟨(R u85 Z1187 85),Z5059,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6536,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R Z2885 u54 54) 56),(R (R Z7017 u44 44) u108 108),(R u56 (R Z2885 u54 54) 56),(R u56 (R Z2885 u54 54) 56)⟩⟩,⟨⟨Z702,(R Z4000 u8 8),Z7759,Z702⟩,⟨(R u27 Z1377 27),Z5452,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2220 u108 108),Z6682,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3105,Z7163,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3297,Z7347,(R u65 Z117 65)⟩,⟨Z813,Z4440,Z813,Z813⟩,⟨Z1530,Z6122,Z1530,Z1530⟩,⟨Z2455,(R (R Z6832 u44 44) u108 108),Z2455,Z2455⟩⟩,⟨⟨(R Z405 u104 104),Z3508,(R Z7464 u104 104),(R Z405 u104 104)⟩,⟨Z1034,(R Z4769 u8 8),Z1034,Z1034⟩,⟨Z1649,(R Z6358 u82 82),Z1649,Z1649⟩,⟨(R u56 Z2665 56),Z6928,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z608,Z3754,(R (R Z7669 u44 44) u108 108),Z608⟩,⟨(R Z1222 u8 8),Z5102,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1995 101),Z6577,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),(R Z7060 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z718,Z4076,Z7783,Z718⟩,⟨(R u27 Z1395 27),Z5736,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z6729,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3177,(R (R Z7195 u44 44) u108 108),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u118 Z3202 118),Z7246,(R u1 Z11 1)⟩,⟨Z751,Z4184,(R (R Z7819 u44 44) u108 108),Z751⟩,⟨Z1446,(R Z5976 u82 82),Z1446,Z1446⟩,⟨Z2367,(R Z6756 u104 104),Z2367,Z2367⟩⟩,⟨⟨(R Z192 u100 100),Z3353,(R Z7375 u104 104),(R Z192 u100 100)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4548,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,(R Z6204 u104 104),Z1552,Z1552⟩,⟨(R Z2537 u117 117),(R Z6857 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z482,Z3579,(R Z7513 u82 82),Z482⟩,⟨Z1112,(R Z4815 u8 8),Z1112,Z1112⟩,⟨(R Z1737 u38 38),Z6455,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),Z6977,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨(R Z668 u69 69),Z3835,(R (R Z7713 u44 44) u108 108),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5214,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,(R Z6612 u104 104),Z2126,Z2126⟩,⟨(R u121 Z2973 121),Z7116,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z35,Z3257,(R Z7268 u104 104),Z35⟩,⟨Z771,Z4280,Z771,Z771⟩,⟨Z1500,Z6005,Z1500,Z1500⟩,⟨Z2405,Z6782,Z2405,Z2405⟩⟩,⟨⟨Z300,Z3413,Z7425,Z300⟩,⟨(R u27 Z945 27),Z4664,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),(R Z6262 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,Z6879,Z2600,Z2600⟩⟩,⟨⟨(R u27 Z520 27),Z3633,(R (R Z7545 u82 82) u104 104),(R u27 Z520 27)⟩,⟨(R Z1169 u21 21),(R Z4888 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u36 Z1822 36),Z6498,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u56 Z2864 56),(R Z7001 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z684,Z3875,(R Z7742 u104 104),Z684⟩,⟨(R Z1355 u82 82),Z5409,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2167 u108 108),(R (R Z6640 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3276,Z7303,(R u65 Z70 65)⟩,⟨(R Z799 u8 8),Z4368,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1516,(R Z6070 u104 104),Z1516,Z1516⟩,⟨Z2433,(R Z6800 u82 82),Z2433,Z2433⟩⟩,⟨⟨Z382,Z3460,Z7448,Z382⟩,⟨Z1002,(R Z4744 u8 8),Z1002,Z1002⟩,⟨Z1632,Z6316,Z1632,Z1632⟩,⟨Z2645,(R (R Z6910 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z576,Z3716,(R (R Z7653 u44 44) u108 108),Z576⟩,⟨Z1193,Z5074,Z1193,Z1193⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R Z6544 u44 44) u108 108),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,⟨(R u57 Z2918 57),Z7022,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z706,(R Z4020 u8 8),Z7765,Z706⟩,⟨(R u91 Z1381 91),Z5463,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z6697,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3118 57),Z7176,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,(R Z7354 u104 104),(R u65 Z127 65)⟩,⟨Z817,Z4460,Z817,Z817⟩,⟨Z1534,Z6132,Z1534,Z1534⟩,⟨(R Z2461 u44 44),Z6839,(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u1 Z417 1),Z3536,(R (R Z7470 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R Z1038 u82 82),(R Z4777 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1653,(R Z6366 u82 82),Z1653,Z1653⟩,⟨Z2682,Z6937,Z2682,Z2682⟩⟩,⟨⟨(R Z615 u108 108),Z3762,Z7674,(R Z615 u108 108)⟩,⟨Z1232,Z5125,Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z6586,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),(R Z7068 u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z722,Z4100,Z7793,Z722⟩,⟨(R u27 Z1399 27),Z5852,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,Z6733,Z2325,Z2325⟩,⟨(R Z3182 u54 54),(R Z7205 u82 82),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,Z7252,(R u1 Z18 1)⟩,⟨Z755,Z4212,(R (R Z7825 u44 44) u108 108),Z755⟩,⟨(R Z1469 u21 21),Z5986,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2376 u102 102),Z6762,(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3375,(R (R Z7379 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z894,Z4600,Z894,Z894⟩,⟨(R u27 Z1560 27),Z6214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u54 54),(R Z6862 u104 104),(R Z2562 u54 54),(R Z2562 u54 54)⟩⟩,⟨⟨Z497,Z3596,(R (R (R Z7524 u44 44) u82 82) u108 108),Z497⟩,⟨(R u85 Z1129 85),(R Z4831 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6461 u104 104),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u56 Z2811 56),Z6983,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z672,Z3854,Z7719,Z672⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5292,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2140 u44 44),(R Z6621 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2977 121),Z7128,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3262,(R (R Z7273 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z775,Z4308,Z775,Z775⟩,⟨Z1504,Z6016,Z1504,Z1504⟩,⟨Z2409,(R (R Z6786 u44 44) u108 108),Z2409,Z2409⟩⟩,⟨⟨(R Z324 u8 8),Z3420,Z7429,(R Z324 u8 8)⟩,⟨(R u91 Z967 91),Z4676,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1609,(R (R Z6268 u44 44) u108 108),Z1609,Z1609⟩,⟨Z2618,Z6891,Z2618,Z2618⟩⟩,⟨⟨Z534,Z3641,(R (R (R Z7550 u44 44) u82 82) u108 108),Z534⟩,⟨(R u85 Z1176 85),Z4914,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u36 Z1830 36),(R (R Z6508 u44 44) u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u56 Z2868 56),Z7005,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z688,Z3881,(R Z7747 u104 104),Z688⟩,⟨(R u27 Z1362 27),Z5431,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2188,(R (R Z6652 u44 44) u108 108),Z2188,Z2188⟩,⟨(R Z3075 u44 44),(R Z7150 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u56 Z3281 56),Z7333,(R u1 Z92 1)⟩,⟨Z804,Z4392,Z804,Z804⟩,⟨Z1521,Z6078,Z1521,Z1521⟩,⟨Z2438,Z6819,Z2438,Z2438⟩⟩,⟨⟨Z390,Z3475,(R (R Z7454 u44 44) u108 108),Z390⟩,⟨Z1011,(R Z4754 u8 8),Z1011,Z1011⟩,⟨Z1641,(R (R Z6322 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2649,Z6917,Z2649,Z2649⟩⟩,⟨⟨(R Z589 u44 44),Z3742,Z7658,(R Z589 u44 44)⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨(R u37 Z1961 37),Z6564,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2927 57),Z7033,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z710,(R Z4040 u8 8),(R Z7772 u104 104),Z710⟩,⟨(R u91 Z1385 91),Z5493,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),Z6716,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R Z7180 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z141,Z3313,Z7358,Z141⟩,⟨Z821,Z4480,Z821,Z821⟩,⟨Z1539,(R (R Z6141 u44 44) u108 108),Z1539,Z1539⟩,⟨Z2477,Z6843,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z437 65),Z3547,Z7477,(R u65 Z437 65)⟩,⟨(R u85 Z1070 85),(R Z4785 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1657,(R (R (R Z6373 u44 44) u82 82) u108 108),Z1657,Z1657⟩,⟨(R (R Z2696 u100 100) u120 120),Z6942,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z621,Z3776,Z7683,Z621⟩,⟨Z1239,Z5139,Z1239,Z1239⟩,⟨(R u56 (R u36 Z2028 36) 56),Z6596,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,⟨(R u121 Z2944 121),(R Z7074 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z728,Z4128,(R (R (R Z7801 u44 44) u104 104) u108 108),Z728⟩,⟨(R u27 Z1403 27),(R (R Z5926 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z6739,Z2342,Z2342⟩,⟨Z3187,Z7228,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3236,(R Z7257 u104 104),(R u65 Z23 65)⟩,⟨Z760,Z4232,(R (R Z7832 u44 44) u108 108),Z760⟩,⟨Z1476,Z5994,Z1476,Z1476⟩,⟨(R Z2381 u102 102),Z6770,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3382,Z7384,(R (R Z271 u8 8) u38 38)⟩,⟨Z904,Z4620,Z904,Z904⟩,⟨(R u27 Z1571 27),Z6229,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 Z2568 118),(R (R Z6867 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩⟩,⟨⟨Z505,Z3604,(R (R Z7531 u82 82) u104 104),Z505⟩,⟨(R u118 Z1136 118),(R Z4836 u8 8),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1791,(R (R Z6467 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2817,Z6990,Z2817,Z2817⟩⟩,⟨⟨Z676,Z3861,(R Z7733 u104 104),Z676⟩,⟨Z1324,Z5341,Z1324,Z1324⟩,⟨Z2152,(R (R Z6629 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u121 Z2981 121),Z7132,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z3266 56),Z7281,(R u1 Z43 1)⟩,⟨Z780,Z4324,Z780,Z780⟩,⟨Z1508,Z6030,Z1508,Z1508⟩,⟨Z2418,Z6791,Z2418,Z2418⟩⟩,⟨⟨Z335,Z3436,(R (R Z7437 u44 44) u108 108),Z335⟩,⟨(R u91 Z980 91),Z4700,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1620,Z6278,Z1620,Z1620⟩,⟨Z2626,Z6899,Z2626,Z2626⟩⟩,⟨⟨(R u91 Z548 91),Z3661,(R (R Z7636 u44 44) u108 108),(R u91 Z548 91)⟩,⟨Z1182,Z4959,Z1182,Z1182⟩,⟨(R (R u36 Z1843 36) u44 44),Z6518,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u56 Z2878 56),(R Z7012 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z698,(R Z3984 u8 8),(R (R Z7752 u44 44) u108 108),Z698⟩,⟨(R u27 Z1368 27),Z5438,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2211,Z6665,Z2211,Z2211⟩,⟨(R Z3099 u108 108),(R (R Z7154 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3291,Z7339,(R u1 Z103 1)⟩,⟨Z809,Z4420,Z809,Z809⟩,⟨Z1525,Z6094,Z1525,Z1525⟩,⟨Z2445,Z6824,Z2445,Z2445⟩⟩,⟨⟨(R Z401 u104 104),Z3493,Z7460,(R Z401 u104 104)⟩,⟨Z1022,(R Z4759 u8 8),Z1022,Z1022⟩,⟨Z1645,Z6345,Z1645,Z1645⟩,⟨(R u56 Z2658 56),(R Z6924 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z596,Z3747,(R Z7663 u104 104),Z596⟩,⟨(R u56 Z1210 56),Z5095,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1971 37),(R Z6572 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z714,Z4060,(R (R Z7778 u44 44) u108 108),Z714⟩,⟨(R u91 Z1390 91),Z5607,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z6723 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3155 u117 117),Z7191,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z172,Z3317,(R (R Z7363 u44 44) u108 108),Z172⟩,⟨Z825,Z4508,Z825,Z825⟩,⟨Z1543,Z6169,Z1543,Z1543⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6848 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z455,Z3566,Z7488,Z455⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4794 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6385 u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2712 37),(R (R Z6951 u82 82) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z643,Z3801,Z7693,Z643⟩,⟨(R Z1250 u120 120),Z5147,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u121 Z2093 121),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7080,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,Z4144,(R Z7806 u104 104),Z733⟩,⟨(R u91 Z1423 91),Z5959,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),Z6744,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3194,Z7232,Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u118 Z3199 118),(R (R Z7241 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z742,Z4168,(R Z7813 u104 104),Z742⟩,⟨(R u91 Z1428 91),Z5969,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,(R Z6750 u82 82),Z2361,Z2361⟩⟩,⟨⟨(R Z189 u100 100),Z3341,(R Z7371 u104 104),(R Z189 u100 100)⟩,⟨Z830,Z4532,Z830,Z830⟩,⟨Z1548,Z6194,Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z6854,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z478,Z3574,(R Z7507 u82 82),Z478⟩,⟨Z1106,(R Z4808 u8 8),Z1106,Z1106⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6450,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z6973,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨Z660,Z3829,Z7701,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5208,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,(R Z6609 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R Z7110 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3246,(R (R (R Z7265 u44 44) u104 104) u108 108),(R u65 Z32 65)⟩,⟨Z766,Z4264,Z7851,Z766⟩,⟨(R u85 Z1488 85),(R (R Z6002 u44 44) u108 108),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3390,(R (R Z7403 u82 82) u104 104),(R (R Z296 u69 69) u102 102)⟩,⟨Z909,Z4648,Z909,Z909⟩,⟨(R u91 Z1590 91),Z6250,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u118 Z2584 118),Z6874,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z510,Z3619,(R (R Z7540 u82 82) u104 104),Z510⟩,⟨Z1158,(R Z4853 u8 8),Z1158,Z1158⟩,⟨Z1817,Z6478,Z1817,Z1817⟩,⟨(R (R Z2855 u117 117) u120 120),Z6997,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨Z681,Z3868,Z7739,Z681⟩,⟨Z1345,Z5400,Z1345,Z1345⟩,⟨(R Z2164 u108 108),(R (R Z6637 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7139,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u56 Z3273 56),(R Z7299 u104 104),(R u65 Z65 65)⟩,⟨Z789,Z4348,Z789,Z789⟩,⟨Z1513,(R Z6046 u82 82),Z1513,Z1513⟩,⟨Z2430,(R Z6797 u82 82),Z2430,Z2430⟩⟩,⟨⟨(R Z352 u69 69),Z3445,(R Z7445 u104 104),(R Z352 u69 69)⟩,⟨Z992,(R Z4733 u8 8),Z992,Z992⟩,⟨Z1629,Z6305,Z1629,Z1629⟩,⟨Z2641,Z6906,Z2641,Z2641⟩⟩,⟨⟨Z560,Z3697,Z7647,Z560⟩,⟨(R u85 Z1188 85),Z5065,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1894 101),(R Z6538 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z703,(R Z4004 u8 8),Z7761,Z703⟩,⟨(R u91 Z1378 91),Z5453,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z6684,Z2222,Z2222⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3300,Z7349,(R u65 Z118 65)⟩,⟨Z814,Z4444,Z814,Z814⟩,⟨Z1531,Z6125,Z1531,Z1531⟩,⟨(R Z2456 u44 44),Z6833,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z406,Z3509,(R Z7467 u104 104),Z406⟩,⟨Z1035,(R Z4770 u8 8),Z1035,Z1035⟩,⟨Z1650,(R Z6362 u82 82),Z1650,Z1650⟩,⟨(R u56 (R u36 Z2666 36) 56),Z6934,(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩⟩,⟨⟨Z612,Z3756,(R (R Z7671 u44 44) u108 108),Z612⟩,⟨Z1228,Z5104,Z1228,Z1228⟩,⟨(R u101 Z1996 101),Z6581,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z719,Z4080,Z7786,Z719⟩,⟨(R u27 Z1396 27),Z5737,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6730,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3179 u54 54),Z7196,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3203,Z7248,(R u1 Z15 1)⟩,⟨Z752,Z4188,(R (R Z7821 u44 44) u108 108),Z752⟩,⟨Z1447,Z5981,Z1447,Z1447⟩,⟨Z2368,(R (R Z6757 u44 44) u108 108),Z2368,Z2368⟩⟩,⟨⟨(R Z193 u100 100),Z3355,(R Z7376 u104 104),(R Z193 u100 100)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4552,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),(R (R Z6205 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z6858 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z484,Z3589,(R (R (R Z7515 u44 44) u82 82) u108 108),Z484⟩,⟨(R u85 Z1123 85),(R Z4826 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1758,Z6456,Z1758,Z1758⟩,⟨Z2806,Z6978,Z2806,Z2806⟩⟩,⟨⟨(R Z669 u69 69),Z3837,(R (R Z7714 u44 44) u108 108),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5215,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,(R Z6613 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2974 121),Z7118,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3258,(R Z7270 u104 104),(R u1 Z36 1)⟩,⟨Z772,Z4288,Z772,Z772⟩,⟨Z1501,Z6010,Z1501,Z1501⟩,⟨Z2406,Z6783,Z2406,Z2406⟩⟩,⟨⟨(R Z321 u8 8),Z3415,(R Z7426 u104 104),(R Z321 u8 8)⟩,⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),(R Z6264 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z6880,Z2606,Z2606⟩⟩,⟨⟨(R u27 Z522 27),Z3635,(R (R (R Z7546 u44 44) u82 82) u108 108),(R u27 Z522 27)⟩,⟨(R Z1170 u21 21),Z4904,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u36 Z1824 36),(R (R Z6505 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u56 Z2865 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z685,Z3876,(R Z7743 u104 104),Z685⟩,⟨Z1356,Z5415,Z1356,Z1356⟩,⟨Z2168,(R (R Z6645 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3277,(R (R Z7312 u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R Z801 u8 8),Z4372,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1517,(R Z6072 u104 104),Z1517,Z1517⟩,⟨Z2434,(R Z6801 u82 82),Z2434,Z2434⟩⟩,⟨⟨Z384,Z3469,Z7449,Z384⟩,⟨Z1003,(R Z4751 u8 8),Z1003,Z1003⟩,⟨Z1635,(R Z6317 u104 104),Z1635,Z1635⟩,⟨Z2646,Z6911,Z2646,Z2646⟩⟩,⟨⟨Z577,Z3718,Z7654,Z577⟩,⟨Z1194,Z5077,Z1194,Z1194⟩,⟨Z1958,Z6554,Z1958,Z1958⟩,⟨(R u57 Z2923 57),Z7023,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z707,(R Z4024 u8 8),Z7768,Z707⟩,⟨(R u91 Z1382 91),Z5481,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),Z6709,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3123 57),Z7177,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3309,(R (R Z7355 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z818,Z4464,Z818,Z818⟩,⟨Z1536,(R Z6138 u104 104),Z1536,Z1536⟩,⟨Z2464,(R Z6840 u104 104),Z2464,Z2464⟩⟩,⟨⟨(R u1 Z424 1),Z3538,(R (R Z7472 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R Z1039 u82 82),(R Z4781 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1654,(R (R Z6369 u82 82) u104 104),Z1654,Z1654⟩,⟨Z2688,(R Z6938 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R Z616 u108 108),Z3763,Z7676,(R Z616 u108 108)⟩,⟨Z1233,Z5126,Z1233,Z1233⟩,⟨(R u101 Z2000 101),Z6588,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),Z7070,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z723,Z4112,(R (R (R Z7797 u44 44) u104 104) u108 108),Z723⟩,⟨(R u27 Z1400 27),Z5894,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z6734 u82 82),Z2329,Z2329⟩,⟨(R Z3183 u54 54),(R (R Z7207 u82 82) u104 104),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3219,Z7253,(R u65 Z19 65)⟩,⟨Z757,Z4220,(R (R Z7826 u44 44) u108 108),Z757⟩,⟨Z1470,Z5990,Z1470,Z1470⟩,⟨(R Z2377 u102 102),(R Z6765 u82 82),(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨Z247,Z3376,(R (R Z7381 u44 44) u108 108),Z247⟩,⟨Z896,Z4604,Z896,Z896⟩,⟨(R u27 Z1565 27),Z6217,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u54 54),(R (R Z6863 u44 44) u108 108),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨Z498,Z3599,(R Z7525 u82 82),Z498⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z4832 u8 8),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z1762 u100 100),(R Z6464 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2813 56),(R (R Z6985 u44 44) u108 108),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z673,Z3858,Z7721,Z673⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨(R Z2141 u44 44),(R Z6622 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7129 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,(R (R Z7274 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z776,Z4312,Z776,Z776⟩,⟨Z1505,Z6021,Z1505,Z1505⟩,⟨Z2411,Z6787,Z2411,Z2411⟩⟩,⟨⟨Z326,Z3425,Z7430,Z326⟩,⟨(R u91 Z971 91),Z4684,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1614,Z6269,Z1614,Z1614⟩,⟨Z2619,(R Z6893 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z541 91),Z3642,(R (R (R Z7551 u44 44) u82 82) u108 108),(R u91 Z541 91)⟩,⟨(R u85 Z1177 85),Z4937,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u36 Z1831 36),Z6509,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u56 Z2869 56),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z689,Z3883,(R (R Z7748 u44 44) u108 108),Z689⟩,⟨(R u27 Z1363 27),Z5432,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),Z6657,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3076 u44 44),(R Z7151 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z3282 56),Z7334,(R u1 Z99 1)⟩,⟨Z805,Z4400,Z805,Z805⟩,⟨Z1522,Z6082,Z1522,Z1522⟩,⟨Z2439,Z6820,Z2439,Z2439⟩⟩,⟨⟨Z391,Z3488,Z7455,Z391⟩,⟨Z1013,(R Z4755 u8 8),Z1013,Z1013⟩,⟨Z1642,Z6325,Z1642,Z1642⟩,⟨(R u56 Z2652 56),Z6920,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3743,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z590 u44 44)⟩,⟨(R u56 Z1205 56),Z5090,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1962 37),Z6568,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,(R Z4044 u8 8),(R Z7774 u104 104),Z711⟩,⟨(R u91 Z1387 91),Z5508,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6720,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R (R Z7181 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3314 u120 120),Z7360,(R u36 Z150 36)⟩,⟨Z822,Z4488,Z822,Z822⟩,⟨Z1540,(R (R Z6142 u44 44) u108 108),Z1540,Z1540⟩,⟨(R (R Z2482 u104 104) u108 108),Z6844,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z3550,Z7482,(R u65 Z441 65)⟩,⟨(R u85 Z1073 85),(R Z4786 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1658,(R (R (R Z6376 u44 44) u82 82) u108 108),Z1658,Z1658⟩,⟨(R Z2697 u100 100),Z6944,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z639,Z3783,Z7688,Z639⟩,⟨Z1241,Z5141,Z1241,Z1241⟩,⟨Z2064,Z6597,Z2064,Z2064⟩,⟨(R u121 Z2945 121),(R (R Z7075 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z729,Z4132,(R (R (R Z7802 u44 44) u104 104) u108 108),Z729⟩,⟨(R u27 Z1404 27),Z5930,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,(R Z6740 u104 104),Z2345,Z2345⟩,⟨Z3188,Z7229,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3239,(R (R Z7258 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z761,Z4244,Z7833,Z761⟩,⟨(R u85 Z1481 85),(R Z5997 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2382,(R Z6771 u104 104),Z2382,Z2382⟩⟩,⟨⟨(R Z272 u38 38),Z3384,Z7388,(R Z272 u38 38)⟩,⟨Z905,Z4624,Z905,Z905⟩,⟨(R u91 Z1580 91),Z6233,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2570,(R (R Z6868 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨Z506,Z3613,(R (R (R Z7532 u44 44) u82 82) u108 108),Z506⟩,⟨(R u118 Z1137 118),(R Z4838 u8 8),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1812 u100 100),(R (R Z6468 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2821,Z6992,Z2821,Z2821⟩⟩,⟨⟨Z677,Z3862,(R (R Z7734 u44 44) u108 108),Z677⟩,⟨Z1325,Z5345,Z1325,Z1325⟩,⟨Z2160,(R (R Z6630 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u121 Z2982 121),Z7133,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3269 56),Z7283,(R u1 Z44 1)⟩,⟨Z781,Z4328,Z781,Z781⟩,⟨Z1509,Z6034,Z1509,Z1509⟩,⟨Z2420,Z6792,Z2420,Z2420⟩⟩,⟨⟨(R Z347 u69 69),Z3437,Z7438,(R Z347 u69 69)⟩,⟨(R u91 Z982 91),Z4704,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,Z6285,Z1621,Z1621⟩,⟨Z2627,Z6901,Z2627,Z2627⟩⟩,⟨⟨(R u91 Z550 91),Z3663,Z7643,(R u91 Z550 91)⟩,⟨Z1183,Z4965,Z1183,Z1183⟩,⟨(R u37 Z1879 37),Z6520,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2879 56),(R Z7014 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z699,(R Z3988 u8 8),(R (R Z7753 u44 44) u108 108),Z699⟩,⟨(R u27 Z1369 27),Z5441,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2214,Z6673,Z2214,Z2214⟩,⟨Z3100,(R (R Z7156 u44 44) u108 108),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3293,Z7341,(R u1 Z104 1)⟩,⟨Z810,Z4424,Z810,Z810⟩,⟨Z1526,Z6112,Z1526,Z1526⟩,⟨Z2449,Z6825,Z2449,Z2449⟩⟩,⟨⟨(R Z402 u104 104),Z3495,(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z402 u104 104)⟩,⟨Z1025,(R Z4761 u8 8),Z1025,Z1025⟩,⟨Z1646,(R Z6353 u82 82),Z1646,Z1646⟩,⟨(R u56 (R u36 Z2659 36) 56),(R (R Z6925 u44 44) u108 108),(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩⟩,⟨⟨Z602,Z3749,(R Z7665 u104 104),Z602⟩,⟨(R u56 Z1214 56),Z5097,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1972 37),(R (R Z6573 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),Z7049,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z715,Z4064,(R (R Z7780 u44 44) u108 108),Z715⟩,⟨(R u91 Z1392 91),Z5637,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R (R Z6724 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z7192,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z179,Z3319,Z7364,Z179⟩,⟨Z826,Z4512,Z826,Z826⟩,⟨Z1544,Z6170,Z1544,Z1544⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6849 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z459,Z3568,(R Z7502 u82 82),Z459⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z4797 u8 8),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6386 u82 82),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2714 37),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z644,Z3803,Z7695,Z644⟩,⟨(R Z1251 u120 120),Z5162,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2096 121),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),(R Z7085 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z734,Z4148,(R Z7807 u104 104),Z734⟩,⟨(R u91 Z1424 91),Z5961,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),Z6746,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u118 Z3195 118),Z7234,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3200,Z7242,(R u1 Z9 1)⟩,⟨Z744,Z4172,(R Z7814 u104 104),Z744⟩,⟨(R u91 Z1429 91),(R Z5973 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,Z6753,Z2362,Z2362⟩⟩,⟨⟨(R Z190 u100 100),Z3351,(R Z7372 u104 104),(R Z190 u100 100)⟩,⟨(R u1 Z833 1),Z4536,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z6198,Z1549,Z1549⟩,⟨(R u121 Z2523 121),Z6855,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z480,Z3575,(R Z7510 u82 82),Z480⟩,⟨Z1107,(R Z4810 u8 8),Z1107,Z1107⟩,⟨Z1712,Z6453,Z1712,Z1712⟩,⟨(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R Z6974 u104 104),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3830,(R (R (R Z7705 u44 44) u104 104) u108 108),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5209,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z6610 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3247,(R Z7266 u104 104),(R u65 Z33 65)⟩,⟨Z768,Z4268,Z768,Z768⟩,⟨(R u85 Z1493 85),(R (R Z6003 u44 44) u108 108),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2403,(R Z6779 u82 82),Z2403,Z2403⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3403,(R (R (R Z7404 u44 44) u82 82) u108 108),(R (R Z297 u69 69) u102 102)⟩,⟨Z936,Z4652,Z936,Z936⟩,⟨(R u91 Z1591 91),Z6258,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u82 82),Z6876,(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨Z511,Z3620,(R (R Z7541 u82 82) u104 104),Z511⟩,⟨Z1167,(R Z4857 u8 8),Z1167,Z1167⟩,⟨(R u36 Z1819 36),Z6494,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2856 u117 117) u120 120),Z6999,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z682,Z3873,Z7740,Z682⟩,⟨Z1352,Z5401,Z1352,Z1352⟩,⟨(R Z2165 u108 108),(R (R Z6638 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7140,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3274,(R (R Z7300 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z790,Z4360,Z790,Z790⟩,⟨Z1514,Z6062,Z1514,Z1514⟩,⟨Z2431,(R (R Z6798 u82 82) u104 104),Z2431,Z2431⟩⟩,⟨⟨Z380,Z3446,(R (R Z7446 u44 44) u108 108),Z380⟩,⟨Z1000,(R Z4735 u8 8),Z1000,Z1000⟩,⟨Z1630,Z6312,Z1630,Z1630⟩,⟨Z2642,Z6907,Z2642,Z2642⟩⟩,⟨⟨Z565,Z3708,Z7648,Z565⟩,⟨(R u85 Z1189 85),Z5066,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1895 101),(R Z6540 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2916 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z704,(R Z4008 u8 8),Z7762,Z704⟩,⟨(R u91 Z1379 91),Z5457,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z6693,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7168,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3302,Z7351,(R u65 Z125 65)⟩,⟨Z815,Z4448,Z815,Z815⟩,⟨Z1532,Z6126,Z1532,Z1532⟩,⟨(R Z2458 u44 44),Z6834,(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z3510,(R (R Z7468 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R Z1036 u82 82),(R Z4771 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1651,(R Z6364 u82 82),Z1651,Z1651⟩,⟨Z2675,Z6935,Z2675,Z2675⟩⟩,⟨⟨(R Z613 u108 108),Z3757,(R (R Z7672 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z6582,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),Z7064,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z720,Z4088,Z7787,Z720⟩,⟨(R u27 Z1397 27),Z5751,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z6731,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3180 u54 54),(R Z7203 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u118 Z3204 118),(R Z7249 u104 104),(R u1 Z16 1)⟩,⟨Z753,Z4196,(R (R Z7822 u44 44) u108 108),Z753⟩,⟨Z1450,Z5982,Z1450,Z1450⟩,⟨Z2371,Z6758,Z2371,Z2371⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3372,(R (R Z7377 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z885,Z4592,Z885,Z885⟩,⟨(R u27 Z1558 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2557,(R Z6859 u104 104),Z2557,Z2557⟩⟩,⟨⟨Z485,Z3591,(R Z7522 u82 82),Z485⟩,⟨(R u85 Z1124 85),(R Z4827 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6457,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u56 Z2808 56),Z6980,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3840,(R (R Z7716 u44 44) u108 108),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5221,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,(R Z6614 u104 104),Z2135,Z2135⟩,⟨(R u121 Z2975 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3259,(R Z7271 u104 104),(R u1 Z37 1)⟩,⟨Z773,Z4292,Z773,Z773⟩,⟨Z1502,Z6013,Z1502,Z1502⟩,⟨Z2407,Z6784,Z2407,Z2407⟩⟩,⟨⟨(R Z322 u8 8),Z3417,(R (R Z7427 u44 44) u108 108),(R Z322 u8 8)⟩,⟨Z959,Z4669,Z959,Z959⟩,⟨(R u91 Z1598 91),(R (R Z6265 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2615,Z6883,Z2615,Z2615⟩⟩,⟨⟨(R u27 Z524 27),Z3637,(R (R (R Z7547 u44 44) u82 82) u108 108),(R u27 Z524 27)⟩,⟨(R Z1172 u21 21),Z4908,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u36 Z1825 36),(R (R Z6506 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u56 Z2866 56),Z7003,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z686,Z3879,(R Z7744 u104 104),Z686⟩,⟨(R Z1357 u82 82),Z5417,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2169 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R Z3073 u44 44),(R Z7147 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z3278 56),(R (R (R Z7313 u44 44) u82 82) u108 108),Z88⟩,⟨(R Z802 u8 8),Z4380,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1518,(R (R Z6074 u44 44) u108 108),Z1518,Z1518⟩,⟨Z2435,(R Z6804 u82 82),Z2435,Z2435⟩⟩,⟨⟨Z385,Z3470,Z7451,Z385⟩,⟨Z1005,(R Z4752 u8 8),Z1005,Z1005⟩,⟨Z1636,(R Z6318 u104 104),Z1636,Z1636⟩,⟨Z2647,Z6912,Z2647,Z2647⟩⟩,⟨⟨Z582,Z3719,Z7655,Z582⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨(R u37 Z1959 37),Z6556,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2924 57),Z7025,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z708,(R Z4028 u8 8),(R (R (R Z7769 u44 44) u104 104) u108 108),Z708⟩,⟨(R u91 Z1383 91),Z5487,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6713,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7178,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3311 u120 120),Z7356,(R u65 Z130 65)⟩,⟨Z819,Z4468,Z819,Z819⟩,⟨Z1537,(R Z6139 u104 104),Z1537,Z1537⟩,⟨Z2465,(R (R Z6841 u44 44) u108 108),Z2465,Z2465⟩⟩,⟨⟨Z429,Z3539,(R (R Z7473 u44 44) u108 108),Z429⟩,⟨(R Z1041 u82 82),(R Z4782 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1655,(R (R Z6370 u82 82) u104 104),Z1655,Z1655⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6939 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R Z617 u108 108),Z3774,Z7678,(R Z617 u108 108)⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨(R Z2009 u104 104),Z6593,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2942 121),Z7071,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4116,(R (R (R Z7798 u44 44) u104 104) u108 108),Z724⟩,⟨(R u27 Z1401 27),(R Z5898 u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,Z6737,Z2335,Z2335⟩,⟨(R Z3184 u54 54),(R (R (R Z7208 u44 44) u82 82) u108 108),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,Z7255,(R u65 Z21 65)⟩,⟨Z758,Z4224,(R (R Z7828 u44 44) u108 108),Z758⟩,⟨(R Z1473 u21 21),Z5992,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2379 u102 102),Z6768,(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3378,(R (R Z7382 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z898,Z4612,Z898,Z898⟩,⟨(R u27 Z1566 27),Z6218,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u54 54),(R (R Z6864 u44 44) u108 108),(R Z2564 u54 54),(R Z2564 u54 54)⟩⟩,⟨⟨Z500,Z3602,(R Z7529 u82 82),Z500⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z4833 u8 8),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1765,(R (R Z6465 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u56 Z2815 56),Z6986,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z674,Z3859,Z7723,Z674⟩,⟨Z1318,Z5314,Z1318,Z1318⟩,⟨Z2148,(R Z6624 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2979 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3264,(R (R Z7276 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z777,Z4316,Z777,Z777⟩,⟨Z1506,Z6022,Z1506,Z1506⟩,⟨Z2414,Z6788,Z2414,Z2414⟩⟩,⟨⟨Z332,Z3432,Z7432,Z332⟩,⟨(R u91 Z973 91),Z4688,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1617,Z6274,Z1617,Z1617⟩,⟨Z2621,(R (R Z6894 u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z544 91),Z3652,(R Z7557 u82 82),(R u91 Z544 91)⟩,⟨(R u85 Z1178 85),Z4943,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u36 Z1834 36),Z6514,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u56 Z2876 56),(R Z7010 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z690,(R Z3976 u8 8),(R (R Z7749 u44 44) u108 108),Z690⟩,⟨(R u27 Z1364 27),Z5434,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2194 u44 44),Z6659,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3089,(R (R Z7152 u44 44) u108 108),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3283,(R Z7335 u104 104),(R u1 Z100 1)⟩,⟨Z806,Z4412,Z806,Z806⟩,⟨Z1523,Z6086,Z1523,Z1523⟩,⟨Z2443,(R Z6821 u104 104),Z2443,Z2443⟩⟩,⟨⟨Z393,Z3489,Z7456,Z393⟩,⟨Z1014,(R Z4756 u8 8),Z1014,Z1014⟩,⟨Z1643,Z6336,Z1643,Z1643⟩,⟨(R u56 (R u36 Z2653 36) 56),Z6921,(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩⟩,⟨⟨Z592,Z3745,(R Z7661 u104 104),Z592⟩,⟨Z1206,Z5091,Z1206,Z1206⟩,⟨(R u37 Z1969 37),(R Z6570 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z7044,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,(R Z4048 u8 8),(R (R Z7776 u44 44) u108 108),Z712⟩,⟨(R u91 Z1388 91),Z5571,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z6721,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3144 121),Z7182,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3315 u120 120),Z7361,(R u36 Z161 36)⟩,⟨Z823,Z4492,Z823,Z823⟩,⟨Z1541,(R (R Z6144 u44 44) u108 108),Z1541,Z1541⟩,⟨(R (R Z2483 u104 104) u108 108),Z6846,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z443 65),Z3563,Z7484,(R u65 Z443 65)⟩,⟨(R u85 Z1079 85),(R Z4788 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6377 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6947 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z640,Z3784,(R (R Z7690 u44 44) u108 108),Z640⟩,⟨Z1244,Z5142,Z1244,Z1244⟩,⟨(R u57 Z2067 57),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨Z731,Z4136,(R Z7803 u104 104),Z731⟩,⟨(R u91 Z1421 91),Z5954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,(R (R Z6741 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u118 Z3192 118),(R Z7230 u104 104),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3240,Z7259,(R u65 Z26 65)⟩,⟨Z763,Z4248,Z7838,Z763⟩,⟨(R u85 Z1482 85),(R Z5998 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2388,(R (R Z6772 u44 44) u108 108),Z2388,Z2388⟩⟩,⟨⟨Z285,Z3385,Z7393,Z285⟩,⟨Z906,Z4628,Z906,Z906⟩,⟨(R u91 Z1584 91),(R Z6237 u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u118 Z2573 118),Z6869,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z507,Z3614,(R Z7534 u82 82),Z507⟩,⟨(R u118 Z1141 118),(R Z4844 u8 8),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1813 u100 100),Z6469,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2850,(R Z6993 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z678,Z3863,Z7735,Z678⟩,⟨Z1329,Z5352,Z1329,Z1329⟩,⟨Z2161,(R (R Z6631 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7135,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3270,Z7288,(R u1 Z45 1)⟩,⟨Z783,Z4336,Z783,Z783⟩,⟨Z1510,Z6035,Z1510,Z1510⟩,⟨Z2421,(R Z6794 u82 82),Z2421,Z2421⟩⟩,⟨⟨(R Z348 u69 69),Z3439,Z7440,(R Z348 u69 69)⟩,⟨Z985,Z4724,Z985,Z985⟩,⟨Z1622,Z6289,Z1622,Z1622⟩,⟨Z2630,Z6902,Z2630,Z2630⟩⟩,⟨⟨(R u91 Z554 91),Z3665,(R Z7644 u104 104),(R u91 Z554 91)⟩,⟨Z1184,Z5005,Z1184,Z1184⟩,⟨(R u37 Z1881 37),Z6525,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 (R Z2880 u54 54) 56),(R Z7015 u104 104),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨Z700,(R Z3992 u8 8),Z7755,Z700⟩,⟨(R u27 Z1372 27),Z5442,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2217 u108 108),Z6674,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7157 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3294,Z7343,(R u65 Z115 65)⟩,⟨Z811,Z4428,Z811,Z811⟩,⟨Z1528,(R Z6113 u82 82),Z1528,Z1528⟩,⟨Z2450,Z6827,Z2450,Z2450⟩⟩,⟨⟨(R Z403 u104 104),Z3496,(R Z7462 u104 104),(R Z403 u104 104)⟩,⟨Z1032,(R Z4766 u8 8),Z1032,Z1032⟩,⟨Z1647,(R Z6354 u82 82),Z1647,Z1647⟩,⟨(R u56 Z2660 56),Z6926,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z603,Z3750,(R (R Z7667 u44 44) u108 108),Z603⟩,⟨(R u56 Z1216 56),Z5099,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1973 37),(R (R Z6574 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),Z7056,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z716,Z4068,(R (R Z7781 u44 44) u108 108),Z716⟩,⟨(R u91 Z1393 91),Z5692,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6725,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3168,Z7193,Z3168,Z3168⟩⟩⟩,⟨⟨⟨Z181,Z3321,Z7365,Z181⟩,⟨Z827,Z4520,Z827,Z827⟩,⟨Z1545,(R Z6178 u82 82),Z1545,Z1545⟩,⟨Z2488,Z6850,Z2488,Z2488⟩⟩,⟨⟨Z471,Z3569,(R Z7503 u82 82),Z471⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z4800 u8 8),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6393 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z6955 u82 82),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨Z647,Z3823,(R (R Z7698 u44 44) u108 108),Z647⟩,⟨(R Z1252 u120 120),Z5165,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u121 Z2100 121),(R Z6605 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),(R (R Z7087 u82 82) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z735,Z4156,(R Z7808 u104 104),Z735⟩,⟨(R u91 Z1425 91),Z5962,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),Z6747,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,Z7236,Z3196,Z3196⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37655 ok37655)
