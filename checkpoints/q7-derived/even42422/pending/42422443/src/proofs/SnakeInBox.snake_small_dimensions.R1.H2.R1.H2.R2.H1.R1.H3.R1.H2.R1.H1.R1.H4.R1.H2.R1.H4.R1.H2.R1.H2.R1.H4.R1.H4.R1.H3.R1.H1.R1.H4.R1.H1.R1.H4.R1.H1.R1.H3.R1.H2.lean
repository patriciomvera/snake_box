import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1071984268622545000) (lf 57349)) (node (lf 7315234859) (lf 1080971125838446656) (lf 7315234859) (lf 7315234859)) (node (lf 12544308438262509879364) (lf 9298167921729048674362) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846282987) (lf 8560172037099036901396) (lf 16846282987) (lf 16846282987))) (node (node (lf 113261375897743) (lf 3293515) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515671) (lf 7379562404179991855128) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 1062947928685772826) (lf 16846135515) (lf 16846135515)) (node (lf 132507192107241) (lf 8781541976481743814682) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 7379472340983537303592) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 1062977067421630568) (lf 123710025212065) (lf 123710025212065)) (node (lf 2039929) (lf 1071977668331552860) (lf 2039929) (lf 2039929))) (node (node (lf 2886000675) (lf 963877533915988008) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 9372026945722454507560) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 999906878946000964) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9445881521099733975230) (lf 1153042459476590634) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335431) (lf 3359007) (lf 8781695136252470034526) (lf 1335431)) (node (lf 130854635823270) (lf 1035944475614822484) (lf 130854635823270) (lf 130854635823270)) (node (lf 9003002017000365523092) (lf 9372062987713613070400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104396091627) (lf 8191345242015231868948) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543145) (lf 9371657643955939688476) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726917660) (lf 130853897502830) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 958547) (lf 8707908122574102265882) (lf 958547) (lf 958547))) (node (node (lf 51129237069845) (lf 878307490654584856) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 9297942731852075089960) (lf 12819226783) (lf 12819226783)) (node (lf 141302345375905) (lf 1044916486940721172) (lf 141302345375905) (lf 141302345375905)) (node (lf 8389615707) (lf 1062939679261016100) (lf 8389615707) (lf 8389615707))) (node (node (lf 99517413499043) (lf 1080971124496269356) (lf 99517413499043) (lf 99517413499043)) (node (lf 876623) (lf 8265006130714777223212) (lf 876623) (lf 876623)) (node (lf 57731273498665) (lf 130855843512430) (lf 57731273498665) (lf 57731273498665)) (node (lf 70926889590849) (lf 1044949475913433156) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 925741) (lf 1135030264486920288) (lf 925741) (lf 925741)) (node (lf 14430150809) (lf 9372063005305799114848) (lf 14430150809) (lf 14430150809)) (node (lf 69826572574767) (lf 882793498230161434) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 127555362160682) (lf 69825498701911) (lf 69825498701911)) (node (lf 1859763) (lf 108862389141546) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615255) (lf 900827138327379996) (lf 88521357615255) (lf 88521357615255)) (node (lf 581699) (lf 9297996775047603634216) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 90170692059172) (lf 59930162274341) (lf 59930162274341)) (node (lf 8389566573) (lf 8560280132286187012132) (lf 8389566573) (lf 8389566573))) (node (node (lf 6912598055) (lf 1135014320159031342) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 9372062976718496792620) (lf 1695823) (lf 1695823)) (node (lf 132506789404901) (lf 1153052356021059694) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304358904033) (lf 8781713136357328388164) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 598057) (lf 3326269) (lf 598057) (lf 598057)) (node (lf 134702591025301) (lf 1144050657881211000) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711753881) (lf 12013649962) (lf 16711753881) (lf 16711753881)) (node (lf 8855513644349823500462) (lf 891797393312661530) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 3342703) (lf 14429642899) (lf 14429642899)) (node (lf 8389091373) (lf 9371954881531346681884) (lf 8389091373) (lf 8389091373)) (node (lf 9371954918371161194702) (lf 1071965574978715718) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16712114357) (lf 114362498154566) (lf 16712114357) (lf 16712114357))) (node (node (lf 8191210140077751713934) (lf 963877533244899358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 9298059825442386935848) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 999889286759956516) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023726687) (lf 114362497417258) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128104447402149) (lf 900827140340645946) (lf 128104447402149) (lf 128104447402149)) (node (lf 1080987069898670280) (lf 8264979113515059462196) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789159081) (lf 738671705568083988) (lf 132506789159081) (lf 132506789159081)) (node (lf 9482770506746634698944) (lf 8707908146763358076998) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 155655) (lf 3162391) (lf 1153052360450244718) (lf 155655)) (node (lf 368677) (lf 954873085252239432) (lf 368677) (lf 368677)) (node (lf 12544308438262509764628) (lf 9371846814931498893376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68726792478765) (lf 8117459186528457113620) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 1466519) (lf 9298059816646293913624) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 13959954483) (lf 14967070875) (lf 14967070875)) (node (lf 132507192074449) (lf 1044949473094860826) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590957988797898440714) (lf 3383707) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228341791) (lf 8855211866882985787432) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490641) (lf 1112519965682810988) (lf 141302345490641) (lf 141302345490641)) (node (lf 13872496543863466164280) (lf 1071978767843180638) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15235080355) (lf 1080971124227833896) (lf 15235080355) (lf 15235080355)) (node (lf 15638012103) (lf 6641611587432091074604) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1153029266276876356) (lf 128108608413863) (lf 128108608413863)) (node (lf 70927023841401) (lf 1062977062656868394) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597603) (lf 3227941) (lf 9445804944504986124382) (lf 1597603)) (node (lf 1071961176664227982) (lf 1144030866671910996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 9371954905720602493000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104396091621) (lf 9445723839029763080212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 7084306414808068325404) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 98417296883748) (lf 121510733455517) (lf 121510733455517)) (node (lf 111830139851395718072385586) (lf 9445795899922336022554) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805813403) (lf 1008913529116033048) (lf 10805813403) (lf 10805813403)) (node (lf 532537) (lf 7379508369780556333096) (lf 532537) (lf 532537)) (node (lf 15772459235) (lf 87971266150426) (lf 15772459235) (lf 15772459235)) (node (lf 16980599003) (lf 8560172045895129923620) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229469349) (lf 878300895061114926) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 9371810775139363586092) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 1062970467868835932) (lf 66527500754985) (lf 66527500754985)) (node (lf 70926621089889) (lf 8191345268403510935620) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 925761) (lf 1117018065000661092) (lf 925761) (lf 925761)) (node (lf 16711868617) (lf 9150666049822886068324) (lf 16711868617) (lf 16711868617)) (node (lf 110621361578709332567638062) (lf 999887088542007322) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957683957892) (lf 3178861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 67623924883483) (lf 9371783744745506291740) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825364451415) (lf 114362363183155) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389599349) (lf 127554087092266) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 1026927927893983260) (lf 88521357582479) (lf 88521357582479)) (node (lf 1859779) (lf 7896071247040891846696) (lf 1859779) (lf 1859779)) (node (lf 107598678058756990325784612) (lf 13959954574) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 139105067180253) (lf 9445732855025110859812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 14027448519) (lf 8855301942174068244526) (lf 14027448519) (lf 14027448519)) (node (lf 132506789404873) (lf 8559982885914686996500) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224751841) (lf 999913479773864006) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 352267) (lf 3195205) (lf 352267) (lf 352267)) (node (lf 1098979476296319124) (lf 7084306412609045069848) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867118911640) (lf 16577593486) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1974385) (lf 1062934181702877210) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140533) (lf 9372062967922403770396) (lf 8389140533) (lf 8389140533)) (node (lf 9371954918370892693662) (lf 120960238674012) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16443547861) (lf 1062958374448889926) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910169) (lf 1080971123556745246) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 8412724196293774934056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 1153011674090831908) (lf 134705543946405) (lf 134705543946405)) (node (lf 115457138711704186634616894) (lf 1062958370958917674) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127554691580068) (lf 1026927929907249210) (lf 127554691580068) (lf 127554691580068)) (node (lf 131956429430984) (lf 8855301945472603127860) (lf 131956429430984) (lf 131956429430984)) (node (lf 8855486620552901755048) (lf 8560027921910960783380) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227907) (lf 9445795924111591833670) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3490073) (lf 9445732885811436437596) (lf 548883)) (node (lf 15906218149) (lf 1035937878545055816) (lf 15906218149) (lf 15906218149)) (node (lf 14832804037) (lf 9150593972437638709312) (lf 14832804037) (lf 14832804037)) (node (lf 68726792429645) (lf 8781541973183208931348) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 1368215) (lf 9371954879332323426328) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 120958292852828) (lf 1810525) (lf 1810525)) (node (lf 141303419347153) (lf 8191345245313766752282) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120407194837147) (lf 107215269134347) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 6641611585233067819048) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 87970863497236) (lf 17248821469) (lf 17248821469)) (node (lf 16712114361) (lf 1153049058694135912) (lf 16712114361) (lf 16712114361))) (node (node (lf 55528357437477) (lf 878297596391964716) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 9150368781461153497132) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1044943974731415622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 70927023808625) (lf 8117459212916736180292) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 385065) (lf 1080981571400237142) (lf 385065) (lf 385065)) (node (lf 14430134471) (lf 9150620998433449492552) (lf 14430134471) (lf 14430134471)) (node (lf 1135039063399416036) (lf 9445732846229017837588) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108525670547) (lf 3391845) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 9150341751067296202780) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 999897534573559844) (lf 139103322218653) (lf 139103322218653)) (node (lf 2007251) (lf 114360216453156) (lf 2007251) (lf 2007251))) (node (node (lf 10805813397) (lf 1116999920173121560) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 9150395800859894513704) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 891797398144729114) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17114816699) (lf 8560181053094384680996) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113757855906) (lf 954870335063883822) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 9298167914032467279916) (lf 1925327) (lf 1925327)) (node (lf 66527500738633) (lf 1062971567380463710) (lf 66527500738633) (lf 66527500738633)) (node (lf 116061638510497148122693696) (lf 9445723865418042146884) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 1117019164512288870) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 9372063014101892137072) (lf 16711950549) (lf 16711950549)) (node (lf 132507192058031) (lf 1153009475872882714) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (node (lf 137451504287898) (lf 9298023790048298139676) (lf 137451504287898) (lf 137451504287898)) (node (lf 123710025195679) (lf 1062957276212330564) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389566565) (lf 891820489096872004) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 1144021518205829148) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 9298023796645367906344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 129753110659180) (lf 128108474425509) (lf 128108474425509)) (node (lf 139104664527069) (lf 891820483057057834) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 1008913530995081268) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 8486403089496225153070) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803301) (lf 882793497827508244) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224555201) (lf 1153035867104739398) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409156) (lf 3162439) (lf 1409156) (lf 1409156)) (node (lf 466983) (lf 9371702677753190219800) (lf 466983) (lf 466983)) (node (lf 8255152219) (lf 130853897355374) (lf 8255152219) (lf 8255152219)) (node (lf 70926084202601) (lf 8191237158922709663770) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (node (lf 8389042221) (lf 8855193846986918133790) (lf 8389042221) (lf 8389042221)) (node (lf 1585337444088922204) (lf 127557308932200) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 991351) (lf 122059750637662) (lf 991351) (lf 991351))) (node (node (lf 123708011454621) (lf 878296496611885096) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 9371954888128416448552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 120955809267754) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358985919) (lf 127557308317738) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 32438747504683) (lf 1135014320964337722) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916691) (lf 9371846808334429126708) (lf 14295916691) (lf 14295916691)) (node (lf 1925227) (lf 114359141744660) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 1062970472298020956) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 8781713149551467921500) (lf 1204357)) (node (lf 7449468967) (lf 1144024269602144328) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 9150666030031676768320) (lf 14295802005) (lf 14295802005)) (node (lf 110016382146554406048989228) (lf 1044949472692207636) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29138736029715) (lf 3195229) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362543157) (lf 9298275989428408090648) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 127555362619496) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153054011731837136) (lf 9445723842328297963546) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 981886983818403986) (lf 878296495538143256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114341567) (lf 8264925063722461151272) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474209) (lf 891794099609845780) (lf 141302345474209) (lf 141302345474209)) (node (lf 16712016057) (lf 882795691481841700) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274414894044227608610) (lf 900827139401121836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 745549) (lf 9297969755648862617644) (lf 745549) (lf 745549)) (node (lf 1908841) (lf 120960238862428) (lf 1908841) (lf 1908841)) (node (lf 70927023743041) (lf 8781541999571487998020) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 925743) (lf 1026943873429831776) (lf 925743) (lf 925743)) (node (lf 9076798001593970114710) (lf 9372062992111659581512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135039063399366828) (lf 8781713109969049321492) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 99516071190661) (lf 3359079) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520860) (lf 107764152565802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056419) (lf 1062939682751217700) (lf 2056419) (lf 2056419))) (node (node (lf 990879889489084564) (lf 878296495806578716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 7822257249148155150376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 59930430971973) (lf 1044919785475604506) (lf 59930430971973) (lf 59930430971973)) (node (lf 2072701) (lf 1044949473765949476) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855876) (lf 1035935128356700206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128657491869890) (lf 9150666019036560490540) (lf 128657491869890) (lf 128657491869890)) (node (lf 66527500509225) (lf 1071984264193359976) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304359002337) (lf 9445732872617296904260) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2751668231) (lf 3178813) (lf 2751668231) (lf 2751668231)) (node (lf 1482805) (lf 1135039055815114763) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 98416626614298) (lf 16711852185) (lf 16711852185)) (node (lf 140203773452463) (lf 8191093043734633545754) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 3244399) (lf 10671562903) (lf 10671562903)) (node (lf 8389140539) (lf 8265105201110486532124) (lf 8389140539) (lf 8389140539)) (node (lf 140202699612375) (lf 114362498310214) (lf 140202699612375) (lf 140202699612375)) (node (lf 7852433461) (lf 1044942876427747396) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 878304192522305566) (lf 122608365592719) (lf 122608365592719)) (node (lf 954873085387358340) (lf 8412616109902717845544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134706081112293) (lf 882795696448110628) (lf 134706081112293) (lf 134706081112293)) (node (lf 1153060609606910172) (lf 1044942872669356074) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 335909) (lf 1116999922052169780) (lf 335909) (lf 335909)) (node (lf 14966972559) (lf 9150611976940543574062) (lf 14966972559) (lf 14966972559)) (node (lf 136904835899561) (lf 1044923084413141012) (lf 136904835899561) (lf 136904835899561)) (node (lf 141303419248833) (lf 9445723866517553774662) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 113811198697607) (lf 3162443) (lf 113811198697607) (lf 113811198697607)) (node (lf 93696104730989123072213014) (lf 9371720692151699734552) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107586587) (lf 98417029365786) (lf 6107586587) (lf 6107586587)) (node (lf 7584194665) (lf 936857584479551514) (lf 7584194665) (lf 7584194665))) (node (node (lf 10805780629) (lf 3449251) (lf 10805780629) (lf 10805780629)) (node (lf 11658900736126495326236) (lf 6420241649148895789096) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 193522637217884) (lf 135805659644014) (lf 193522637217884) (lf 193522637217884)) (node (lf 2040055) (lf 140751448309888) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453079196) (lf 878307491728326696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899528773) (lf 8855473075661373751336) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 140747018862634) (lf 61029942616135) (lf 61029942616135)) (node (lf 140204578693311) (lf 999920069864292394) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 90068884532266470469812234) (lf 963877535526600768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 8265006138411358617658) (lf 1744981) (lf 1744981)) (node (lf 16040960235) (lf 1071938082556952596) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 1062971571809648734) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 1153049061915361384) (lf 90117)) (node (lf 3020251173) (lf 1116999922857476160) (lf 3020251173) (lf 3020251173)) (node (lf 12544200348022960848916) (lf 9298239979323086733370) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1126030764565946594) (lf 8707745989688981749780) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 927837191354310790) (lf 3342667) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2023609) (lf 8265006119719660945432) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 12013797418) (lf 14832853147) (lf 14832853147)) (node (lf 141303419363565) (lf 9445624763136495632410) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85231410240267290920763402) (lf 3219847) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 7895981175048344272936) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 1071984266676387944) (lf 15101321425) (lf 15101321425)) (node (lf 13872528070710259515496) (lf 1153042461624369244) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6644129827) (lf 1008913530189774888) (lf 6644129827) (lf 6644129827)) (node (lf 128106595147973) (lf 9298275998224501112872) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118569510) (lf 1044942875219787844) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 9445881518900173848766) (lf 1044957166320730154) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597575) (lf 3522847) (lf 9445777922907221852254) (lf 1597575)) (node (lf 130853629116558) (lf 1080980471888609364) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 9372081002112122585152) (lf 1761367) (lf 1761367)) (node (lf 132507057873069) (lf 8560280123490093989908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 6346436651858344083484) (lf 4362543129) (lf 4362543129)) (node (lf 105181121517887267174711324) (lf 135805659250798) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1007699) (lf 8781695098869074690074) (lf 1007699) (lf 1007699))) (node (node (lf 6241361947) (lf 900827138058944536) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 9371729708147047514152) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005126304) (lf 1062930885450235924) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8523833403) (lf 936856485638996004) (lf 8523833403) (lf 8523833403))) (node (node (lf 125905692565667) (lf 1116999921515298860) (lf 125905692565667) (lf 125905692565667)) (node (lf 647179) (lf 8855301941074556616748) (lf 647179) (lf 647179)) (node (lf 66528037642343) (lf 140751448162432) (lf 66528037642343) (lf 66528037642343)) (node (lf 70926889525345) (lf 1062963874422947908) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221666949) (lf 3326257) (lf 13221666949) (lf 13221666949)) (node (lf 532521) (lf 1144037463741677664) (lf 532521) (lf 532521)) (node (lf 15101255881) (lf 9372081019704308629600) (lf 15101255881) (lf 15101255881)) (node (lf 69826438291503) (lf 891800697484918810) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959775259) (lf 7084387479601361141788) (lf 3959775259) (lf 3959775259)) (node (lf 53332690001951) (lf 129754385449002) (lf 53332690001951) (lf 53332690001951)) (node (lf 1728691) (lf 13959954474) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 954870333855924252) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 9371783751342576058408) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280644) (lf 10738581546) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8389501021) (lf 8781641061171104284708) (lf 8389501021) (lf 8389501021))) (node (node (lf 11342766243) (lf 1144021519413788718) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 9372080991117006307372) (lf 6375989319) (lf 6375989319)) (node (lf 136904835916005) (lf 6051225691885624573972) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304358904001) (lf 9445795923012080205892) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4899282969) (lf 3350935) (lf 4899282969) (lf 4899282969)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867253227672) (lf 107764153172036) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372026984762365821102) (lf 114359544397850) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671546503) (lf 3441009) (lf 10671546503) (lf 10671546503)) (node (lf 8389091357) (lf 9298239962830412316700) (lf 8389091357) (lf 8389091357)) (node (lf 8265145767599913156766) (lf 1153030368271532102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980549861) (lf 990900780410830918) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357631641) (lf 1008913529518686238) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687899719) (lf 9371846801737359360040) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081079493) (lf 1044925283033743396) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023726655) (lf 990900775847247914) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 128105521160357) (lf 954870335869190202) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329751240) (lf 8855274923874838855732) (lf 123159329751240) (lf 123159329751240)) (node (lf 136904835670185) (lf 7231862348601457147924) (lf 136904835670185) (lf 136904835670185)) (node (lf 9482770504547611443392) (lf 8781695123058330501190) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 286727) (lf 3375385) (lf 8560289170271767347292) (lf 286727)) (node (lf 7315234853) (lf 963880284506996808) (lf 7315234853) (lf 7315234853)) (node (lf 14832804051) (lf 8265096213702441074752) (lf 14832804051) (lf 14832804051)) (node (lf 68727060930661) (lf 8191246162823429537812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 1564839) (lf 9371846792941266337816) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 13960110240) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363537) (lf 1062963871604375578) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 85232590957989897410068490) (lf 3441023) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341883) (lf 9150359772062875484200) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 1153051258992459884) (lf 123710025113761) (lf 123710025113761)) (node (lf 13872528070710259417144) (lf 1153043561135997022) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1017911383462019235) (lf 1116999921246863400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399365) (lf 7379481350381815316524) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 114362498007110) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023841393) (lf 1071984262045827114) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 873787397950718084) (lf 3309861) (lf 9445795942803289505896) (lf 873787397950718084)) (node (lf 3154485289) (lf 1008923977362178134) (lf 3154485289) (lf 3154485289)) (node (lf 12618104419007622332438) (lf 8486529204579442917448) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507057823917) (lf 8560289130689348747284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 7379454319987958022172) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 882803944261713956) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023669) (lf 90170691239972) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682651) (lf 1026927927625547800) (lf 121506840682651) (lf 121506840682651)) (node (lf 1056833) (lf 8264952085320225423400) (lf 1056833) (lf 1056833)) (node (lf 15772475619) (lf 738675010813853722) (lf 15772475619) (lf 15772475619)) (node (lf 16980598971) (lf 8707745998485074772004) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499013) (lf 878304193596047406) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855844362) (lf 8855337969871575646252) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 57731273269289) (lf 1071977667123593308) (lf 57731273269289) (lf 57731273269289)) (node (lf 70926621089857) (lf 8560280149878373056580) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161132335144) (lf 1135032463510175844) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14430052505) (lf 9372081021903331885156) (lf 14430052505) (lf 14430052505)) (node (lf 140203907735787) (lf 1044923084815794202) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309060) (lf 3195245) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104466155454618) (lf 7379562406379015110684) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364418591) (lf 114362364092484) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131109) (lf 129753110380586) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 1080971123422527516) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 120957017636956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304224719085) (lf 8707908128071660404772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745419427) (lf 900827139937992756) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 9298023799943902789678) (lf 14966989007) (lf 14966989007)) (node (lf 132506789404841) (lf 8707556838504631844884) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224751809) (lf 1044949476047650886) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11611119749) (lf 3227973) (lf 11611119749) (lf 11611119749)) (node (lf 9002839869819446395028) (lf 8264898033328603856920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 122057804333150) (lf 1794139) (lf 1794139)) (node (lf 62129856946281) (lf 7305793443383040573466) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (node (lf 4362444829) (lf 9372080982320913285148) (lf 4362444829) (lf 4362444829)) (node (lf 9371950412022486253726) (lf 135804451684444) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443547829) (lf 1071965573703647302) (lf 16443547829) (lf 16443547829))) (node (node (lf 123708011454623) (lf 1116999920575774750) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821732469624815622) (lf 8855446054063609479208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 107761669537834) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 115457138711701987074490430) (lf 1153030364848504874) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1044936279962468516) (lf 1035935129162006586) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839167571) (lf 9150449850652492824628) (lf 5839167571) (lf 5839167571)) (node (lf 9150634525732254580904) (lf 8781388850795878055956) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293443) (lf 9445804931310846591046) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548899) (lf 3522841) (lf 8707908158857985982556) (lf 548899)) (node (lf 15839109284) (lf 1080973874818842696) (lf 15839109284) (lf 15839109284)) (node (lf 16443482325) (lf 9298167925027583557696) (lf 16443482325) (lf 16443482325)) (node (lf 68726792429613) (lf 9445624759837960749076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 9150666008041444212760) (lf 2023591) (lf 2023591)) (node (lf 68725987057755) (lf 135804451291228) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303419314385) (lf 8560280126788628873242) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 837756402579759250) (lf 878287699444989976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575611) (lf 6862972514117985091624) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 738671712278970388) (lf 15101304993) (lf 15101304993)) (node (lf 17249018089) (lf 1071986464424575084) (lf 17249018089) (lf 17249018089))) (node (node (lf 55528894308389) (lf 878300894926897196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747652) (lf 9297942734051098345516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076843046387410583718) (lf 1062958373240930374) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 70927023808609) (lf 8191246189211708604484) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 7583686697) (lf 1117010368419266646) (lf 7583686697) (lf 7583686697)) (node (lf 14967038151) (lf 9371981927318366765128) (lf 14967038151) (lf 14967038151)) (node (lf 1080994218402152620) (lf 8707908119275567382548) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 1062947929356861476) (lf 139103053717661) (lf 139103053717661)) (node (lf 2007219) (lf 990882088713158692) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682645) (lf 1135014318682636312) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922744) (lf 9297969753449839362088) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 114359545217050) (lf 1876069) (lf 1876069)) (node (lf 16846250171) (lf 9445624768634053771300) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 963877534318641198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794243) (lf 9371954890327439704108) (lf 1794243) (lf 1794243)) (node (lf 66527500738601) (lf 1071978766635221086) (lf 66527500738601) (lf 66527500738601)) (node (lf 116061638501487749844697152) (lf 8560289157077627813956) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 1135033563021803622) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 9372081028500401651824) (lf 15101239449) (lf 15101239449)) (node (lf 140203907735759) (lf 7231862351899992031258) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838725143) (lf 3342701) (lf 5838725143) (lf 5838725143)) (node (lf 4362559541) (lf 9371810766343270563868) (lf 4362559541) (lf 4362559541)) (node (lf 140202833862871) (lf 1112518863486812228) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389566549) (lf 114362363936836) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 878294296917508126) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 9371810772940340330536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497681093) (lf 130852622286958) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445872513900345131228) (lf 114362363183146) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503515783) (lf 1026927929504596020) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 9150485876150976970798) (lf 16040714439) (lf 16040714439)) (node (lf 132506789388489) (lf 891800697082265620) (lf 132506789388489) (lf 132506789388489)) (node (lf 141303956250849) (lf 8191345269503022563398) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409180) (lf 3211591) (lf 1409180) (lf 1409180)) (node (lf 466967) (lf 7084324427007554584600) (lf 466967) (lf 466967)) (node (lf 6241869851) (lf 140749502005376) (lf 6241869851) (lf 6241869851)) (node (lf 7584211049) (lf 8560172040397571784730) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268893333) (lf 3375481) (lf 10268893333) (lf 10268893333)) (node (lf 8389042205) (lf 9297915704756752678942) (lf 8389042205) (lf 8389042205)) (node (lf 193520556818524) (lf 129756332187756) (lf 193520556818524) (lf 193520556818524)) (node (lf 1040503) (lf 127557308776552) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454617) (lf 878297596123529256) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489704943750) (lf 8486529186987256873000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 127552879132714) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358887647) (lf 129756331606058) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 90067113590792198824411146) (lf 1144021520219095098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698602707) (lf 9298167918430513791028) (lf 14698602707) (lf 14698602707)) (node (lf 7449976939) (lf 999880487445282836) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1071977671552778332) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 9445795936206219739228) (lf 1335429)) (node (lf 131403384938639) (lf 963886881576763476) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416725) (lf 9298239982621621616704) (lf 16443416725) (lf 16443416725)) (node (lf 110016824881924623630434348) (lf 1062963871201722388) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639465) (lf 9372080980121890029592) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715726983244) (lf 135805256597608) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153054011731804368) (lf 8560289133987883630618) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 981886983952621714) (lf 878297595049787416) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 8486285992607378423848) (lf 12819325103) (lf 12819325103)) (node (lf 17248821457) (lf 114359142563860) (lf 17248821457) (lf 17248821457)) (node (lf 9445854497302812360888) (lf 114360215486500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274378863047984037892) (lf 963877534184423468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876621) (lf 7084387488397454164012) (lf 876621) (lf 876621)) (node (lf 62129454243941) (lf 122059750490206) (lf 62129454243941) (lf 62129454243941)) (node (lf 70927023611969) (lf 9445624786226239815748) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1220741) (lf 3178801) (lf 1220741) (lf 1220741)) (node (lf 4362444841) (lf 1035951072684589152) (lf 4362444841) (lf 4362444841)) (node (lf 15101255893) (lf 9372081006510169096264) (lf 15101255893) (lf 15101255893)) (node (lf 1957999) (lf 9445795896623801139220) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 13960110122) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056403) (lf 1071946882005975076) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 783712101566103580) (lf 1302559) (lf 1302559)) (node (lf 140750441873568) (lf 8264979106917989695528) (lf 140750441873568) (lf 140750441873568)) (node (lf 59930430971941) (lf 1062934183985119258) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889492573) (lf 1071971071530221604) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1368103) (lf 1080959575597277230) (lf 1368103) (lf 1368103)) (node (lf 6241755205) (lf 9298239971626505338924) (lf 6241755205) (lf 6241755205)) (node (lf 108807456308923179341512744) (lf 1153049057486176360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002305) (lf 8707908145663846449220) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 335877) (lf 3244349) (lf 335877) (lf 335877)) (node (lf 3557072917) (lf 1135039060579942512) (lf 3557072917) (lf 3557072917)) (node (lf 16711950537) (lf 12013797518) (lf 16711950537) (lf 16711950537)) (node (lf 140203773255855) (lf 8560027925209495666714) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893319) (lf 3260783) (lf 10268893319) (lf 10268893319)) (node (lf 3959857197) (lf 9371909845535072895004) (lf 3959857197) (lf 3959857197)) (node (lf 122610245099679) (lf 135803646296134) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980582645) (lf 1062957274937262148) (lf 16980582645) (lf 16980582645))) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026930679425286276) (lf 8486403086197690269736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 891802895702868004) (lf 130307766132933) (lf 130307766132933)) (node (lf 1139548161054703836) (lf 1062957271447273514) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046766629) (lf 1135014320561684532) (lf 7046766629) (lf 7046766629)) (node (lf 16040714383) (lf 9150620984139798331438) (lf 16040714383) (lf 16040714383)) (node (lf 128108474212521) (lf 1062937482922655764) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482770506747171700960) (lf 8560289158177139441734) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 95668115988614) (lf 3195211) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515699) (lf 8264952076524132401176) (lf 1515699) (lf 1515699)) (node (lf 8255135771) (lf 135800424710170) (lf 8255135771) (lf 8255135771)) (node (lf 8657969261) (lf 8117459189826991996954) (lf 8657969261) (lf 8657969261))) (node (node (lf 12416393365) (lf 3473785) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126092673052) (lf 6641602578033813061672) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101321437) (lf 140751448465536) (lf 15101321437) (lf 15101321437)) (node (lf 2089207) (lf 999920074293493852) (lf 2089207) (lf 2089207))) (node (node (lf 1008911880453079192) (lf 900812289282998283) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7047028807) (lf 9150620980841263448104) (lf 7047028807) (lf 7047028807)) (node (lf 61029808365639) (lf 891820487888912452) (lf 61029808365639) (lf 61029808365639)) (node (lf 140203773386943) (lf 1044956066809085994) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 9298023806540972556346) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906726115) (lf 7305793440084505690132) (lf 15906726115) (lf 15906726115)) (node (lf 3227913) (lf 1071978771064406110) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 1071986467645800556) (lf 286725)) (node (lf 59926403964965) (lf 1135014321366990912) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879316) (lf 9150485886046581620800) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1941613) (lf 9445615752638705991700) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 9298023787849274884120) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 107764153319492) (lf 14967070931) (lf 14967070931)) (node (lf 132507192107217) (lf 990906277566316570) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85232590831888008332066826) (lf 3416479) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358271) (lf 8264916056523206393896) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 1153049059969204328) (lf 17248821471) (lf 17248821471)) (node (lf 113643749955258445950943288) (lf 1044957170078908510) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 9372062974519473537064) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777123) (lf 1062957273729302596) (lf 131407277777123) (lf 131407277777123)) (node (lf 9408965512754617893054) (lf 1062971565098647594) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8781713150650979549278) (lf 1335443)) (node (lf 130854635823246) (lf 1117009268907638868) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641470535) (lf 9371900862525073948744) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104127639781) (lf 8707854076080038838292) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 6641584557038233780252) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715324264476) (lf 140749502152832) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1007667) (lf 9445777885523826507802) (lf 1007667) (lf 1007667))) (node (node (lf 6241361941) (lf 954870333587488792) (lf 6241361941) (lf 6241361941)) (node (lf 17114325151) (lf 6862999535715749363752) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1071938084704993300) (lf 6913040483) (lf 6913040483)) (node (lf 17114833147) (lf 8117450188125295378468) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413531813) (lf 1135014320024813612) (lf 99517413531813) (lf 99517413531813)) (node (lf 745539) (lf 9150449846254446313516) (lf 745539) (lf 745539)) (node (lf 62129454243881) (lf 999920073085534300) (lf 62129454243881) (lf 62129454243881)) (node (lf 70926889525313) (lf 1071971073677705284) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 7583834153) (lf 1035953271707844708) (lf 7583834153) (lf 7583834153)) (node (lf 16711950551) (lf 8855473108646722584676) (lf 16711950551) (lf 16711950551)) (node (lf 110621361578709332567834702) (lf 114359947968538) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8254873643) (lf 8855274910680699322396) (lf 8254873643) (lf 8254873643)) (node (lf 53332689936415) (lf 140749501890602) (lf 53332689936415) (lf 53332689936415)) (node (lf 9224480056518695862450) (lf 120957017227306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282395) (lf 963877533110681628) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 7379562412976084877352) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304280612) (lf 107762878103620) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224768237) (lf 8560289139485441769508) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745435815) (lf 837768491234181172) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 7084360467899201519662) (lf 7449731143) (lf 7449731143)) (node (lf 128108608659625) (lf 7305604288900155785236) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304358772929) (lf 9445804930211334963268) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740205152083657146372) (lf 3547567) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 828761849185206420) (lf 6346436649659320827928) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117010369560772760) (lf 108863664799814) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372026984762097385646) (lf 990876586591207450) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (node (lf 4362510381) (lf 9372026939125384740892) (lf 4362510381) (lf 4362510381)) (node (lf 9371954918371161194654) (lf 120960238452787) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549845) (lf 999907979665588294) (lf 16980549845) (lf 16980549845))) (node (node (lf 106113677910173) (lf 1026927928028200990) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687948871) (lf 8855392010868080934952) (lf 56630687948871) (lf 56630687948871)) (node (lf 134706081079461) (lf 1062939681543258148) (lf 134706081079461) (lf 134706081079461)) (node (lf 115457138711704186634747998) (lf 999907975236206634) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 101166412513444) (lf 963877535123947578) (lf 101166412513444) (lf 101166412513444)) (node (lf 131955422773448) (lf 7379562419573154644020) (lf 131955422773448) (lf 131955422773448)) (node (lf 9150666052579048063176) (lf 936838892378947604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 9482761497348356702400) (lf 9445777909713082318918) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 286731) (lf 3408153) (lf 8707863122861712195676) (lf 286731)) (node (lf 892973) (lf 1008916280780783688) (lf 892973) (lf 892973)) (node (lf 14295916741) (lf 9298122889031309770816) (lf 14295916741) (lf 14295916741)) (node (lf 62129722662957) (lf 8560181044298291658772) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 13959954551) (lf 16846119067) (lf 16846119067)) (node (lf 141303419347177) (lf 1071971070859132954) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421711769747) (lf 3506559) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 9297933724652820332584) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 1153052358504087662) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249018101) (lf 1062977066146562152) (lf 17249018101) (lf 17249018101))) (node (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 8264925065921484406828) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 990900779202871366) (lf 131407143297191) (lf 131407143297191)) (node (lf 70927023841377) (lf 1153051255569743914) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 1026938375871692886) (lf 385069) (lf 385069)) (node (lf 12618104422856248573974) (lf 9150611991234194735176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104396091565) (lf 8707863083279293595668) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980840616371454885892) (lf 3539297) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 8264898035527627112476) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 114361223118884) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056437) (lf 882795697656070180) (lf 2056437) (lf 2056437))) (node (node (lf 10537361557) (lf 1035935126880305176) (lf 10537361557) (lf 10537361557)) (node (lf 141300197744801) (lf 8412526037910170271784) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 84671925141530) (lf 15504007331) (lf 15504007331)) (node (lf 17114816747) (lf 9445615761434799013924) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229502117) (lf 878307492130979886) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 9371846803936382615596) (lf 1695939) (lf 1695939)) (node (lf 66528037642341) (lf 1153042460416409692) (lf 66528037642341) (lf 66528037642341)) (node (lf 70926620958785) (lf 8707854102468317904964) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 1144039662764933220) (lf 434227) (lf 434227)) (node (lf 16711868569) (lf 9150666050922397696102) (lf 16711868569) (lf 16711868569)) (node (lf 132507192090799) (lf 1062937483325308954) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 3244397) (lf 1237015) (lf 1237015)) (node (lf 137451705688242) (lf 8855301932278463594524) (lf 137451705688242) (lf 137451705688242)) (node (lf 105785658228184424664121374) (lf 1044942877702815812) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8121131093) (lf 130852622024746) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 1116999920441557020) (lf 122606352326799) (lf 122606352326799)) (node (lf 55531042054213) (lf 8855301938875533361192) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132963) (lf 122056529264734) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224719069) (lf 8781695104366632828964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515811) (lf 954870335466537012) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 9371810776238875213870) (lf 16040730831) (lf 16040730831)) (node (lf 136904835915945) (lf 738678309751390228) (lf 136904835915945) (lf 136904835915945)) (node (lf 141304224686305) (lf 1062963874557165638) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11544002692) (lf 3260741) (lf 11544002692) (lf 11544002692)) (node (lf 1098977826827436180) (lf 8855193843688383250456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376104027) (lf 127555362472040) (lf 6376104027) (lf 6376104027)) (node (lf 70926084202605) (lf 936856484967907354) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910037) (lf 3506547) (lf 1677910037) (lf 1677910037)) (node (lf 8389140525) (lf 6862945487022662680606) (lf 8389140525) (lf 8389140525)) (node (lf 1843297) (lf 122059750793310) (lf 1843297) (lf 1843297)) (node (lf 16443416757) (lf 1153030366996463686) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677893785) (lf 1135014319085289502) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486466157489772093634) (lf 9150593959243499175976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041039229092) (lf 108861181181994) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358985967) (lf 120960238452778) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127555698237606) (lf 1080971125435793466) (lf 127555698237606) (lf 127555698237606)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052579047833768) (lf 882786895388819476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3318163) (lf 999920077514719324) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 8781695135152958406748) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 9371954901322555981888) (lf 14832803989) (lf 14832803989)) (node (lf 110016824881924623630630988) (lf 990906277163663380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361316282518) (lf 9298239960631389061144) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 122057804480606) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153054011731837160) (lf 8707854079378573721626) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 981871590655615122) (lf 878288798956634136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 7084333443002902364200) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 81373390258196) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303956185273) (lf 1153051257717391468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894341157) (lf 878304193461829676) (lf 55528894341157) (lf 55528894341157)) (node (lf 647245) (lf 6862999537914772619308) (lf 647245) (lf 647245)) (node (lf 9076870068535266164902) (lf 1071965572495687750) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70927023808577) (lf 8560181070686570725444) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 532527) (lf 1135024766928781398) (lf 532527) (lf 532527)) (node (lf 14967038103) (lf 9372026963314640552008) (lf 14967038103) (lf 14967038103)) (node (lf 1135039063399415980) (lf 8781695095570539806740) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 9371702679952213475356) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 1071955128611618852) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 999889287967916068) (lf 2056439) (lf 2056439))) (node (node (lf 14832378013) (lf 1144021517937393688) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119008) (lf 7084387486198430908456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731139264581) (lf 990876589947060250) (lf 57731139264581) (lf 57731139264581)) (node (lf 16846119099) (lf 990906278237405220) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526037914533249156) (lf 1008913530592428078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925315) (lf 8486529189186280128556) (lf 1925315) (lf 1925315)) (node (lf 57731139051561) (lf 1153043559928037470) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304359002361) (lf 8707863109667572662340) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 891803995751956615) (lf 3506487) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1466531) (lf 1144040762276560998) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 9372081032898448162936) (lf 16711852233) (lf 16711852233)) (node (lf 140203907735727) (lf 7305649328194964455450) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517438318590189256710) (lf 3162479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362559533) (lf 9298059818845317169180) (lf 4362559533) (lf 4362559533)) (node (lf 123710025162911) (lf 1071964475467087940) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852564565) (lf 990899680899203140) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076303) (lf 878297595452440606) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377215173) (lf 7822320299542938452008) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681061) (lf 140748226936960) (lf 130307497681061) (lf 130307497681061)) (node (lf 1153060609606975724) (lf 990899676335603754) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8486285992611741450374) (lf 1035935128759353396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165199) (lf 9371846805035894243374) (lf 13893165199) (lf 13893165199)) (node (lf 132506789388457) (lf 114359947919380) (lf 132506789388457) (lf 132506789388457)) (node (lf 141303956250817) (lf 8560280150977884684358) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11544002692) (lf 3227975) (lf 11544002692) (lf 11544002692)) (node (lf 516119) (lf 8264916047727113371672) (lf 516119) (lf 516119)) (node (lf 6376087635) (lf 114361222987796) (lf 6376087635) (lf 6376087635)) (node (lf 8657969263) (lf 8707745992987516633114) (lf 8657969263) (lf 8657969263))) (node (node (lf 10805780631) (lf 3408249) (lf 10805780631) (lf 10805780631)) (node (lf 8388976669) (lf 9371702681051725103134) (lf 8388976669) (lf 8388976669)) (node (lf 1585337444088922204) (lf 135805525426284) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974951) (lf 129756332032108) (lf 974951) (lf 974951))) (node (node (lf 864779649745649816) (lf 878300894658461736) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646665) (lf 8855464068462118993960) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 129751902421034) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358756543) (lf 130855843250218) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 90068884478223274941366282) (lf 900827140743299136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 9298239976024551850036) (lf 14430134419) (lf 14430134419)) (node (lf 7315742763) (lf 1044916484390076436) (lf 7315742763) (lf 7315742763)) (node (lf 3383707) (lf 1153042464845594716) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 9445804943405474496604) (lf 1597573)) (node (lf 131404458745999) (lf 1008922877850550356) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 9372026958916594040896) (lf 134705007206597) (lf 134705007206597)) (node (lf 110016824868412175078228012) (lf 1071971070456479764) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46731190509587) (lf 3293533) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 105180088500219139439820828) (lf 129754385875052) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153054011597586640) (lf 8707863086577828479002) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1286173) (lf 878300893584719896) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8855220874082240544808) (lf 12819325087) (lf 12819325087)) (node (lf 15101206689) (lf 990873291412176916) (lf 15101206689) (lf 15101206689)) (node (lf 2056315) (lf 990882084149346340) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 1026927928967725100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 647235) (lf 9297996777246626889772) (lf 647235) (lf 647235)) (node (lf 66527500755045) (lf 127557308629096) (lf 66527500755045) (lf 66527500755045)) (node (lf 70926889590897) (lf 990906280384888900) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 368681) (lf 1080987068958376032) (lf 368681) (lf 368681)) (node (lf 14430150857) (lf 9298240000213807661152) (lf 14430150857) (lf 14430150857)) (node (lf 69826572574823) (lf 738678310154043418) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 7379508363183486566428) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232471708) (lf 16577593386) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056371) (lf 1153011675298791460) (lf 2056371) (lf 2056371))) (node (node (lf 1288063580369010710) (lf 878304192388087836) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1597507) (lf 8412553059507934543912) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1071941383239876634) (lf 57731139018789) (lf 57731139018789)) (node (lf 8658067565) (lf 1153035864823037988) (lf 8658067565) (lf 8658067565))) (node (node (lf 3154452519) (lf 1080971124630487086) (lf 3154452519) (lf 3154452519)) (node (lf 7315497029) (lf 9372026947921477763116) (lf 7315497029) (lf 7315497029)) (node (lf 108807751488355205487591464) (lf 1071986463216615532) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304358969585) (lf 8781695121958818873412) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 335897) (lf 3277117) (lf 335897) (lf 335897)) (node (lf 93091568007182266614972436) (lf 1144046259834699888) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101141145) (lf 16577200270) (lf 15101141145) (lf 15101141145)) (node (lf 9372026984762366017742) (lf 9445471640749164757018) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (node (lf 3959857181) (lf 9150593952646429409308) (lf 3959857181) (lf 3959857181)) (node (lf 140202699612319) (lf 1062958375723958342) (lf 140202699612319) (lf 140202699612319)) (node (lf 16712114405) (lf 1071964474192019524) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 900827138461597726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 8855337967672552390696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 114360216305700) (lf 130307766132901) (lf 130307766132901)) (node (lf 1153060609204256988) (lf 1071964470836232234) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7046766629) (lf 1144021519816441908) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595529) (lf 9298239972726016966702) (lf 132505178595529) (lf 132505178595529)) (node (lf 136905372803273) (lf 1071944682177413140) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482770506747171700928) (lf 8707863110767084290118) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 113260302033030) (lf 3244363) (lf 113260302033030) (lf 113260302033030)) (node (lf 1564857) (lf 9150395792063801491480) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 114361223036954) (lf 14967087323) (lf 14967087323)) (node (lf 8657969257) (lf 8191246166121964421146) (lf 8657969257) (lf 8657969257))) (node (node (lf 12416458905) (lf 3506553) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 6862963506918730334248) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 1062971569863491678) (lf 123710025212113) (lf 123710025212113)) (node (lf 2023655) (lf 1044956070567280732) (lf 2023655) (lf 2023655))) (node (node (lf 1008911880453062808) (lf 900827139132686376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047028805) (lf 9150666016837537234984) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 114362363789380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9445881521099734106334) (lf 1062970465587003434) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3020251173) (lf 1026927930309902400) (lf 3020251173) (lf 3020251173)) (node (lf 51132995510293) (lf 9371846811632964010042) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846266603) (lf 936856484565254164) (lf 16846266603) (lf 16846266603)) (node (lf 3293449) (lf 1153043564357222494) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 1153051260938616940) (lf 548869)) (node (lf 7315234859) (lf 1144021520621748288) (lf 7315234859) (lf 7315234859)) (node (lf 12544308434414017740820) (lf 9298059838636526469184) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 59930565189677) (lf 936857584076898324) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (node (lf 1466535) (lf 9371810764144247308312) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 108863664947270) (lf 16846151899) (lf 16846151899)) (node (lf 141303419363561) (lf 999913476821073946) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85232590957989897477251082) (lf 3359103) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 8412490009113151242280) (lf 4228341807) (lf 4228341807)) (node (lf 15101321377) (lf 1071986465699643500) (lf 15101321377) (lf 15101321377)) (node (lf 13872528070710259515448) (lf 1062971568588423262) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15235063971) (lf 1035935127954047016) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 9372080988917983051816) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 1071964472984059972) (lf 131407277777095) (lf 131407277777095)) (node (lf 2105473) (lf 1153043558988234794) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3195173) (lf 9445795937305731367006) (lf 1597587)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232641372183) (lf 9371909869724328706120) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104127639725) (lf 8781641052375011262484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801122309) (lf 3440993) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120639529) (lf 6862945485923151052828) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 140754065555584) (lf 123709890977949) (lf 123709890977949)) (node (lf 811091) (lf 8781713113267584204826) (lf 811091) (lf 811091))) (node (node (lf 88521223397525) (lf 963877532842246168) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 7084360464600666636328) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1153002877997809684) (lf 15504023779) (lf 15504023779)) (node (lf 16980599019) (lf 8191237164420267802660) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905692598437) (lf 1144021519279570988) (lf 125905692598437) (lf 125905692598437)) (node (lf 876611) (lf 9298023798844391161900) (lf 876611) (lf 876611)) (node (lf 66527500755017) (lf 1044956069359321180) (lf 66527500755017) (lf 66527500755017)) (node (lf 70926889394241) (lf 1153035866970521668) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 925737) (lf 1080989267981631588) (lf 925737) (lf 925737)) (node (lf 15101255833) (lf 9150621013826612281444) (lf 15101255833) (lf 15101255833)) (node (lf 110620845065368920025317422) (lf 990879889287249946) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 9297996768450533867548) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 1112497972765573188) (lf 69825498701855) (lf 69825498701855)) (node (lf 2007157) (lf 122056528871466) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 1008913529384468508) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 7822284270745919422504) (lf 1728707) (lf 1728707)) (node (lf 107598382910851810972958756) (lf 108862389731398) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304224768221) (lf 8707863092075386617892) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11342766215) (lf 878304193998700596) (lf 11342766215) (lf 11342766215)) (node (lf 7449862223) (lf 8855274920576303972398) (lf 7449862223) (lf 7449862223)) (node (lf 136905372803303) (lf 936833394820726804) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751857) (lf 990906280519106630) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 221195) (lf 3178821) (lf 221195) (lf 221195)) (node (lf 1098979476296319140) (lf 6641584554839210524696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867253129368) (lf 13960110222) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9372022478413690945710) (lf 999883785980166170) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642887) (lf 3482023) (lf 14429642887) (lf 14429642887)) (node (lf 4362510365) (lf 9298275991627431346204) (lf 4362510365) (lf 4362510365)) (node (lf 9371954918371161129118) (lf 120960239165532) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980549813) (lf 1044943975939375174) (lf 16980549813) (lf 16980549813))) (node (node (lf 123705863954589) (lf 1035935127282958366) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 8855401018067335692328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 1071946880798015524) (lf 130307497435301) (lf 130307497435301)) (node (lf 115457138711704186634747966) (lf 1044943972181000234) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1044936279962468516) (lf 1008913531397734458) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131956429430990) (lf 8265006135112823734324) (lf 131956429430990) (lf 131956429430990)) (node (lf 9150666052579048063144) (lf 8191093040436098662420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162371) (lf 8781713137456840015942) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3424537) (lf 8781650099156684619868) (lf 286739)) (node (lf 7315234853) (lf 1026930679290298440) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785989) (lf 8412724209487914467392) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727060930605) (lf 8707754996888236507156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 2023615) (lf 9298167903037351002136) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 16577593504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 132507057856721) (lf 1153035864151949338) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008792731) (lf 3211649) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9371720700947792756776) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 693635716005183508) (lf 15101305041) (lf 15101305041)) (node (lf 16712114409) (lf 1071984265401319528) (lf 16712114409) (lf 16712114409))) (node (node (lf 29140078370853) (lf 1144021519011135528) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 8486285994806401679404) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 999907978457628742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 70927023841345) (lf 936857587298123844) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 4362461225) (lf 1035945575126450262) (lf 4362461225) (lf 4362461225)) (node (lf 14967038163) (lf 9371972920119112007752) (lf 14967038163) (lf 14967038163)) (node (lf 139104127590573) (lf 8781650059574266019860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 8412471988117571960860) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 135803646017572) (lf 123709890928797) (lf 123709890928797)) (node (lf 2007267) (lf 891802896910827556) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 1080971123154092056) (lf 14832345243) (lf 14832345243)) (node (lf 141300197695649) (lf 8855247895680004816936) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442787) (lf 882790198889971738) (lf 15772442787) (lf 15772442787)) (node (lf 17114816731) (lf 936857585150640164) (lf 17114816731) (lf 17114816731))) (node (node (lf 6641602578041397330052) (lf 900827139535339566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 9150593961442522431532) (lf 1794255) (lf 1794255)) (node (lf 62129454227497) (lf 1044957168870948958) (lf 62129454227497) (lf 62129454227497)) (node (lf 70926084087873) (lf 8781641078763290329156) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 1080990367493259366) (lf 483379) (lf 483379)) (node (lf 15101239497) (lf 9298276037806919712880) (lf 15101239497) (lf 15101239497)) (node (lf 140203907735783) (lf 1071944682580066330) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3260781) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 9150449837458353291292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 1112516664463523908) (lf 140202833862875) (lf 140202833862875)) (node (lf 8121131061) (lf 140748226822186) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365609119) (lf 1135014318951071772) (lf 122608365609119) (lf 122608365609119)) (node (lf 97926090784102505085681668) (lf 9150449844055423057960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425541) (lf 127554087403624) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304224653533) (lf 9445777891021384646692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419399) (lf 963877534721294388) (lf 11745419399) (lf 11745419399)) (node (lf 14027448463) (lf 8412616113201252728878) (lf 14027448463) (lf 14027448463)) (node (lf 128108608430249) (lf 87970862678036) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304224686273) (lf 1071971073811923014) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1278084) (lf 3293509) (lf 1278084) (lf 1278084)) (node (lf 516153) (lf 9297915701458217795608) (lf 516153) (lf 516153)) (node (lf 6241869907) (lf 129754385727596) (lf 6241869907) (lf 6241869907)) (node (lf 7584211053) (lf 8117450182627737239578) (lf 7584211053) (lf 7584211053))) (node (node (lf 1261038683667218452) (lf 3539315) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8389140509) (lf 7379454321087469649950) (lf 8389140509) (lf 8389140509)) (node (lf 70925010329693) (lf 135804585902174) (lf 70925010329693) (lf 70925010329693)) (node (lf 9298276040562678857908) (lf 120960239009884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123705863938201) (lf 1144021518340046878) (lf 123705863938201) (lf 123705863938201)) (node (lf 7896134315035445444742) (lf 9298167911833444024360) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 13959807018) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358985951) (lf 122059750096938) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 127555698237604) (lf 1116999922454822970) (lf 127555698237604) (lf 127555698237604)) (node (lf 14698586323) (lf 9371810779537410097204) (lf 14698586323) (lf 14698586323)) (node (lf 9150666052578913616040) (lf 891794094777778196) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326211) (lf 1044956073788506204) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 9445777921807710224476) (lf 1106053)) (node (lf 7449468971) (lf 1135017070347386952) (lf 7449468971) (lf 7449468971)) (node (lf 16443416773) (lf 9298194946625347829824) (lf 16443416773) (lf 16443416773)) (node (lf 110016824881924623630630956) (lf 999913476418420756) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3178845) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 135804585508958) (lf 68725987057693) (lf 68725987057693)) (node (lf 1085498367919587536) (lf 8781641055673546145818) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 981886983952629915) (lf 878294296514854936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 7379481348182792060968) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 882786900355088404) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018041) (lf 1153052357229019246) (lf 17249018041) (lf 17249018041))) (node (node (lf 88253503491431971867082756) (lf 878307491996762156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 630851) (lf 7084360466799689891884) (lf 630851) (lf 630851)) (node (lf 9076870067985174806694) (lf 1153030365788504134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70927023743073) (lf 8707755023276515573828) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 7583834159) (lf 1144031966183538774) (lf 7583834159) (lf 7583834159)) (node (lf 14430036119) (lf 9298276015816687157320) (lf 14430036119) (lf 14430036119)) (node (lf 1135037413930598572) (lf 9445777882225291624468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 6641611578635998052380) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 1153019921904435236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023603) (lf 1044925284241702948) (lf 2023603) (lf 2023603))) (node (node (lf 14832345237) (lf 878294296783290396) (lf 14832345237) (lf 14832345237)) (node (lf 140750441922720) (lf 7379535391378320605224) (lf 140750441922720) (lf 140750441922720)) (node (lf 59930162520133) (lf 999883789201817626) (lf 59930162520133) (lf 59930162520133)) (node (lf 9372081034554964132026) (lf 999913477492162596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113556504708) (lf 1026927929101942830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925339) (lf 9150611975841031946284) (lf 1925339) (lf 1925339)) (node (lf 66528037642281) (lf 1062977064938602600) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304359002353) (lf 8781650085962545086532) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598023) (lf 3522871) (lf 598023) (lf 598023)) (node (lf 1466515) (lf 1117024662070427760) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 98416223961108) (lf 14295834777) (lf 14295834777)) (node (lf 140203773485231) (lf 936838892781600794) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893331) (lf 3211631) (lf 10268893331) (lf 10268893331)) (node (lf 4362559517) (lf 9371846795140289593372) (lf 4362559517) (lf 4362559517)) (node (lf 140202833862815) (lf 1112519962998456388) (lf 140202833862815) (lf 140202833862815)) (node (lf 7852564533) (lf 999906880153960516) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 878300893987373086) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276696404162) (lf 8265042157312772997160) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 90169483280420) (lf 125909316706469) (lf 125909316706469)) (node (lf 1153060609606975708) (lf 999906875724562474) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1384489) (lf 1080971125033140276) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 8486529190285791756334) (lf 16040845519) (lf 16040845519)) (node (lf 136904835899593) (lf 999887088139354132) (lf 136904835899593) (lf 136904835899593)) (node (lf 141303956119745) (lf 8707854103567829532742) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 96217938911367) (lf 3293511) (lf 96217938911367) (lf 96217938911367)) (node (lf 319511) (lf 9150359763266782461976) (lf 319511) (lf 319511)) (node (lf 6376087579) (lf 135803645886484) (lf 6376087579) (lf 6376087579)) (node (lf 70926084186217) (lf 9445615755937240875034) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715631349909) (lf 3424633) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658630516849915559964) (lf 9371846796239801221150) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 193522637217886) (lf 130855843815534) (lf 193522637217886) (lf 193522637217886)) (node (lf 974935) (lf 130855843659886) (lf 974935) (lf 974935))) (node (node (lf 1008894837821505688) (lf 878304193193394216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57729259987013) (lf 9150611973642008690728) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 130851414065194) (lf 1892455) (lf 1892455)) (node (lf 140204578824415) (lf 140751448047658) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 90068884532267570048622602) (lf 954870336271843392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 7379562422871689527354) (lf 14698569875) (lf 14698569875)) (node (lf 7449960491) (lf 1062930883167993876) (lf 7449960491) (lf 7449960491)) (node (lf 3178761) (lf 1044957173300133982) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 8707908159957497610334) (lf 1204359)) (node (lf 104465350049934) (lf 1026937276360065108) (lf 104465350049934) (lf 104465350049934)) (node (lf 121510330671253) (lf 9298276011418640646208) (lf 121510330671253) (lf 121510330671253)) (node (lf 110016824881924623227781164) (lf 1153035863749296148) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 8264852999531353325596) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983196) (lf 135805525033068) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 958563) (lf 9445732849527552720922) (lf 958563) (lf 958563))) (node (node (lf 1946378261) (lf 878304192119652376) (lf 1946378261) (lf 1946378261)) (node (lf 17114325179) (lf 9150368779262130241576) (lf 17114325179) (lf 17114325179)) (node (lf 17248821409) (lf 999880490666934292) (lf 17248821409) (lf 17248821409)) (node (lf 8523849851) (lf 1044925280483098660) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608580) (lf 1035935128222482476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 745551) (lf 7379562415175108132908) (lf 745551) (lf 745551)) (node (lf 57731273498697) (lf 129756331884652) (lf 57731273498697) (lf 57731273498697)) (node (lf 70926889590881) (lf 999913479639646276) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1613957) (lf 3244337) (lf 1613957) (lf 1613957)) (node (lf 532525) (lf 1117015865977405536) (lf 532525) (lf 532525)) (node (lf 16711868629) (lf 9298276029010826690656) (lf 16711868629) (lf 16711868629)) (node (lf 62129856897071) (lf 87971265331226) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 3457383) (lf 117110136283269) (lf 117110136283269)) (node (lf 9150449853405299277976) (lf 8855247889082935050268) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 122057803939882) (lf 1826911) (lf 1826911)) (node (lf 1859795) (lf 107762877497386) (lf 1859795) (lf 1859795))) (node (node (lf 1288081174635470870) (lf 878307490923020316) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 8855274917277769089064) (lf 565315) (lf 565315)) (node (lf 64328745918533) (lf 1153006176532693018) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658067549) (lf 8191345250811324891172) (lf 8658067549) (lf 8658067549))) (node (node (lf 6912548903) (lf 1116999921649516590) (lf 6912548903) (lf 6912548903)) (node (lf 7315628109) (lf 9298276000423524368428) (lf 7315628109) (lf 7315628109)) (node (lf 108807751488355205353373736) (lf 1153051256509431916) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304358969537) (lf 9445777908613570691140) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 598041) (lf 3309885) (lf 598041) (lf 598041)) (node (lf 101716973625493) (lf 1135043458626453624) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 98417297702948) (lf 16711950489) (lf 16711950489)) (node (lf 9372026984762366017710) (lf 882790193923702810) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546515) (lf 3309935) (lf 10671546515) (lf 10671546515)) (node (lf 8389091381) (lf 9298167905236374257692) (lf 8389091381) (lf 8389091381)) (node (lf 140202699579551) (lf 1112518863621029958) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114389) (lf 1153029267484835908) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140627843072142) (lf 954870333990141982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276495052932) (lf 9150485872852442087464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134705812644005) (lf 990882087505199140) (lf 134705812644005) (lf 134705812644005)) (node (lf 2089087) (lf 1153029265336860714) (lf 2089087) (lf 2089087))) (node (node (lf 860201) (lf 878307492936286266) (lf 860201) (lf 860201)) (node (lf 132506252353737) (lf 9372026949020989390894) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905372803241) (lf 1153009475470229524) (lf 136905372803241) (lf 136905372803241)) (node (lf 9482770506747171569856) (lf 9445732873716808532038) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 113261375774854) (lf 3260747) (lf 113261375774854) (lf 113261375774854)) (node (lf 1515687) (lf 9297996766251510611992) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 135803645935642) (lf 14832853203) (lf 14832853203)) (node (lf 13577380161132323242088) (lf 8707755000186771390490) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 828750302635278484) (lf 3539321) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592315) (lf 7084324435803647606824) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 1071978769118249054) (lf 141302345490653) (lf 141302345490653)) (node (lf 2023639) (lf 1062970469076795484) (lf 2023639) (lf 2023639))) (node (node (lf 2885984291) (lf 954870334661230632) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 9298239969427482083368) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 990899679691243588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106302) (lf 1071977664975962154) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 368683) (lf 1035935129564659776) (lf 368683) (lf 368683)) (node (lf 64327135043605) (lf 9150593969139103825978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943843) (lf 8117450179329202356244) (lf 16040943843) (lf 16040943843)) (node (lf 3178773) (lf 1062977069367787624) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p34834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ec8bb8e82a3330ad419851978586456417c882f120221628cac61b1192240441791591ec1464e8ad813b07460e7c8a388c91202205408382c31d8145ce1c883e2a2b70f0403e8081003e005c0118ee100de451c46788dd1136456c8b991779dca0f1c1cf83951dca390c775812f22ee3b8c776919189de12828b9cc871c8612248b9811aa31f09640cf515b878202048a99147230e456a8c6c2b30665458e1d1839f22c620dc7b488a305862074083515987460e848ac518b84be031a8c4d13302f5461e83a88c8a30b04747415183903e186c43188d29c2338441e38e0aa30345d40a18e790246047c7e390831c0d45d608e9174a2ff1484893511387460e7c889517d8a420f9a709ce110d16384a8bdc3a307420e7c1ca8fcd1cf2186c4648901102a041c1618f60a2f30224017810905a602a2741c06f00e600f41094e819d021a2c741517787820e7c1ca868b07ce13b428a84a11dc545d603e801700dd45ce1dc831b0e660b328b8c8cf05f2237442e516f85863d928b6c47d026e13fc8b5c415096d45a6343876d0cc5459e4178901107522664818898a2cb1bfc0bd844d01fa1f7c14a86b30eb5458e1d183a1042a45647b45161a292005c03e515f919e457683784a0a2b70e8c1d082151d82456616181f6a2af11f4273515588fa1dcc27f84e6a2a708340ff8f68a2a3140409a847d09ce12dc25c8777229f1b943aa514d868600fc2b0835aa297023c2448114a28b0e841ca91451fb9452609a806ea28f0e841ca8ee9228b083430d51438dfe1bec27551418dfe1bec270513f85863b3289ec2870d82164289dc14d02aa390a40dc8dd103544e60a681471a6944de3b984e6a26b13a444e5133865a0cbc14a513184ae0954015484191462102897c043083e0d62896c14902960a52468c1bf205913a645188d086bb01141ae44e589d20ebc272465387620edc271464b8ca6192c1dc50b78df60c7c85b47818df61e02895c2bb03d944a612880b5055e09a2165c2530595449e34583e6a24b24043fb51238d260f9a890c5130971436e28084b89107220c1d542cb863a0b2a3fdc8f10ff5241e86d8906a23f240c465511d8bbe445a88dc3190f860ce288cc909120d445e37c82bb0e3544560b88336a22702240825111a1160d42887c5d5219144362e5910b8392164a881c315220544262a686c4a20f028c700442b81a60fac21550b38df20aec85951058df6134c3c0828d0871440e0e2821ea2031be42ec871aa1ff19ec33a9004a1fb0acc8738338a1f71be485950f988161b1287bc3230caa08a60e28228a1eb1be415d86db0bbe1c6a879c5df11d143c635d8756a1df0c8c33050cd8dc64332876c2b321d70c6419950e98666439e14581e4a1cb02ec25b50e38de21b3481e8709111b436c446484b88960f8a3f9c7f31095438637d87250ef922164828884a1bf048472050dd84a20aac3738268909b09e4384884d21b7242447950d9855606d286bc62d0eb123de47c88f6a1ab1b8c3ab50d38fe223f2136c25104d9434632a8222a183094c86050cf84a20aac13450cd8c521d52865c84511e9432637186290ad6431e35c8752a18b39241618ec6a1871b9c3ab480f91f2203a860c313059542fe04b80ee917f239c45f50bd8df21b7485c827f0e3523a637c86e105621c6a3fac7f511d21aa285dc845101942e62938592908b241442250b78e621e0285ac7f5109a09e245cc9091171412613c9049101542ce36d871a91cb239c47250b18d7a0a52857c7250d8942b63928756a1570e441f2481181d20a523f8c7f1102142a612986fb0e621b12133c25104cd09ae128826aa14f242444642258e4a1dfa111c22305160892402c8dd10091d76241811484cb094413247598eba1ab43ac50a595522c9c16e8b34a147094c39582d098a31b8c3ad86b90ad9313e12982ca8aeb1b943ad456f8dfa07342968590867715bc3578574866f0cec13e833698333064627878f18a1428609a909f807e01ba84ec6e90ad5426e3e283190f01426615c81eca12f04c48495095816e424e01d806e918f10cc1b747ed8fda231a848c211211f00f4038508da0e241cc845c8cd211323c44355087856607b4842c28b066510b637b842ca10700ec09b806ea10300fc1ad4371868a0dc283fc03f00e141f615982b902f507be0e4859483d307a413f81eea0f7142c274507983a2149c2c844d587920d14027836f00560f8c037903f00fa037c086832109aa059c0ae50778cf241c20fac06903e941d6480882ea0e70cfc1de853900660d42838c3bd0a721862837c8dd113541b62a08350a0d70cfc1de854100720d42834c7ed106d419e2fc83b8a0cb00e419f8351033a418e437882b914620aa830c4850d89417e34285f90c6520c64818830a0bb0f3c1f2505b89120ee282cc3cd0d120f9282bc5f7042e07d282ac03903b614f40cd5053856a0ce2828c90511d5413e4808870a09b19bc30c504b8bea1862824c9091099411e3429045879a0f9281dc3250e4a40ea821c901102941064788828a07f0f3c03f48a9915622a281ec3eb085140ee37d84d70f721e0281cc31f0e620b3a81bc3db0105196637d8659206b07442cb4c4da06a31342d78b7aa06b166c2d08b7ca06710e406e8468a063166c2928544a05f01441b9502d8a4a15fa381c6f10e0529f614c82a314f9) (ReplayFast.packedGroup 6 0x5ec1578b24a2b7020410e807d009601346798cf5200e0a54286915a917b23e445e4fdb878201f400b8f67010208548b083a1072a40147f98e8d041a1d0c30d88c9120220bc7ed484390c6210a8a9c20d22a547161f686c4a38713ec8b551c1a2be186a8d3c505234d23ae47586a882b720a41e1815b1de146fe1618f6ea2230e8c1cf911082b7056c77a40c9807604b404780c8a3573a3c1618f76a3533a148d1c2c31ed9056e106815b07460e841cf83951dde35243a1861b1192233c48088dd102a20bc42e889b235204ec0aa8e450246468c08351a99a92056c77783c1235646a417c82c11d860b0c7228489237b046c8d6c01f00f946ae08e8123024a39148a58dd4a35320a41e28ef706563be43b9815b1dde0f041cf8395094213b427384891c8a0e8c1d0839f2346042400781f91d85468e1618ec282b720a41e18ef109f6056a8bbd0831a3520de23e82c11d860b0c722815522ed056e414815b106e35228cec2c31add45de0978116906f0f0c41b8ef0812704bc568893f023212dc1dc80930dca468241bc8371de9454e0ff8f72a2230be40838feba08621627f1c2c31ee520de10683c507820e841ca8ef91dee1cf430d88c9120220547f1813b02aa391484188369fc711f4273808100fa195c7c9415b9dea20a40ad8d491fc63f9e1e18ef09fc70e541d0820d0c36232448088151fbb0f141e08ef722aa04ec0aa8e4522da20de6ea811f2225056e41483c507860f0439c88371b36368423e815a906f1ce441483c31de20f141e088371ded3f6e8ac8f74906f20dc0aa915490d31dcc4344fd78a2e11f48d684b49f27008c1dc48698fc21f6c15b833102b2087427383b70cc520de8aa8159234520a6414883710d245da709c509224d21a64148837233a46ac4348e130a363fa2709d1ab105220dc434919d0e863f6429091a890d320a441b919d23560f041f383e31c263f5c7f4886907163e5a66fc7f91003240c400486987820f9c3458fe7078e3f743498fe119ba337c1f18375073a0e54774814d212e01f47078047009a012c1fe803703be44cc1a7817b10d203ac48187f900c9384e1ba9153233a1d0c7ec86931faa384c1c58f909c270e848464e0b851a0cc241bd1ab0a1e46ac8a988371052382c8bd8ee89c170f041f1837507ce420c39e8e0b21423b94709868b1dd9384e1e38eea9c170e841ce83951c160f1c7098f930d161a247cd8fe5006e44427c9c3a1073a0e547f58f990d2600dc8888fe29c170e841ce83951fbe3e4c7058693006e3f6c888d0710a7244428ddc343237612d2207c41d081e46828ddc41d081e469241bd1ab105220dc27e873908fa12e409a8d46a3731a241f051b791e2200a8dac8f7114d20de4148739235613f423e84b5078246b48a98ee90e721cf441b51b3902a46c64808866a277422c1a74837878213f423e84b507c646bc0ac813b097204bc09b91ad023a3bb489d8dd32346444c775881d114620dc760821722b1224647c8890a35f10f427151ad88fa13f40a684e3087a45ba8d5c829233645ec77051a99dd21d0c77151a78d0e1c4c3ed50db88fa436a0add1550ee612e425a84e1025e03940ad8317087e1f7a8d2d1a10771468e23e84ff0ee612d427086ff07da10fc20987df066209ec8d083b906921b146278736a34318042ff86c4a33f053489b519d8e7a1cfc7eb519b9f9a1d0c7e351779b261d0c6c6506da2b20b0c41a881b020d1c5689982950e2a1f926e2cfcf078e3f22414c8291b8a454c8369176a2f704d474151779052362a8b7c51707c541b684b83c107420e7c1ca8d931a32186c46688cf11e22374435889b20da363409284a1094613b41fe83e3071635ea836c3c1073a0e5409a8517214201bc1f18d7b005a00f41ba906d1ab5458e0948489022d44de2869136a28f1abc35c875aa28b19341dc4e818fc2139c3f187291cfb1b6c3ad4e558e560b32708c3490d8937166a38829a30a454c1d08395228e38448a2813b028645ec73f861b212e23344678dc511e22374414889b1cfa00b401e803f1caa39ac0ec825b0a82067a73ec143029a39f41e383c1073e0e548a4806f1cf6059c25083e709de3a028a2c3c107420e7c1ca916100fa005c7b38e7f1cf239ec30d88cf212e23746e2889b0942128c27683fd07c60e2c7354f67825201ba708d14722a60f040808f67027605340a5917b212e38448a2807f002e4524037816702ca0f9c34587590202454c6279163046a2fec60982c322de3d8c2778f6aa2c72f2c195919aa28b0e841ca821522c6186c4648901102a20bc88991591bdd38467089145224b444c82188c89ecf451c8a983c122c201f404080170042085403890971ece451c8bb90970782020410a807d008e454c1938243065644928a2c3a1072a451430d83c71fcd3fae7ef83c71fd544961e0919b0a420f8c0bd83752249466e1d083951ed63fa48cad159230e186a7b3d1971ecd3da61c886949ecf0e841cf839504263da47b18def0c36232c467890311ba20f442e889b04960bec25181d703be09641fe81b51ece15847a8512581d644928c9cb4105a62cca892c3a1072a449430d88c911962404481882f0ff245646f7802f00c944967078f69005e45640329125105d45de1e08081042a454c1d08395232a3f328adc0fd02f5451e8c9915b1dc2451c46788dd1136)) (q (ReplayFast.packedGroup 6 0xe8480a908d07163eba3d9c14d0102142c23e8fd707ce139c8a191c70646200a043d185010d0dae0fd8209211e3d1a076c73d0e864042043c82907860f1404380ed02b60f041d08efb1e123c1c106809309da0f9c1f1868906ea3c141c5908d1dad03b68c2815b0a1e021c41483c301da35321b2c2b5059f382c07f40ed90520f0c1e2815b010e3c241e08e83026e04bc1f380ed1e0e0f0c345813b041a0e841ca8dd71c923c2c889873d230503b61e083e70d163a0c09783c3010201f410a801700e207ec78383c31c923c2c763832b0e7a465a06ac253063a0b3a043d18502b6140c043815b1fb60f041d08d51041a0f9c3448d4f07c60dd41c5908d1a89021e0ad8503010d024e1d0839f072a1d0c8e0408782b63f6c1e083e70d120f8c0438e130eb20cdc4148093065603b477f8f0d0e7e2b440ef8b5103d200f484781fb034a3b2c06a813b02aa3934183c2c3222103b619583c107ce1a241f18e13066e0e841ca820d227e186c5688ba71826233c03588dd10ba0bec12c80d501da137426d8c23181a1e4c1b28c1f182e194481f8bcb009a08c48958b5081db304c50283e70d120f8c8e7864b207e2f2c611804d04621e4c5a8912b183d035604091c700fa1954244801f09ca04e421e844b018d024e1e083e71c260e8c1d0839f072a3c0c78a8743041a186c4648901102a20bc049813b02aa394408382c31d9d024e1e08081238e08542448ecf22b23942043c08702b613f423e8fdb07820e841ca8d5118b6317410680d5066e3554195873d0c36233c46e885d05f20b0407680931a5103b61618d4281ab13f423e83c107420e548aa87730d1604ec27083e1087a45b425a84b71a221ce4097861b224a34a2043c15b09fa3f6c1e083e70d160cdc04383c108fa13f41f391c702aa04ec34583e32106376c78a8e4d0656473c889903f102a005c011890100e2192c42c81fb09c23b2c21e82c3096a1ce417c4087841a0f047ed847d02b613f41f391c702ae05540ac813b0d160cdc1f183750d12420c248882907860e841ce8395239a0cac39e861b1192232c4678901120623744048871107a243c42e82fb05f209648e7903f002e00840118047009a01c41dc864b04261804270818d08461bfc1b586f5087a12d43aa90cd0d661b1c0da829503ae212c14b824b060e070404384f30f66302c6078a830b3a028c6ec4087849a229c47c8851108e09e412e80ed010e03528e7c6550c9a13841dc89fb140e1e4c2248a02a39b0f041d08395194a329c7288ddf1e22444c40a89011192186c838873923763b7a8e3c0810caa139a8a2c07d0102008c8a2517984a60b3a8bac2c31d9545ae39e87431b590b3612982cca27f1cf43a18f029fb720a41e28fdb22d63c4c1e2820d02760e8c1d0839f072a354c78081550e86393c30d88c91202205489f8106a2d720a41e28d5310520f14789815b09fa0f044148fdb07ce420c0aa847d027608341e283a1072a393c6ee9113102a2404464861b0e721cf425a8f170d263c3c83884111db93f6e0ad8829078a3f6c6a983c5078201f400b8f1300e207ec1d0839f072a45ac276850922ea186c46788dd1136128478051758e7a1d0c80e516b80e207ec1e083e307220e841ba8f0f211a0e2c76e4fdb82b620a41e283c11aa611f48a184fd09ce0f9c1f18081235e0c8c25a88038f6e08920bcc14d0a1a47320adc15b10520f0c7ed8d9b1b3e05e40a38d331006047408f81231a363664280847d22d5200e1e18d9b028e34cc09d820d07460e841cf8395100636643a1861b1192240440a919d020d200e1e18d9b028e34cc09d820d07420e5409a90db0e72186c4648901102a444c8bb417990520f147ed8da10786366c0ad83c102f204748a88d9902460494699914b1a3505e64148fdb1b3e08341e28da10786366c0ad83c107420e7c1ca91511b321d0c30d88c9119a233c48088f111ba2054401885d113612841e083c31b360f146d091c71a6613b48ba83a3073e0c9c0bc817b026203ac8bc8d1aa38f04a42448117226e0b046d191a986560be28a8d15522a145d68ce82f89fb7056c41483c31fb645d40a681431d0e45ec0918feca2eb0f048ba8fdaa32b04740374fdb82b620a41e183a307420e7c1ca8fdb027605340a18ff91d0e45ec8a98fed0e86186c4648901102a46fc0834fdb82b620a41e183c122c201f40408017042a3d9c8a98fdb07420e547fc8fed1d0e3dbc3a191949fb70f040ad808110520f147ed915300fa005c7b3821522c20e841ca91c722b646a430d8e8b232e3dca8d4c8290782056c040821500fa005c7b383c51fb6454c8e3916122b6472410e8021073e0e5446588cf1206237441e885d1136092c17d82f903ae017403082592352128427691cd0eb246ac8e78333056a0adc54c8a950f26195454d51cf974e301c60d82130d3a174c0da51cd80fa012c026877322ca139437f9132a39331f48cb8cbaa2b7020410e807d009601348e48cf319ea3fc414a873f22b60cbc80351cb9fc63a2a8e4c07d0096013439e874319d6339c7fa913322c9471e0ad83c100fa005c7b38081043a313c8a98215009601348b083a1072a0c9c195915b0486471c30d88c9120220bc8b28f7722b23a3a8b2c081043a01f4025804d0a1a1dcc8cf84e5090e45928e3c32705b20ba43a18ceb19ce3fd414a850d20fa) (ReplayFast.packedGroup 6 0x19ec7fe4715810e05e48a983c1106e1c5444d83c310ba04ec0a18e7923023d841618bfb874608dc888485d810e05e441b871511360f0c1e09153010201f410a80171ec246047b3885d1cf1226e8a98bfb0276050c743917b1fda048c44d82371ede0e8e1d1839f20d92fee1e09153010201f410a80171ede45ec7b38fed1d0e048c42ec249232d06e60f18294836306e400d81b08e2b20dc0bc8087060e19a41e0873910ba146410d8bfb07863f3466c8cdb0cf21c547e54bfb843619a46768cef1ff219e47fb871597f6052c0a487148437013410d807e97f7020403e821b043a012c38a489b9d0e46fc88848718dc61d6a434c3ef091d21768cd83c31fda1d0c7fc483782f23f9c770482988fe1b12183cdc507860f147fd4179810e0f04183814d010201f400b817910960f1444d821d10521d648ad8249048e3d9c627883717f646345a04837a35619ec8e54829a2f60c1a0bcc3c1060e053403e804b009a020410a8837105244dc8b2915302f2456c244832718fa339c09191c8905314340438669078220a41e28cf7200a33e4899867920023a04286913302f61dd43b782950e2a41f415e875b0d5e1b8c81a85e6906f0f0427fc14d22c10c1e0438871078213fc183811d06d623e2183c08722a613fc41b813b02aa30341d1839f1d860c1c722823720d920de1e080870cd220dc27f850500fa005c00f8081043a1dcc43484e70912121c0378c170aea04e419882b50556031a41bc0871a1220a227fc0870cd20f0423e84ff1c161dcc43484e10e9a20dc08e885d00de00741dc483789fe0f0470580870cd221a439c915502aa04ec8a98ee1060e0e8c1d08237106e3b0c7ee81f71cfb41a440e4e2f9d860b0c7224e0b9a123b8242bc27910ca215a684c3c51ded305e3f08e7d0fc5303e3898468860f3b0c1838e44902f240c40b4c0d9dea1d0c77748f99dde048c72248cb85660cc244dd0ff201121c677a867b1df1217637f811d096e0fb464591a090973f3433d8fd090533f343378fce86b30d0c1ac436b891205541b5439d834e07a2076c3470771029e3258655004640fa049c343008a0d6a043c15b10520f0c04380ed073a36c48c2820d07860f146d983c11096369404984ed212e0f9c1f1917f0d12029a425c20d07860f146d983c10742145c850916f07ce36041ba8689211a36ba1ced185073920be4178123024a343a417cd1d023e34d2401c25320711ece4fd8a070f26280a1cec15b010e142c0768829078a0f043d990971c260f9c1f188031b7e348c4258da90e7e0e721cac03707290e761ba802f072a0e2c6c24395873e0e741ca83fd09460d3c40ac89b11ba21b2401c15b10520f1404380ed0f660f0428583e70d120f8c709909707420e54106882f0276200c30d88c91202205442580a72272444c68e484b88fa04d403784b7003a10f432584e0900745ac09a8802905f08341e0850b07ce1a241f18e13212e0e841ca915122d6186c46788dd10ba226c417832b05f20b0405391631095029e1ca83a1041a45ac30d88cf11ba217444d882f06560bec46589030ff20e7c251838b06ea21c468b8d830146029c02481df00c921c61fe908d1a41212e69a82c31ae120be1cf83951b5a349c25183fd07163622404c47d096d200e39c90db22d51ece28583c107420e741ca8dbd041a425c1f18d2506ea1ecc6d5847d214204d46c390db096e00dc39c83f910111ece1d0839f072a1d0c30d88cf11ba226c25183fd0716361a076d18501d90dae8d6811481db056c0438829078a0f0c1e087b3100645ec076900d1d060dac8bf8129204e3a74195873f105e020409d911105863e12417c215232e3e12076c3c3078a200c8bd83c107420e541068e83025245fc42580ed0c362324465890112062054417883d07820f9c344917b22fe1d647418129212e21c4040903f0276052c0b28023009a23e41958bcb182608c45a8912b183e1e4c611864b18171cbc3c048f99d3e444c7184871842a21c4195824b03be3e0c8ac8e9a90e33a7c8ac8f86909708341e084ed02ce024c04090111d220854195873d232e3de2423c7430c35202689d861a90070f041d0839f072a40941068803201e1d0c049861b09da233c46e889b0946425c1f18e2f07fa0e2c7db4803841a0f048b7880307224082401c3c122de0dd41d0908d21423eda3d9c15b010e0f04285814d010201f410a801700421ecc7b3807107ce425c1f181fb06ea200c10e8e130caa1a241098c4f0eb241ec21e838b089611240bd83270666421c15581b50a662024423884b0e7e21ac0ef8f89232e3a82435cb8316de1e4c5c348519c660ff47dd484b9d5238ec8158fc31f1a0b0c1fe81df1671211e1ce83951efa3eb474a803322b20d448d8882e90130e841ca86191196233448188f1107a21ac12588090e86024c1ce839503be017402d8a9b15320d443c98fbe90130e841ca8619119a23c4435839d072a077c02d83511f55200e0ad80870782142c1f1814d00fa005c1f38f670f66012c02680811ed20f040ad80870a160f8c41483c51006341c684913302f6202407e82949007056c1e080870a160f9c349807103f6085441483c507420e5440187430c36232c481883d108e092c0ef8ea3232e3e2a423c15b0782021c28583e3064e05ec11088098646112c83d480387820f9c34983e306ea))) (q (q (ReplayFast.packedGroup 6 0x493e43a887aa49b10dc1b751c3807604b4037512f88fa04dc8e140c9811e03248978074a49706b413352498bea21e2923c7730cb9488e20c9222a34b0f4c8d252458bea08040fa52438bea07d2920c00f03e948fe097806ea47b0a7c382523b852208828ecd1d92473418c82a5237877a0d3a91ac3891ca948ce3999216a4630d141c488c6863f1cc418f877ea45f22a443e522d863a04628e5c037239548ae246848b2453154c2b186c4a44f41bc1d552258822488e1c08358a44315840da521f90ea206290ec5412099486e27d84b4a09b17cc82650778bea41da90cc3c710a5485e18d82cca42b023c08c521382321ccc166521188fa12d22a7c35906b6153c8c2520f84fa0572906c4770209462e07d918aa41717dc0fa520987b601f2903c04b009a0a5281ec3c52079221e4588886911f0fac2148405110a223a902c31f0e620b32901c41906b1480601081b4a3e70d148f951ff80a60a528fec5f920b547ee0e282209cab0f4c72a51f989de126a164c55b11410b1e16382c902f102660bf81fd032e02643f451f78b0e17a28fac211007a01d28f9c5f919f147c620a80c4a3df146425c51ed8bfa47ae2fd86c4a3d3030406186ed04cd479e375826ca31f0fe41a6918f0189479641486c50bfa0ee28f1c5f710f140b61a183b8913717e41e986812059024e2b380928197226c13440c58196006406246258aa6158c1aa8829097618941dc51e189161b128efc63101db1d443a4882901da1b128eec31b10c5472e1dd91caa3b70f5403f51d986ee473203dc13b00f5475e32388d711b220c443a88ab23ab002c1b451d382fe41528e8c74b0d89473e3a78630a39b14f41a851cb87fa0d3a8e4c0450ace0d7a8e3c31f0e621e12884c559221147062938590a37f1ed43ab51b1876218ca8d7c07d00960a528d6c41906bd467e40d83aaa3370f64273519788ee220c40f8104a30b103420b86c4a3070d9c1a79181a09e219a8bfc53d06fa0d428b6d04f06d145a63728756a2cb084c03651638a8205fc30e918703e9443601b910c87e30fc404a515b8ee613828acc0f9181f147c60751558112048408240e381be038c0155121828a04644319120a2a704d40394609877e1cec33d861e8c0f0ff401b83bf0c12181c251881520e545460bf81f4a28b161c1b6514390ce11cc429513d8e5e1b1282dc3d720b544ee01a819f015a14cc1fc835ea2730efc39d867b0c3544de219836c802b17d40bf8015110544be06186eb035a0abc133512587b64582891c03d00dd444e1bc834e80f7085403d510ba21607d2886c619211641ca885c8391105440608e8072a1eb0e241b84551830e1542876c51f08cd42f60939032a17311b4441509b830a00aa846c473020d420639d84a29fcf049c7f3507b8aae15a436250798912239a839c3fd06a503de02080f6a0db410c23981090022214a82bc47320a30224084503d8af20da281cc369206b191c46f8876a067023c08a502f8086107c1af502d8b0e1982812c3d306dd15462a885850a613f9e04780c29cab161c1b84e1387aa013c03e490987b6471a482c3d9235d240e37f903292030f6c8a248f1879a45fa477c3d71c2523b628d912291d718048b448e787ae44da46ac3db233d10ae37b842a91a31bd446848c787a2231a0f9c06903e507e603481f891671bd481645818dea16022c1c6f50b0515f637a857c8aff1bd42bf434f867e0d3a0fbc06903ed22ae034905686a70cfc1a94351867e0d42214c6f70851219637b903c8e0f1bc4383470b8de21c2a382c6f10e091c2637887088ed31bcc3b4476b8de61daa3b2c6f30ec91d9e37987668217019c085410380ce040a084c0670211041e033810686d30d041b4410580ce041212ec24d04b90d9e1a0836690c7094c72a436b87b20daa411c8651045204e4328812802b218c00a486190c6218241cc863107120b6431882c903f218c40f480790c6201a43cc90310f1209e4818826912722ac449488991562222458c8e71165228e48288ea9103241445848219212208242fc8a310bd1fa647887e890eb23c443a48539202214a3f3c9010fcd21fe48088d48d5323bc354487d91da1aa21d5c87f075521ee43e83aa90f321ec1d5485591020eaa429c879075509e642a82788fdf214c13c40158fde00523f5c7eb00291fa63f480148fcf1f9c00a4fdd867e0df429c8033109f0ef44274fdb8dfa442a7ebc6fd2219089637d82249f6f0aec880435d86860d727c6c5c321793e2e37e90b89f0b1f0c8764f478df6426a74dc6fd20f107be37e81ee9d030df48394373868a0dca1b6c34506d9382e1a2902e8efb1bec3be4a7d854a29f2168c25305a11e1637d87848eff1bec3bf471b8df21c6a3c1c6fb0f05025612b809484d3094413445938dfa164a6e2c6fd2069165e37e85968b1f1bf42c745918dfa16422cac6fd0b290dbe1a2836e8a630d24298435786860d5a1afc34306bd0d6e1a1835a831709540c544398dfe10e210dc3db04351ade35b913c91bb0d0c89748db8f8e43d2450c3432101133632484cd11b6237445040f7852a03dc684c25f018133e61e983b8905312044144ced875e12da46fc8a311bd30363b08648913701040d9485d8be61922427c3511097422c30c48378dc61d5238ac51507cd05e613c86a920a2213a043c08702f21c5442583c31ff2) (ReplayFast.packedGroup 6 0x15bc1b85355878a4cb281ac3c5206a4cb29a9c64726a320e4470534f8a4e163a9a6c51d07c54c761e4931c99bf019466f80a8a697013c81f43a58e7e0be2008c3a500220e9c9a382c3103a4d2683481f8a68f0b0c0918108a68b0ab41325315809e39522b2c5f7262915562b285550d89133603e807f027608542665343853e09729a0c24f0612215a99fc1bf267b14942c0533b87b6013c2c58370a6731a3c1f253378bea49a299ac5f92546302c1dc533380ce17d410382c30756215440d90690212003c96a53078a064c1a93dd04320ea041c0f9813b24f54cc628783e0a65f0f24287931ca65b01241b4532b89fa0f8a994c34f102a126a993c07d02f6012c0269132a64b146c1f4532388760f8a74dc5c11d354c861bf8358a63f19a41f4531d870a0f8a98dc14d1c251a861a28381118d10260fd807088071024350840298570a74615531981a6219298bc71f0ec947fe14f8706a1db1c4c876405180a247fa948c12f25214c563b08644a62723fc3845311807e0d7a987c3c506cd4c362d88708880b0fac2024cf9868a33e20bcc52502f14c2e02783d506dd45161e99144a613220447a5201802e4802983c3cb07c5432e865825ca60b17840f45303879e01f2980c6cd0e0d4bfe26b8d63864a1e0a5cecb9d1ab2358c29c8d64973b2e7429e85411b6d2e766c2853b1b052e6e83d8b99808a0d7a5cbc5870cc2087c02790f4972b2e545d38b9905a62e725cacb9517360b7c5cb4b9585b20ba45ca525780d2495a972c4c3111d02ee05d92e48c3f006c03740d781b6035c01546178c2e0e6c30f52fd83b6096c0cf52fb8d064aa297cc82b032d4bde8d98104a5eb410440c52f386a24bc6831819ea5df153441452ed8dfe1be423152eb81c200aa974c0d5256e05ea973c58b06e54b96376826a8d4b4464379830f258a1a9485a52e3882620a2354c7f30d514b862608864a5a344644524e0b8b16382a967c37d06f63e3a91ec6cf2479238e47b88e2a52b1bf437d865ca4930f3434583e0a32b013c463516180d249227a7c72b01a9227e44f8eb69e9b046494a81149e8b0f3c1f14f41903a41a40fb4f39803201ba78fc12b0eb92b2628e83e8913f227c7a081351592084c0394ac9913e3d0409a806f002e2b2443788df1e3e358c79c83cf207e4aec8b082150cd21a14348814d1e9a3d3c7a283c70bee303244fc89f1e713d2e82b80ad05be128a794c7430945396e1c58de9807e0d6244fcac910ce410c44f8de91e5201bc00b8d63079e01f409d81431cb63cc623991549e532b244339043113e37a48ca812925a2396a564c89f1bd2465479c8f3107362b247a083bf07763d2c794909f20fe04a40fd81e91cb63c7c1618d6320ae0f3c40e9069257e07dc7a6823104721a149608c4f167d2b2679c8f31232a04d4850806f1e52005c1de8f4b1e3e358c1e7807d2576050c0a6814b0d0a1a4472d8f45189e1e0c7a68f4f05861d845644f319e6214741f183cf1ac53cc644f8de9005e0dd49708f41026a145c85080731e5207ec19f834f07f20e1495e84bd1e620ebc241847d2576396c7a286690c5a019c1e18f4b259e4a62970c375113e37a48e5838b1e514b7e40a84a2913f425c75b486190c2227a96ec14f02f54b6e28e817ca5b30d3c40a849ca32b465408e9092a32b465475b52d7878e4a628cacde9023a049408f8f411cb6120c8ca80192243448408a52d58bea07e2969c04906cd4b4682b82c31e3d4b3e2fa8f1ea59b06bc0d985d111d14b2e3658702a59319440e88590a58f1c942698f468e5300ac89881cb05291c9e39387290771488e0219222a58b0c3c3b352c38b3a22ca960c21d0296020295fc21703ed4af609a84b6a577145c1f352b98d9e1c2295bc31322f14ad60b88334a3b7013c8ed52b38e3e1d9a958ced50e763b6a957cf0d1e221cec77e52ad8f6e0c8c32a82249863192c3bf4c2d819e30ae05180ee81ab043c06a4b5b98562d7c5ad859d16b130ae61685b30b5230aa616cc310b4230b2955c7130a3e118a954c5f90c694a9e3928780a54b1a3c1f0519188da4642951c47d07ae0ee293bc34124ed4a862bc929f8b761fb443b529d864a1e1294dc03d22914a6625b84bd08d61ce494bc8531192186a916c3b10ca7194c27083250efd07d60c081c103e940ce9169032a52b0c7443152738a0e49ca949c3b70c654a4624184b6a51f00ec09b8074a51b108c8ad528b82520daa944c0fd01ea0a528adc3d722b54a1e837849aa50b049c0a39032a5071be42f351eb8c7218cc39391eaa5030f640a6807ca4ff1d3c28c84b9076e18c293ec6bf0c0549ee10a8080a4f302242398014905b20b44695277a07a17cc927527582fe066a939c3d909c549c62398878a4df141c27151978112465a8cdc14d233546961a291a4909f0cfc29c8679109d484e90983b8a4db17e4331524b87f20d3a8a5c1552295032601f80c8a4731bac925517f806648e48bf519fa33e04228d6c03b235949ae10b9240a4d319e47ee52678e5645e2931c20b24c5499620c838f06b1476601c91d8a4c717cc92a921ca483019c2fa8883103e20e49205261a0c6066a83bc20120ed497e01d8070a3c70f148f1525d82ae01f292dc817106249069208104a4b3121c2429228a4af17d4100861924ab13a442a5253890e0ee21a9c0390a820d4a928c5f510a5)) (q (ReplayFast.packedGroup 6 0x4cca8c3d077230e4912a14c31b044150062fb9400a84f137c3ef542586460c543ef415787aa055aa0ec20b09d217d4a0e904aa847083442351bd87b205548de5421806608040ec854124e9507e1be8ffea0970804825541da0d220ac93a823322a1500ea0183791dc1506e2fa9275105a187294bc5f30cde4a5a8b8c20d0cf61cf48b8861aa817122427d940b240a139aa0cc3791f99505e23b941724ad504e10585f52825505e105847700ce17d40bf93f1282d498e19f9262a82f2094885823324e9469e3b991a6837307840dc5413a8265012a0ac12f090612ea7b2c0390a824874416819a9cc317cc19f921d280e23247b293f11cc1501e10b8201280d504e8c39150a82313a430e540f8ec23072a06c7130fbd502e09781178906045aa04c51125c54fc603393f08b134c541ea804f06e216249e55407a416461c90e5403a8064feaa02c54104161862a01c3d506ea013c1b88589262a4f2e70993cb23b5500610b8646a7ff0c5c19853fd86fa0de47e5509b825a426a9fdc37d1de54b8e25c92e309794fe61d784bb089e12e29fbc4db06e54976025925c82af1bf437f804f06e503ce8e591b31e6103a60258157086a023407980e8a7eb05fc930520b82fe482a9f9c3c525a54fc623b8852a43311b42fb9218a7b301249ec53ef88e611b4743411984ae094c08c53ed8a1e12e29f5c50309cd478624691e0a7d30f241c283e4a7cf0f640a68080a7cb007401481aea7c71ab435c8570a35f44b48d753e18dfe039414a52838dfa4a0a606c3c718194f7e3718570a4c300e4930506d824641b297ec03525f9153e1c7854ea2c708148b1510d877e44329b3c1ff26cd15961e38564985b0a7461640c981924c428f1c06923c5181e1d48606a68f11cc9a3414f8a1a053a008c01300214c36365930ca66f080499b52b585564ad290ec3bd243941ce01b90728ccb0c5c332539d8b364e729c2c30527094de61859378a67f168499f53438d9e4d0a973c3d325cd382e1e98e0aa4cb010c9324353877a0d4a95cc29f25714b061ed92c0a0f3051c83c50578242415a468c5a111a1212e1de884b06a102ee15780baa7bb1b9c89445518bfe15427dbc6dd1f6d4f6e2fb81f88197032c0d84cf9890633e29ecc37720794f5e1bc8350a7ab0c5411353d38dd615aa463c345118d43be877865ca7a300fc03a53cf8a1e3d1290ec20b2439486e23e921aa79b13f41f353cb864208829e4c55d03654f1e08a83af00f94f168208832a7870dd47da533987224ce29e0c433071245129dfc04f246948c60279230a6970ee4708c3471c2146e61e691b889ab0f3c1c2804f2696135470983e506e2072c190865104411d7600c801d0eba054c90953bd842218da8a5c12d2295447e1df8899223e12741d48618a777013c35053b9871a45329dbc34108da0f0c42953b5871a41629d9c4d70f014ec61c588a0a75f0dec93b43578a660d5a942c48925094cb62bb932ca08b1a141c59044a75b0e342ad835aa757147495253a98c5622829d3c37f07920f92930d26106a14e9601f841106b14e8e1e583e6a74311b490c505386f640f2668c3cb19a119960b490528cbf19941d8865ea33f019c16185f7233d426e04781128cb70d14029909a8caf195c32d83b8a73f130c98c539d838218fc459539b8d9616cc9ccc2a70e094e5e1549300a72b0a9c2db870aa6ef0c2c9bb53938a3a0f9a9c8c0d101dd4e3e41587eaa71b0aac9c5c6e704cd4e266a182c31a5147fe36791fea70f0c8c3c153858f1e4e0e38f8768a7030704352537f8636198a93cc03524f14df683a904303ee07cc1d4800f02114dee19192a6a6f31c8c3b4426b855a1bac0d4826aa6ef1c8c2638768a6eb0c5c19a5373856209a29b8c2b10dc2099a9b7c17f032d4db637680bd219d4dae844887aa6d30adc3df90ea859f0ad40b682ce829f1dd40a784e6a6cf11cc16193471cfa45523d8c32b0e7e1ec29b2c17f11554afe23e83cb257d022e04580cf02094d8e027802aa57f13f427343dd87ba36128cac47305864d1c007927a9f830ed43334e75868a46521eec3dd007a01c403781fb023a3d6c76d9149212e04a47d68e031cea11cc04482c3268e2074834885f22aa3f041d28fc30d163e8a1d2c32b074945562fb92be87bb3b6c7d183dd1f6b0f3c9a64cd385220792668c50b07c50f761ee8fa289ff0f6427f4a6b8f9e05f21eeca6b1e563b6c1ee84ed06ea00c40ec90970412380c66880eb070a0e447cb8fbb009236146698fb502fa04d47d64fb581d613b4669817b0276050c0a68e751f6a11dc27791551f8620643458875207a3f02669c32719a640fc040801726bf05940374cd3868219a410a824b107a20fc4138f5b013301a404c4cd184120f742768375006207643348cd11b0a0e141c88f971f76012403287fd0fee2104827903d1f821a2c7e1935f1f5a13bc7da814d0102334c0bd535fa29204d400b817d207e334e1938215049533461ee8375006207646688cd3070a0e447cb8fbb009201943fb904f207a3f046c2821b25824a22535d3051e56076476d8fa31b0a0f7c84b8e0326be29ac12d8b2b26c30abc132535fa12e380c79580eb070a096c5958265055609b414082b102f61ac43768463029a10e289bc3d1226d41b603382c30bee41b29aec5d306754d6e3709128a6b305bc03753578042) (q (ReplayFast.packedGroup 6 0x207c0828e15026201b40fd8f6d03030b0c8aa40c1827601e40fa818101e6030484b8183877a3794a228df0818304ec0c080f307fe030410a8473029a0ef419f836902ae336c6778cbd078608040c143ff84ae0ffa1b4c0c1042a00cc0c08473043605340a5813b077a44b494483690262097c16380c5010a0fe409192f7069d0da623980f3077a0cfc70b94471be24efc1008e070786060e0919240818300cc0c08473027603cc10d83db00ce05340a583bd23b601fc00f83ff084e0da494484710262030c06083f9245e060c1a7447180660ef419f8e071c2e37941e18541282e37c2213d09718ed0ffe1288c7501f204c4060436987b601fc023801f23b6086c8a48143029205340a5813b077a0cfc8969289058e381c70b8df1078617d48b0885310e623241b485770bea00cc1009337288606e423891390a66518470f42c7826234220c1c17d10da13b4091874322b9060610d863b2292019c0a6814b077a0cfc6758ce919ca339c7f6912d251211dc14b803307fe08547b685f504024cdc23c8049078645844298855221621cc4339069030606041b3834f06a207dc21284270daa0b1a1ffc0332292339c10d8ceb225a0a5c0a68fed07b605240a5813b00fe007c1ff8e150262030c060806d01ee0fe412c81fb1e6a48dc2a081d925e10ffe1ed807f008e45248ed8fc719ca33a47b68089078611dc03383bd067e17d48b0885310f6220c43988670fd2207c1b3834f030606040858425084e0ffc163407983ea01e400b803d278e3a2c53f813b00fa0f6c802918128ee3fc253fc1f500f24f1c745803b1c3603cc8bd8ff080f333d467981f51ece45247458ff128fe384c7e6948114fe40148c0804d00f251d470d80f90262502c0ba8315235d51d61e283bb08e6019c19f91cb10ce51d442951819c263f341dd92811ff2425c8c054758bee3dca53fcf671d1645247f89481077633d467983db043a086c03e9289235e3dcc0259189200e29fc276849d28ea386a53fd07d189e1d64161873f14fd52067098fcd07764f9c0408ff907b6425c80291819c36127407991cb09864602a3fc1f51ece3a2c8a48ff1027603cc84b8e1aa30346049f9547d8cde17cc8e5908b284551ee89a8616820b022408f8104a8f311340bd449da396205424e53c7802e00640a18129278d51de1099152a8eb04c4a055469842601c253fcb4100ba29faa05c07d003e03041558174893b11cc1fe81210939462628f9188a807476c9e581d111754fd60338473252d4e86033928d88e651a292ec6ff0df61392928d28100420f6c92e8507029a4b040bd922f036a078c0dc83330d661af43ad91a6a45f086c96083db04a20aac8d74c89a0fa32228a5c20d0e86185a87ac2170bee05fc88550d98a7a07f49fa487990f2235a646c06924a1322686c817a97ff1d0c09184a091770f5487a482388464aaa29fc7bb044914de239933288f70c54199446f862a08820fad40303e90fee1de8351058b422c30e41f5806611bc77a83bd08f63bc44118eef1d863bd43a1820d08da0ef46468c8900660cfc03485f5266e2ffc77988c910ce508c30e92370cde14fc29b83fb1dee4efc7708087009221e442a887320d20da40fa88b31176228c162823903ed44be2f993a09047208c8418dd490473bd44118eef2396219c7618bff877a0cfc03485f5266e48649db8ef31dee4efc7704823807a48fc0378e45023a208c761487d86563be2411c4771dea0ef419f933726663bcc1e38087277e3bda23ccfef1f8e4efc7f94471877a0d4442588670cde4edc70e93bf1c0d11be77a846f1baa44bc777914b1c8a11cc1de833f08e2021c47c93331d8511c69188ef3266e3b0a237cc8d19120ef425f84791dde472c1fe886f10da13a4837820d0e86049425184a5075211c423791390c3a13dc29f8537245d02ae8e5886d20de2014433904307fa0ef4090808908e603cc82b80ab093a128c04583090e7604fc27b8823115911e6a0584791c8911ee758906b0a8221bca0e8ec288f3040403384fb08fa323464483bd00660cfc76185f504024cdc161811f1de645c49188ef91dc2021c389933308f211ec43e886f10ce41a494691551ded21f624883bd246e0d441fc83ff0a6e12d443e87f5214622a447984f90e062ffaa05c3d9281551ce2f983c510a551c62f983c510f1502e0aa940aa8df1f6419b546d8a2212e2a35c20d28d31d0c94b546786321e0a8cac12323294a36827885308d64a3496954658e660b42a31c11f20a1518634387130bcd517e38b82bea8bb061c298461b8bea080430d521980d248628b8c32b22e1516e027843306e5516601b884ea8af17cc30d48eb91d61b1290ac12d2429515645f88faa8a7228c45d88d0a8a30ef479d8f75288b41ac01c9444a89f091c500544d9d1a3dd47fd944b88ee4ccaa24c5f30cde50eaa21ce1928863a22a23ce19230e37c2a22c86f0a825072a21c0f31fdd461e33c9186a4770a3491d544190de13a430b519780ce465aa1fc6bf0ad53ade2a085391d6d467e23b919ea2c717d48b1543d8a82212a7a0cf41020550ee01c85410416212aa1cc25104aa06d2a1bc45d08ae12d2a1ac743149550ce0d29344a80315e4a0051cd80724732a18c0d9052950be827903ca85b17d41029150a30f14e42fa8201230e0014425542b8be6212a922c4730246) (ReplayFast.packedGroup 6 0xe7e82183bf040e0e7c836459185863d4a295c52b0b2145761df853687f745741fd8001285e23222b7c55925dd07be0f7934f0ade06ca9aac20322a119163228876a0a710441c78de88ca70ec427d842f0ca5237e02490528acb237c2b25279840649e294fc3790a7a15e40ee929f27b149e616193daa48701241e293aea25b0efc896475da47e120c097875ca3ab15e4335837b03ba14ec94f935491b30efc034927890eb1b9c13646478be60f1432388d711b220c443a91d5248516f63f685bca6a720b430c4e7d9cfa4142905c5f726a6482a9f8c00b20794f7e4c9819313394f6e0bf93daa5e3081493a5187840e461a8b2c039040a45928d8c53323612ede1a483b50c6a4f7c3194bb5976a2c1c2d48bb6a39b473429e92f0a3d303648f453c78e921d44313934aa1e31ac48784c9d993a327c14a464591be19129dfc0d902b942c635a90b0a6d71abc3014a89875207e20e7c05d151102a683a915080b31ca40e782948013065c004805901510e7e161839e957b0ba455e53258e4a4bde36d8756873f0e7c1d092d58212003c0fc529987220f2c28192a4a52f204c07752738e7e4642404c4fd1011498e3a286c4a4a30c64331524b8dfa1be42f6524184a209540d751898792462291ac1dd24e948be28783e6a1570f3c8554471872211c2908c39123ef140c1f4518b872241628c4c385266101b6128806ca30f0b0c96a800f020546061bc8fd09fcb0df47f251658a8250b49e29274a2bb17cc29c866b1095049e24783b881ef049c07b466d8e7a19b27f2c3791fc9450e90c88c890f7051c43d512d8e7619b2674c8e903691c662c3923507a6451467485ed0862157c38c91a121de014287cc3ab20e341bc2515001a286472a794c5170971398637d865e9a13150429c889e81ef023c07b4ac987222b22677c541288241aa674c38923ed19b63369456980b1e3c3c48c0499cb1be437d87e299b717cc3358fdc94ff14841f448bb90c648143f0487b88660f4427145ef90f61b8c2f7487b8bde17b4293857290a70eb41f344c5882643e223cc6930e2911c6349932484c71c3c131841b0ddd109e27e921087ff0b0c9be43fb8be619ac838439587fa11b479443678082462a183c3c327e10b1e3378679200107d60e8859483071da496884f4820b144c25e406d85560a52012c06d03ea00941ba80ab020a0de412f8e78820b04141de806d03ea00941ba833f03060de4163825f809e097a163cfc7010e49147b0418381560dd48a484ff002e00f41bc818304bf0f541b891db03a24f2a0c1c3bd060e3f3c7308f2e820b01b4012941f28320306027940280db07d401280ab00da0df41bc8e89277e39e2036c02507b601b400b807d0182097a036c06d004a04141ed81831c26020410a83791e5e3d84a1093c52859060e0fa914904be0092036c02503ea04141de821b25820f6c19f803d2292097c709807d003e012c036847302460de40c1425f820a08341de863b067e04ec1be837908f211cc0918183277e476c7b8821507464cca0c1c2c71ec10416a0f93bf283102ae9e38f6680f30f1c9f8402583ea01e41de80250156041400b803d278e01f472b83db20d615041058e8d10de13a48264105815601e41de81f51ece452474281051d1a51f484b8dc6820b02ac0fa8f6722923a140128e131cf231f463f8079077a0f6c960821b010201f49448215009600cc8c48e631d1e01a42fa8201230e19ec39d913907f63a24a1d88c90a66395c9db92511d0d02ae0fa80251c2601e41de833f00ce041400b802d007a00ec940807d07820f6c238818308e60ffc05580f3093a472c2618867209e4fc42f992d31f9d060e79a94491fe5041608281f5004a384c03c83bd067e060c23981230e86019c043820d26664a5c7ba4183a2923fcc1068e131f8e0f142f98067077a0cfc7b682c322aa20cc834887510aa4fcc2358477084649cc7f6410583ea45240128e1300f20f6c03e804704be04141b38183026245921b3c3bd067e00dc05580f3093a472c26184c510ce413c9f883670bea3d82082c3bd0209097e0fa802507b601f4025801f04364b048a48e1300f20ef419f806d08e6048c12f82c7810e4cca12fc3bd197a32ec9448295006646241638f771be202ac277849c80db33ac6738f6d25120a542fa82c323120b1c7fa8e15023e45c2012c079077a07d40a1806d004a00f412f4025829a050c74383bd067e4524742846d004a3a341e38743041a4a5c0348e62804b05340a18e8722923a142368c7d18fe05240a583bd043644b4012825f9cae41ac01c854110de50747314025843645247428c7d18fe0ef473180690bea08043a183951b8e04c407b825f004a00cc99b83fb1d1214cc0dc81b4872b0cfc8e58125072a4daa036c13b00f201b401e803b084e03cc0c14427884e01b2238c51322a607ec09a945100ce0ef419f85f30cde50ec79b83c727e24a64433924a884f00f403c83bd0182041679a94451ed903068bd81f480db07d40a6813b00f24524060810501e601b21ffc3bd1c2e379470e83c724c501b62398067029a0ef419f81230e860ffc098806d03f6019c0a1814d02760ef419f842707420c1c02791db279608540e883a3117649a47b84427a52e51321ffce171c3a08341b4c3c7252d041603383bd067e3fb47f984770be60f1c42a888320d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0aa88c72b256d543e157831304d21ab416641c788960dc421c41c3838e070a9c7c17f271e49d2a86d4731191542e3138758aa13195411055078c020ee2a82c73b2321540e1e792baa2031474a3f460783f644043035501a1de4a9aa7fc1a5271553f615c94fb8bc207b20e1c1c3005551de36585ad0e094d3e0bf82c328ee0bdc118934f10b553e6396877ca9ef0cfc1dd9218a4231a2490843e18d0a0f820ccc68d0331498e12d8004a0cf0f6c83346398a3215363a784bc833f1dd419084e6833306648f6874b0ab218e20ccc6330c6a15642a69262800b067c0028198a9eb146c98e54f3877e11cc03392429ce73d641618e729ca7394c1618f18a9d353a476c4bf397e60b4c60954f18d7e1ae42475235806248d2838d071119d4e4672082c31d7d45d68ba8e4c9d6f0d2c75b94e91e1914be1549390824f00a40c586bf0d7214bc09354ef85a6300aa76c061180d53ae2d28b769f270f3c7c9903e988b53ac6228b750b3a2de2622c5b30b523112a75c5b70b4616b45b954e9a9d23ae429e8edaa9d314e429d8eaca9cf131c86254e58b9a3f6aa71c5b529bf064c44f45098a124e8a977c28b04fa0792846d09729ca537c84b94e31e1600ec23690911d7a07640188d5500de0f3c08e812d00e239440fd94c91d9e05fc008927b104a225c93a853325de07e441a881b211a04ec70980811dda08541e1910b0776539a977c39b0be217dc78b868528fe18c427692eea9bf425ca718f0b1e2a420c78194e91d7a35541df846d212e00ec03783cf023a04b40388e5103f63b3c00885f52666537c1e186690cf23bb41f283871e2153a601d818d28d1539e9018edea9c7425ca7194e5a1063c0aa71d09724063b7c01d83bb29c601c484881fb1d7a3b3c0bf917f25323c42a71d0971e2a480c76f93070722538678893371d9d52be2fb94aea9bf11cc84b803b00de0474038909103f63c543a182c3077e186ca6ec81f11a552be33994aea7a34bc4416904aa6971d243108751269540be2fc83d720592376331865d03a2164a312c03b09a9107e46e841f205e04dc9e883af0c4921ee283848910f5536e1c59306a96700fca5983d724a551868d09460a9b3147498e54d78d1e2b22a6ac4132435494e1a192530a9d40de10e9036a9a70634a68c21320fd1fee3fd8064a99f138c27284872931533637484210d7e42729c5c2ad27154f860e293e0a99716b496554c99d9e0b0c72852c98b8e4b22629c7bd29313066a488c1918a630722dec5bd10ed531e0ec81df113d52463af9490a91f1e54a47547f879a51fa1fdc37707f52ede1a18bb684c7157c131430786820c1a24ec3bb09394ffe0b293fe819304b406451e38682478aa5ec50129794d960fe9364a8a70adca295033811e40ca910c04524412e3636c8b8ca79b0f2c9e65073877641ca5cbc3d3172d13361e384cca31f00e48c746258686189200ac0690029442e034910a99bf00bc66f5277878a49da927c5f7249e237a2b2c8df0af2159443b54c58e5a0ee2924c51b2491530e1e491db28823a6c1f254c1888e13aaa5fc04301f210647f354bd88fa4af2a5dc0f900763f9aa5cc50b274552de1ed821b258246baa39c34128e539d61c28e74a0db153483654b586a2205425054b38c02153a826c5f324aa4132a58c2110c6543660ed83bb21b152be2bc82172069449e1e69126a7534ea41f454ad8cba43bc60554ab807e4eb2a54c6910a360f82a53c689159152961e7934ca407010c90154a3879a1a2495d54a1870e46e2a4fc391279d52761c593a49d37194474d4a7f8d2629faa4dc6ad0f013eeea4d8fbb0cfa3f0aa4dc67b0cf23efaa4cc65506461dfa863c6e3218e15caa4bcc531832524e6299492a923525c60c8c532921525e3c887990f16307aa4ac321044d524e3d28c5498a71eac3ca8c52a9231e443c48c1a98a71e8462953e186424f82a47c7890f26304aa46c2b308f5522e3c887991749480e1c59202a69b0e2c9a6452b80a614aa8f7c74f23dd51b63a7946ca91310e423153d1a6224f4431784baa90f48a445051c1802e014c8e0835aa90b18ac1f254238be60efc3379422a6570f2c995548382aa139a207c40f28c152062829114a8ff1a141f3547785864df4a3ac85905ed14b60e6852d0b2543d60fe90f4a627033c9a09312a8a71f542e8871a971b0a74051825c81b71bd4292945281b3036406d807c845b2e34582822d16312e36118823d17190fc62fd853081bf10fc22a836e8163037c08680b107e151861a192a2a8a301fc190807c87eb1d3c97d40e187ea038404a544d8a1e511e1e783e6a5ab4b54124823916294b5658e82351699207e40f883925a95116189873691cf0edc09d88e6a8870eb403f5441809e0f541b851f1826603e48f8542f80ce02240bf87e910324d1a005c48904a6095c00545ed8712161c2f6542183b64362a0fc25504a200f410881aea6c7095412b834526c504660958118a83317e4951541781124d1a8a6c38f2299002e0a3811a8013002c0044cff98e2085c6304cbf99fe085c65f540b8f0a1f6aa01c5930ccd4fce12982510492275c9edc2d313d94f663178572a75f0b9c5924be385d20b645f1534fa082065a898c343007e44c2164c38f0591488612a825124414bbe39c84a0a37b12248de4ac395a20b7c561411989060462836c55923c9) (ReplayFast.packedGroup 6 0x7b42b694c716060dd40388b8b0c5a0cac58d4b0383062acc347827b050e07b42b694c703062acc347827b0d661a4438d86c1050e54eca8a8b8f1a0908b60c180551f6a1b0c1448537030601545598b4308720f7c347827b0d220a1435e877f050e07b45a7903f002e15b4a638b9115f208b45878b03098232fa5c8c3cf207e005c04081430d7a1b0c3118f932292123a5c7c2850d7a14dc0c18ab30d221dfc3478cc11932227a2b6c56d28712e2e6628d05295e338a5a7c287050a14dc1104b43850e0a1459dc22127cd2c8e29d93d09567060c02a83cf0a6e1b0435e8287050a0a241108603207e02047c9801700de04445918b3b22922aca59dc05503060f3c1428537050e0884040903f002e01bc088811d08d604ec9e586bd0d86123c0a68c83194232446438c79077e0d041e2926a964701540c182850a6e0a1c110903f002e01bc1e7808104f61af436086031f26044408e846b02764f2c33482891a0e32046618cdd042e17dc92d887311ae237c68086931a16303467e814d19392c6e12982512a652c5e3c48a069627005c110807e956711f40ae456d8c56490202acb3b168616645a78287050a14dc11381830d7a1acc13d805518de1a440ef877f0e3631cc67f8b2317162c7c1ef87931631015659d8b430b3214dc3028695169e0a1c142822703061b04359828904a609442b695350ad633fc898805506fe077c58d8b1716222c4c2d382df05a62acc58f456d8a6e18142cc86b30d8215b46388c5f0be647549348c65172a318a59dcb4f0a6e060c35b85c90b821a3c6388c6f2a6a228459d8c5e9687060c5a1869318d92d0e0c18537168631b25a7c28704f62d3c0f64b8b971e2e445c58bd30c5616745e74b918b3e169c5c8862b17b12e3e5e88b8f17b618ac2d88bd6969f14dc0c1869316871a3c6378287050a089c35e86b304f60ccc3aa8c7306561cf467f8bca9677318ca038c608307319c0c1828704f607b40c18b43050e09ec2ea8b3b03c92d0e143827b29f52cee84888a1166300946654b2b8c5a1e2450241838306077c0ec8cf1195a48846658c67283e009258ac25b16652bce9b28aeda2ce092a3a0c18d0425060e67d818319161d04129825115da0b5c9d74aed84a6094455282d3154d1d0635e86b3232604d43ad41838a6e33ec34b8cf3162a060c3a08ab38faa1f1c5a84741962a33ec67985370d2e060c2cc87870d7a1acc1288741164e2d445a787cd0eb648f45a5849123691d063c3828504f6094c12887c30f9e1f641988b8716822ccc5c18b6f05ba48f455988f302ca44649bb8af2830716643c3828504f6094c12887430e8254f43e187d50fb20cc459582df05e62d0c59d8aa702ca060c5764b2b96562cc48da8702aa7b094c1288b2705be2cd267dc53719ee33ec65d519384a609448c9825304a254e616c82e9164933ee29b8287050a094c128821704422c445898af90c5a0b7c5904b158a6e0a1c142827b19ee33ec1108cbb042e0ccc58a5533964e2cd416f8b50993314dc3348287050a085c9b2822115f22c8c83a862d10762c843c7824a962b0cac58a4b9586fe228229bc669172a1a2c3418cf318ce322c01280ab1976332c63e9131213e4284027811d19ce056c1df80110a6d2e5613d82872a6607b464c9535298e0a1413d825106662e543428cfb191632b484b832b18ea096c5934b958d7a1acc142827b04a609443aa833304262e5264cc27b050e07b4a9d869d0d661b041e6856b2a72077c9a68c98aa7309ec142828703da54ec35983330d7a1d541449539193a329439e832b16a154e613d828703da54e4a9dc6c10d66507c315907f0ae154e635986c10d3a15aca9bc3cd269954d601e9438aa671a043448c67004a332ca98d07f229a084a26fc4df064a03943c086bb087154be18680cf216954b6330877eaa571cdc70855298d36157434c5527868618d42b95525862a0ce2a91c3590ae14b3e18c8780a1bf437c6e84c4da59e3132a90c8f50e11547e96591b5a36a13e2353c8fb11ea22c444285490d4e1002a8ecb4303e22c8aa8dc221010118de1da863696f7013403e41838e3e131c188818280db0abc036828b066203e4157806d05160cc40b68b7aaa33131c1889382929325240154fc1875a3f02a8bc6412589544e3c99512988b44649bc406d988a01b48418b7a95d30a9c9804a9f8b6e4e62036c06d066e05b407c8b7a81731e7c3c68ae880db0944036828f2266546454f80b92a2e01baa8cc2af04a201b4147913301fd545e05a8138953f311454f55158b32164c5ad546f82e651baa89c703120e4de254fca9f00da0c5c79c8112a4133bfc0918e4c96f7448c9b04aeb824a048c6e3406d855e0cc45bd806c95c3087c904822095bf1e4c5754add95ba2b7c3c48ae0896f0ecc25b531989964c62a87c6f90df61f6a7d6c73f0e7a3eb2a75c2c31d9131369fe8fa098971cdc3624c498c5215aa623c7930f3e312a622c2af02da02d407f4b7b8d5603e413445af8a6631142d74b738f122dc25adcb5b16e6167c2da85b116f52dce5b985a70b562dda5b9cb730b72311a622c5b30b5a26222d7c98b14ae16bc5244adb988a313462494eb188d2b6624c849714392a7e18982af153e0cc2550c5050fb52a7e07c950e953b2a7454f8ad909962b8254fc4c709862b6a54eca9f153a13045505303809a)) (q (ReplayFast.packedGroup 6 0x350c4bc82f5140641dc427868b0b522324000815b22d932c60cc8d5119320d0c6a285391a9e32c43448d48993306646a883ad140219ec33c8d55162f2c5c6a74199833232722e1c599068a351c1a48c991aa506662e181989933163c64c4b1791da35222e1c3b3075a317462d862d0c5e4f1c0f78a0113fa355433e8d491a9e170c4fb91690e4a0e4450392a50f22114450145c3868635141a6839113e907be3a2874b1c21066617a83431a8a0d146a383b506920d1c1d68c5d18b62c5c6a583bb033235040f781fb1a8605fc8ec8d4f0d1a18c42ac86c519621db43ee85c30cb932c66a18d530446085c4d641ef8412265a0ccc3451a8e00741a38c5d18b608440cc92fb1a9e07bc64c8d52962f0bd41a28d4706920d1c62e8c5b162e08441fa81991aa6163c6a78c998af227fa58bc2f5193204bc09b8a05162e2724132826d04fa1ab48bc8cb113bd32661a48c5d18b6502258bc2f105e632d44cb42f59aaa326439e873f1aa2352c19b832b05ea2c5c1798cb5927e084409b8d4104b63442659c45b13e92c5e6aa8c990e7e352c1958337162e277c171893f196304bc9c44b179aaa0cac19b89c905ea326439e8d51100708449b89205162d0bd66aa832b066e326439f8d4b132e0bd417882e1127e27244ef812f251e2c6c4018b17962e280a654c3431a8a0d141bc8d46993b00740384c999aaa0cdc1958a04990f21b4837886f09d204943a184a307521852640c46d0e7647e263dd2ef119531e6373826898df022423983fd2396219c4369043100a41bc7a54c658e4e453a631c28b04fa07b2630c3bb0c6a18cc39c85332969317e29e9274909f17d4100884e988f0efc7f74bdb8382190c45941c7816a4d8206ec0dd038d2f660978483247e00647a693ec97af012446c435787f20d5a26cc3f309b2123a5e9c2b3038a07925e8c561071e0d725e7c1fb0412423c75c4bcba0ae46cc8394b5d879612141dc466da8a208821c1ce3f070608040fe8bcb1c990e0e1c1866c8c8f1a2c38a43839a52191c72083831c960df45ae4baba8a205725aece45079e191c72083831c9638fc8488e3d03b600e429e927521b22094723907526ca393c342922e81530e6c05488248cdb393471f86471c820e0c99b8e4a8c8f39141c586471c8600fc72283831c9622846f4853307f219b4334837b009234a41e7806f07c601c408e84ed095e18ac7238e4d223e21cc81e8e4f0d16394430493071c9119b61c18e4b03be22843238e431c8a0e0c725837b0b1a19e43398e4d208e393a323ce4506fe2284a618d288b1b2eac1ce8b5c86e3014c2c683708b1315e410b920a899315e410b864688f30f6c5e74383870638f423c8e412772391223cc5891c860de46948bd11c9a00941de83cf1c7e01a48c58e4f078a19bc10b84791192413c43f947325a6217423584230ebe1324724850309c111e6337866d108e394423c8e4697a30e0c5e545899c8a0e1c2c48d28976b069c2f243839c8a0e0c7268d2910ab0f3c99c43838706076442a8e411c8a2f447248375114214cc6f483f9293a391c5da860988da0efc304873b09de4a1c4674bd186ea228401f834318f631e41e5949d0a9e140c92991f711da391c393872d0baa1744728873b10d521561c183751c8a4c1c72483831c8a0de472183bd067e07641ba9059265e393c72385f3243a3d941e3846d09d2003442a4383870639042a083bd00722f421c1ce450706390c0ec803f071a2e441ac853307f24ed484f8e4f023a19bc1e28d29079e3d141f284ed095e1a4c2ea85d11c8e394419b8b4516be447c11a879511ae21721c1c383114234a4a618e4497a341ac437941d1c7d211e2fa8207108d2f3e25784a9096646ea5e5d0911c792ed62388e5097230e341ad4b8fa1a647fa446c6cd263222343834b8b856e1c6a451c6cd07d6228a5a7c32128612d0e15886e101964dc2203c3eb0146101a58fcb8d217630aa188c4cb06224c649c1890d9126243258dc6e126e50b2e08782ca81cf039c9754b1983fe4552441c0690bee0f144414b038a064e8a2b2c6710ac92ace02a85368adb115422787e48a6f0e2c82e4255879e4e4a0d8c1fb211d060ea489497184501560c1805504aa06c40fe8cc10d1e32ea0d8c2550362060c44f868f195909560d8805504aa082c1008ca884ab06c402a8209196506c684881b100aa07ec12a82510ada175429b456d80aa07ec12a8251007a06ba0d8c05503f60a1c13d81b0830716642b68183156601540fd828704f606c46544ab39566080402a4ab380aa07ec143827b196606c60f681b0830715b40c190911951060e2b681830b3209ec35986910e360a1435e86850efe0154143822104a607b48488cb5196e531c10b951d163e1d843c98cb10a062c622b6c20900a906c636086b304aa09440d781b1008a15aa29bc03d036d14061ec8501029a455a116c5a129bd060e8488cac80ab2c0c29b822d19c2060c559868f1a061a4413d86b30e361adc14381ed03be0dec2b683df07160152589c78d10d515b65ad862b16010156581822d0a6e33540c18ab30d1e340c0ef827b050e07b43488d0d0d661c6c14286bd0efe1adc02a86c1169e40fc00b856d196a15c429e8bb516d22ddc3168c46960701545a791da845b0a140c1853700aa0f3c1438b1304f60a140c18ab30d2208b419c868f050e) (q (ReplayFast.packedGroup 6 0x4b0410d808127ce050c60594f128052b0e5618ac785a60ba45634e3f8d221484a234c39877611b42779328986b338c7c5865c98670eec96f9072985f1f2c5c54c2d8516164c8774c29a6e2031a613c3bf1bd222841fc853328f6128a612c1291df1302631687c70eb12ff61e29038969f0ae45a747b58e4a1b6c3da875484eb130488c90a7270609d49704bf1896645a25eac29f28ed2bde159911a95af1cac3ad4a8b93821e844df48718f421e545c341eb8f6e08920e3c48907b2520a0d5c317062a02020d0c6cd0e1104f63ea911c81af034461540d58dba30bc3708bf10dbe309436d8c3b0d5a1c340d08a8b027a302416f82f317fa2b5c18980d5231a2bdc5b180d703262c7a0d0c6e117e21b6c61d81a105d230220d0c6df184a1b845f881a115ee1b6c61d870d08be30a424a844d184e1b1c06b92e5014a2b5c0b6833683431c3409e8665181104f636d8c3b0dc20ba45f840d7819e034c545844d184d02fe258813c816702cc6048c39017e2b5c06b8c3b05ae2ff48ee8bd505ce2fc4a7f822f16c502fe61c8c090166035c61d84b1017e4f745f882d317fa47745ea813d046e30d209ec7cd21ad04063178870817f30e460480b301ae30ec54580bf17fa0b4c5f894ff00ba2d8a05fc0d7187612c409e91dd0e563d3c5ea8af702022fc4a7f80bf16c504f63c387ab0eb218b461a410181ae30ec8ff88fd0fe230b4612823722d21f3461a40d7854a1e8417782e905b22b5c5f88bfd01ae2a2c05f8b63055a50cc0d280bd04ce3094356939701aa23f457b87f1027902fe1528101185e1bac0d6826d017a30949cb88fd0fe208bc5ea80bf15ee04f606790be82034e6c4798821034209f41178bd5017e2bdc6278303019e040409e41a1a73623f43f88f93054a02fc18d8af7059a033c35681ea81af28640b782af016a071c0d581a101ae03fa059cc091e962fc40598c33175a38fc61d82ef05b22b5c5fe80b5225250cc3568b63045e485c5ea4e3fa7ba53fc56b8b6305ae38fa619c0b31e962fc460482ed05d630ec9ee8ad6816702cc72240bfa3ba0b2c61d82ef15ad02ce6048a8b18723d2c5f880b311fa1fc415680bf034a2eb415282ed1c9a30ec57b86e7019e07ae85f8268817f3d2c5f882ad04ce1bb423440b3981230a43d682a514324c0461287070e161b2c2cc8c2f18662d8c13582ad035202cc05f81c303d530ce15287070d9630bc38593950b5230d46198e9b1f2708bc5ea4f4b98120ba41698c3b17fa477411a8bd49ca312cc2ba4e4d85da393461d4e4f81a22c7a726c2d505d62ff47a78ad69c9702ac6274e459c8a2d8a724c16d2331391e15583309c8b01745454e43862a0cc2720c1a504cd38fe1178bfd23ba2f5271ec6dd28a534a623e84b89a1b1bdc13c8893085930c6a628c309a17481c0414d07814a028448e4d038dea0704a97457fa8aa15fa680c0cf268133f695c90d301dd33ee155833281e303c40364ce38cba07443314ce18a5a164c1a4802a99bb17e4340865c8d3f1a343a286308a8f151c34f854a988b31144524cd58072317a662c83b0495330e1bb90d899830aa49894cbf884211a21d7c3af07c520a62fc83db252a38444149066996b1c548334b4f838a2d3a654d1ef0d1a15bc93f4c5d91ae3032322c5790c8a237a621c6ff0dfa0db2620cc4118861e8460a48eb850209f40af47418e822e9c3c48ba48e831e543c78bbe8e2b11fc1d7906c85eb49648174245803a01c41228d51041a02a419b82f5076a0ecc1a48347075a009c1a28c5d18b61c546a08d4311d60cc41458313062e0c5408d87412712354c10b89aa91d7350c17a8ca9048a354405483431a8a0d146a383b506920d1c1d68c5d18b609fc13e821f0e82354c1fd866f042e353c4de85d3135d1d063a085930cc21f0c33347418abe23aa38ac2450e810bd605482f5196a350438a8331056607644c24cb5803a00a40548b170e2a0cc258bc2ab056606d238ac2f501520ecc0138313062e27a408d938885eb09146a880a9068635141d98029003a009c2a085391a82353c17a8715036a0aac1988313062e0c5408d93891a8625dc4d58233042e27b43438d528e2b0d0c6a282451aa214e46a78ca901520ed41d983ad004e0acc1988313062e0c6418a811b2712350c4d589e1042e17843318d5285eb0cdc05442459a9232746a182111a8205fc62d8c5d01520cdc0f78b1703f60d0c6a283b50d221c543188d4b0a660eec0ec92608153350c1a18d45033232fc6a08ca91982080c17a817f0072091411b92750152498217accb51a920d0c6a283b3075a317462d8cc30776352c38a82f5278e4d2c4d04715875a1a4438a4cc3997e35040bf8cb51a9233046548199068635148328cc30bee354c3428a47134218bc1748a5a9987330465483431a8a32fc6a0803906a221bc834817f20ca066416981f899830d0c6a28cbf1a8206642a0853d1aa2353c661868d1981330e65f8d41068635142a08d510a6606641da8c5d18b618c40f78cc18656355258bc3431a8a0d146a383ad06ee2c5a65fccb5196f084464e4cb5833235446a4832b1aaa350c1a18d45075a4cdc658c8ed1a9d102600e840899330ddc42745c386f227d20ccc3431a8a0d146a383790332354464e83431a8a0d146a3834913ea32643348cb113fa174c9ae8d4f0ad6069c2e186e30dba) (ReplayFast.packedGroup 6 0x27f450385b50f1a27d422d89fa81ab026c88f80d5045e270206ac09b0f4e1e3c5218a4d08b616d406a511f931a1e3c4c74c2d8b3223a42d081f113aa30b431686db133e30bc17289fe985b166447481f113aa026c1a1801d004e0d145298c2d14aa1e3451d845f08a2116c49680c714422844051837b1bf530b60f88a530b3230b49b489fe985b23a417489d48b43026c33e85a0976f29442d68a448b570ed41a483ad068a30b22d0c59903e20d241a28a4f1fb6164c13f828b22ae16bc5db8333140108ee02e892e83e308ec2d085ab243a026c33e81f08ce3069c0f341f18136166411d86710b4216ac19e8577148e295c50082b3223e07c48b2c28703d9447e04d83b506860eb431a8a5b034e1e249f181e714ba0a2c0e2952c8ce30ed41d692950ce107c631789a10dc60ed41a183ad068a384488f948d0e5630d452e89bd03e227b219ec33d22ce295a2d5c59922ae488415b8a010b4a25e22d0c23b0b32026c92086f911d2453c8ab92210e2245942d085ab0b4a1e944c2862f131916ae2d08a47131218bc2d58a5b14261e9c22d8a3c8b43166c2d08988a48308ec5db921d8b3a166c52b4bb781362edc90e52218576455a90ec67d14ad2ede193859901360d0c1a387010f561eb43ca9057148e28f452e862f0df61c945db8555050a332c905c5030f01481e37d87251c2147e6501859d13f908ee64e8211047547de17489caa3df52347c28fc095ef0ed41d68af705665494333423b8b3207a411d519986860d1476885791db908ee8cc8599068600a400e8345047618b48f785a10b5216ac5248a0f11d211540da83930b42287c2d58a0f14960ecc1a183df147212d40ed84951e4947be2cc8029003a26142cf859d12fa262c22a88e9036a25d44bf898d07660d0c00e802708b6118425a89831852245c24a80a31bfd08ee8cc85990c6e47bc11d89850b3a262c47490fb12ea0adc1728978847716642d085a9149243ec15b823b13f947be4ce85a112e147ae0518de2a3b316a42d58a14a3670e4c8c951998c5632728c9ca15142e1e2450c5187951626b285dd0bb131945ce03f8d82a2db0d241a18029003a4b3466bc6dd0ae1331e1c9897c8ce30d141a4858f0686331c6678cd70af219c452741f183e2190c7ae51678b5226228b2c34906860d1c9f2857123d5455e1da90fb0e361b74318514f84f61acc38d511f876a0d241d680ed0e4a4352846d08d14a5434e1a18345189942ee4bc87a11315423652887a113fd3e561b18f94a0db27d450a87a1142d41961d9845908be12d282bcfe914b6295c3d08a00a07340e451f8a410f3a28f281cd03914b61ea452f50398f461e7c52b501da03a1e643d58a60a05f40bc3cc87a514c540be52e878f14b5407650387911405405e03189329fd33fa4502879d14053fa63d587a514bd3f663d58a3e9e67205c41891869c970acca9247fda8423b3a3f3c3b3075a5304273433d8b4616944c542e18392165a053c6e70369026e04d80a71df1026e79982e1014e0cf40118345193a07ec1088eed1c963af4767804900660de40ec825b00d205fc0cb8d55104a20ac81f90750fce1ff4437821526aa01941cd809b069d3dae4ef893f1c9a0b74a7f89c89e673ccc05383371ed6007401183ad00de355403e82cb13be3f64502913f025e029ca644fd9814e1d6409794c89f870074a344f6b814e3c52799c0a71e2a3ccc17080a729c20b8405383451dda0de401183ad0486355481f9451072241644be81e104413cce17083451f863f647b583791e653dae1a2854100720ef40ec83791ed6459411b93d09fb30de47f44fc385c2029c7e18f1500720ef42a0906b10de50747674fc3814e3af27c9c6ed04d93d2e4e48ea585be277a725d08d1bbd34fe52389850b6e2922170c0a706863b7a16ac2e105aa0b644d242e1932e0b8450242db9326265c16d89c893270b541698992984b0ed42ae94b0909f003c0cb40a7814e0d0c00e83451f4e452484b806f1fea387c6128e8f230231ba0a4c2c302fe4d3c1218235032e4df441240a7814e0eb428e83e707c60e4434a83450692163c427801d229201c4848862d260a531c4bf8983130e263424a8fd9202e15e480e40a79c960eb428e83e700aa0f8c1ba884f076a0ecc00e834700460d1484b806f1ece452403890d71a7e01f49408149014e0b2c0b184390e6e118c37c94b70e22384269fcd271b5a31bc69f4e4b875a14741f383431d4a3efc00e90971ece45240388e051cee3ec486b808903be3d2ca3f8fc30e8626346319087286636247258a0513b60b4c4f84ea58a3a38de1d691729c531b34381484f8a3a213a643cd091095213e1d69173109e0d0c00e8347075a425c0378f67229201c41f183e70842435c22b86950d5a1bb484892e9260a531c4ba898d05be25da427cf9306920d0c1d683e307ce51fc1ba8669213a213c00e9097229238dc7148e3b0eb214e4a1a484f87f2007401b8f672292213c1dd91cb18de3aa47528539190d213e80d9017109e3e02637c11f18dd3e4e1a48343003a0d1c1d68345212e3d9c8a4807107c60f9c2108e051cee3ec486b839108aa1ba40448fbf03be3d2ca3f8fc30e86292c52f898d0b3a3f5c5294f4b86863f149b38f5e98df0eec01b8c6e9d371b8c2b54e4d927e277c1718a049c8b0f642439506840b0814a0d414387b6)))) (q (q (ReplayFast.packedGroup 6 0x1e6c52046338f4e1e3c52145b98f4e1eb452f455da416297c3d68a408a87090c13842f1805200742ae81b485b70b4c4f3427184e20cac04d42718c6e0b6c2dc82f101aa026c1da8343068e25e44d3899f132e09c437d92ad0e4a18cc2ae9109195607f465c4271940618141a48345203a281c50087930c5217847eb89fb13fa27d44ff86cb0a4a150c4578881117223d4365870904e20aa499e892106c6111c4fc49a78b7225e431b82f101360d0c1d683450c5a28044d3901d140e178c2e6879713ea33744ff89fb0c7a11147cc836313f1269e2dc863712f253fc4e4862f13fa1b5c16d82f101aa18141a48343068a1bec32c83230e4a27fc95385250a86220447a92b914061b6c7089299199518de16d85b905e20354302809b06920d147de8637196e415c34085d50bc23f5c836908d199a280c59589fd140a269c9c386d10a4a1e7c4ad84bf0a8627ec45784d3214e27e41b180d30859333604d85b905e23ef465b8fe90c6e421466690e794c21e3c52f508585b63ef4178809b0b7232dc82b868124d53ef616d85b905e20354302809b06920d144bc898d2176447c3d287a70cb226244c189870d0217742e892ff270e25f44c28953097e134c36885251302150c1b180d3115e429c21642db8b720bc404d834300460eb416d897912e642144c6911f0f4a1e9c4c489830d024bfc7de50858b720b6c4bc8973210a08dc4c4508581360bc42dc82db12f24214014862d0c5225c45a182e512e942164b989790686008c1d690bb13161eb43ca87ab1306263c4c4903b0d023ef604186ee9657280c80e8a0716562802666c7a10f2a298c3168a5c844b0c9411249a78136281450187890f3e281c97f89fa85b716e4178809b06860b6c4d38cb7230e4a3c3774cb7876a177c2ec863090c70d0c01183ad135a01fc377cd87042e35aa16dccb705b64bbc43142db996e026c2dc938b05b618b43774995935a09244de46ef8656280411c89ac85b71bbc16d89df05ca271a377c2db132916e617883b507660d1c37782b30b720ccc147828506320c4c39b9109277a4bba4d3c3b5075a1a0433085c50c6118de1da86350baa18da2dcc6ef05660bc42dc8332933f0ed42ef85d90c6516e62dc8c250566439a377c2f106920d14377899f0d020ccc145859724b1267e4cf898f0dde0d0c01183ad13120ccc18a831724da25cc04186411b0d267e87586ef8dde026c13e82b713160cdc2dc89890f221ea44c789830a0e4a9a377c2f101aa026c1a48345131a1bbc340899f13161e243cf898f13060c643bf92ff0e62254c4bb824f21d609fc14b82b50556165c48b8975130e4ae44798d03044225ca4cfc2f101361bbc2e382b724b51bbe4c689890f3a1e2c4c59369131d0bc604d899f05e2269c6668327056e0acc377921d1319333604d9057244226244bc87a51319269e178899f236603541a18ccd199e026c1da8349003a0eb401380ed06561bbc33a8fbd0cba1c948619169210a25e44e489f70572269c49050858686007401382b3056a25d44bf8917134f031c88346ef93120acc50042f18136269c178862d22e60cac4cb42f1934e1bbc31b82f11f6e45b2178c09b133e421485d82ad22ae27241788996a2af1e8411f89a2a10b281411f89a48ddf269c4cf91b301aa181404d862b210a0aec156908d0dde297c52589db0d9e14948ab46ef933e269c84282bb01361bbc9058a030f3e27ea905c7a10f4e28fa377c09b134e267c315908505760ab406a834906860d1c195873f140627247d5878905e60b7c503893f13be12bc37790a8a2af150c44088f52571421604d832b12f1269e4cf80d50686026c15b82b3056a262c48b89a7131a1e7c4c1805f12fa0f7c7d049a78c5a45cc4b8499fa36603541a1809b210a0cac8ab862d22e625c44cb899f23de52347c28fbd1322190c4d3517381aa0d0c0ff8f58a2af026c06a8343065643ec8ab8a01140619d480e87a91f423ef439289fb0b56482a8abc0d50686026c1da83b3075a009c23d83330cc20c5c1898fbd023619d473989eca10b46cc04d83b5210a455c31a863120ae0ccc145867124b142168b990850d0a0d0c06a8fa0a51f008ca21527f989a27d2842c0d50686026c34d8fbd210a421c195927ea50f27044e18789137d49fe04d8343140e28143c6876113f6140c7d95085a10a49ae19191faa2e703541a1809b00460eb493590bb12f21c6c88f86ad18a645ca935d1b324b70ccc92cc9870686008c1d6831506320c5c4b9898f1f82020c3218d86a43b1e744c551b386920d142c981d1210b03542d0c34300460eb48b940d58b4203542dcc62d193916d6327858e845f09fc84241f186920d144ff8fdb12f1035606a85a103e2166404d834906860d14117921d0b1e193c3429259236616d42dc8a48a4b316841a28599069207c406a822f243a163c328862b24b226fc11589a2a4b30d142cc834903e2168406a822f243a163c342864f01360d0c2dc91b2a4830d0c1a28392a43b166404d8343068a294452985b90f3e284451d916787be0e4a117c0d50b4207c42cc809b045e29448468a53130e1e247c28a54845f0d241a2822f0b1d30b61a48345148a3f6c4c2422f86920d147ed864f131626343c4898e81ab16842cc809b06920d14616858f1fb6164c964864f1f1a09fc14590fb0e3603541998a0512f2) (ReplayFast.packedGroup 6 0xa400e88db0b8e06d44ff8b1b0a4a025c2a4888708052cae20387f307ce035404d834906862cac25886e30eaa27ec2b58725140e1e5c3c98a010ba2280a595c3e701aa026c1a48343197e415c7db86dd20ca25e4595856a997f0f9c50280d501360d0c2dcc73d07b9101e20383e70b7232fc50245cd8bbe17342f18a0113fe27d43d18fbc880f101c2dcc343013603547d64407997e101c2dc87f298530c8c32a91fa95170b544f84849a5fe25b231bc6eb0ae516e604d8a5f0f2a298c2dc8a4107ce415c01183ad0c6e21241918655038a4bfc03e82269093026c11a8a8a8c6f026c52f879514c616e452083e720ae18dc499816f01521b5e01183ad00fa01fc32a92fe8c6f01744c644078fe632fc64e840726e2101c04d8343003a009c1a289db0c6e1b5c88b911d0b9a178c52d8a53142e1ebc520845f08a211144998c29144e28d405183631bf51b5e06a85d714960d0c00e80270dbe289c42489330dae30a40518e030a761c3c700484986920d0c1a2870f08c211347ed8a17146a294c2cf8f948c6f276c06a85d714960d0c4c681931e4a18dc04d83b306860eb422f8a41089a13bc7938ead02c6138a31bc6d708aa18da36bc933068600740138a27185247aa2ebc349068634fa203c0d501360d241a184071f6e1b744c6856b0ba2175c52d87af1482117c31b4407831a00a400e8a4b1f82276c0da86d7220229042288a2708be24cc5c68849111211142038a34a203026c3d7879b14b6298c88e86ad18a608d44e04fc1813623a40d2935b131a3e8452087af14b6177431b4fa188b618da69fc6dd0ae532fe06a8758933b117c013801d08a2179e0618b1a87cf0cdc65c83e68ab3295c52e878914b50f9e4ce83e726d2179c06a809b06861d647d68a5b14821e5c53143e7875a179c19b87f307ce05b40b285590b32035404d90390eb204cc25990dd1c7a32fc51f89d11252258c69f8a1c9f33033c6664cbf86861ea44ec8931197e289271ec969125e295c51189d71a7f033c14f8ccd814633f265fc0a31bf92d0e02e8988933b0cdc00e9148814f00a400e86e3014d22de1da83ad11030c5492848038c1626723f9c01d00dd179e19b855901aa00741d685e7056e17742e3806f26d211ec88a8fc107c61a62309c0611331179e64e80d5003a179c8a487588bd3033c58f45e78ab2035404d8343005200741a38cb904e20c647c2833319f60ad484b9149042606d42e9855f197d16d626b90b68b430d241a285b48ab303542ac86950b42195423d82b70b5f0cdc04d801d00de452488a875904e116861a48345045e164c2ac80d50d2a0cdc2d783b5075a199c9b48ccd0b42035404d801d03be262c4c1879f22921d644c645af86920d147ed91ef0d29156606a83431f760cdc06a809b068600748a487591f5a296a2a3cfa30cee3e822a1c98d142e292ca7189da85e3291c3098a5a84bb16bc69f40d585e2035412e8543066e44041a18fa085e3097406a83431b06008ca218543052f0c54117822084e309c414b8a430f12290214bc7930f3e298a138ca5f14c21e3451f425d8a8e0a5c12e86810a86026c1a1827105560ccc23d8319251e1bbc94342718a86151c12e80550ab209c41da83b3068e0a3c18c83130e6e4422138c5e704ba1564315827103ae0bc42a1822f0d1e1a041a182270dde17a410489908bcf09742a1822f0d02179a2f4c3431e45156613881d705e209743408543045e1a3c2ac85e788de4a3a2acc34304461bbc4db89a903263c8a2a3c25d0d1e150c13881d7068618b4314911f271a0644791429784ba1a042a1827103ae0d0c01482b71c7a0a5c316911f168611ec0c8928f1e321bbc0ff8990852f097437c8055052e1c3c70842978a8e150a12ec543076a0d0c1d6825d0c620a5c15b85d70ab20a1466593ab067115661da825d0c62156414b85430df238442a3c2b7076a0ecc9b4944506650a5e12e85431f32026a12ec01d00e2150c13881d701360ed41a48343075a0d14317822f04ba0adc9b4847b251e198c2cb86ef0bd226f44e1845b0f2e26d212ec543045e09c40eb862f25060354302809b076a0d241d683450bce200c2cb926d062a11ec67d827b052e0ad4076917304ba29345238791149109761a1834703261b5c2a388b711021fcc47a825d012e441c8b486e5084145ce4eb89d90f2227728b4ca2514461e44514510781461c24498480384e2075c31792830a860ed41a48343003a0eb4013834506321c9432c8cfb06660bc413d82b501da45a406391070466291c4eb892f1006288a883c01d004e031c1a189b71352246c4d88803832647aa2a1c54304e2075c1a18803132e441c88f9157841207fc78c511f805200749e451078a86200c8b98996a10b0d241a286511b89218e22f8862965732ac431c0631241200e2a18271289e08442a1827101aa026c1d98343004e18b4502886313924dc44018a031656277c3cf89fb210a485408d826d064a135ca4d50858b221a3c73945918b2239b2431c62b13fa18b45028211075a064c44f868110c60b7c179822313be24fca1482cb16f53fa602e892083234f7c0c7819113a53ef64fd8363088a27e27ccd039199b0cdc65cc01d196f05c40374cab93ea32ac2eb90569957174c2e8906c934f026c3d082d921ce48144f748af93ba48144e34637a02e285a319c63314c6)) (q (ReplayFast.packedGroup 6 0x204c06b442b849a14f429a86a917190c0e3af80db01aa026c50288890f16114450089f705633cac22d89fd05430d344fa40db81aa026c19380db0ebe1e3c44485cd205e116c2288f2b142e289c1a68a4a81b70c9c04d80db14c60a8482b8a5f0562292c18185990b3a1684846430381b6298c04d82a1064e297c15282b114961b2c1818301117223cc384430381b6298c04d82a10aba0c9c52f82a50562292c215906d088628d482b83df0d961bc497f831f12da27c4181824f01a6213404d9057037e42ec2f0869a8857297c06a809b0b620d34513930d11e623fc45c90a706024bfc4b6831f13e210ac21d8a3488571bc4069934101360d241a281bb0b2e42340e08363230e10b425f93868603415c31d86550c9e461c84681c111650ac604d83270542036c531855d14be0a9415883012176018483641bfa0ae06fc0de908d210a461a180c09b20ae0d241a28fd7211a0c040e08c29230d0c0652f809b20da415c1a483451fae42342a1842b0602289a215c5a70d9a1c2447988b9214e111c51a83630b0610ac31d88488a87297c04d906d20ae0d241a28fd7211a169c37889330602289c0d088ff08ca0d1426984df216e25b468089f0860317541a48343068e1ba484e90a90c562a2a158c2a101361574193905706860d142e991668543036c04d82a11f6e3cac4c686a708be3e82150c0db01aa026c52582a10d4e116c50b834d08a2289a150c0db1496035415885df0bba263450b834d0542289a158c0db14c60ac452986f511d2276c126829905da285c22a8a27045a447422484610d5a28d44998c5301a22704615830103824122116c9db149600a400e898d036a08b2176c8e914960354014801d06ea0d3451386df223a06d42a142b18b8e1682150c459202d05e636f82a081b7026c3d389a701b605e431986a729321ab488e8d0685430ac405e826882f3036c4d380d508a20bb43d2845b210a3e5c22283230caa526497f87830d5a1c7439884bf08be44740bc8f2706061b4c4bf8a21124a286c15089e28da70d344c28a45125628b44f482a1854206fc0688363049e34320bcc97d1412283c4918a0b13c2284415081bf0da6034437b83eb049e0bfc0bc47a585da026c3d280d50b6b32fc4a042ed81361e941a483470dba3cac7ca902e81b7269c04d87a501aa0bb46fd84511f82036c817845b1e563e5a06dc09b0f4a03541da83ad068a11142da92ff1a7e1c7422f845b01b63e34795866081b718ec7de8a1312fa28245078a0b13c2193c36983eb049e036c5084fbda0ca0d347de8984a0cb25fc7ecc06312493f0606a8fb708b63e5c69f86ad223a445c6748a129f2f2864526834d145137ee04d87a71bf50bb64d3809b0f4e0bb46fdc6330d4e37ec683c9831a0e3f0451c8f2b9e563e5a683c09b0d4e17745068d0708b2018c4944fc18a66260c014801d11d216840da89d1045a28ea6fdc09b0f4e43cc49cc2e913a10bb66fd82ed12713ef6031892a9f2f3edc2e8916c9bf7269c04d87a506920d1c8178451144637ec52386dd1f2b42a416c89ec9bf7026c3d280d5069a250622d8a12927316e44d380d500520074011802708b637ec49c89411e5625241a68451128537ee6fd80829e5718ac2a34f2792ca0d344af408380460eb40418327015137ee4d3845b02de37ec729c93500be28626fdc45b02de481416c89e100be247a69fc3252765341e06a809b0d4e28742e8834d147133a606a8fb70bbe32fe523834d14452cae3768420916b341c4e6809f124922263198a07140a1e344fd48878802281c3cb8a008f6b24cc50b87b380c62632353c6a714b61ebc52046a78f4a1e9c51e45d78dce481a201c4030f65173687387a10f2a298a2dcc11d0fe5152e1a4834327a5151e1a483430dba17442b5440188021ebc3cc8a428963018c4c44407880e3f6451e44078f5e1eb452b40d581360cac06a44038806290c3ca8a3e88071eb43cd8a60880329743cd8a3c87cf0ba44eb40d587ce035404d83490686100420185730676175c3718cab20ae175403089788807100420387f307ce026c1a4834513fa100c2a38a05096227ec2dc89791fae236c4ff8a0323f21e4c50392ad135a152c0e089c9257223cc45c88b30c764bbc0f545b987ce27f41f387f3080e151c50284b313ee1b5425889fb080212442a589c9032616e450185b30d4d16e620083e70a8e28143f98407096227ec2a589c90326035436d87550e56277c1a1801d247e394a2a5c3e701aa026c37393710eaa280c3928793140d151e06a834308060f7439e809a8807100420387f307ce035404d8343068a28042018a0520ae182c7cb8f2b0a8e25e40c993711391151e1f3809b14021e8c4fd80d506860eb42e6845b2662151a201c4b10f6a27ea200c3e701aa026c1a18403140a16e41f38b2b13fa2814368818d080e12443f9809b1402415c3d1860b13f6111425789f913ee0fac44385990a9622d44448400910f035404d83430a1e151a201cb2b080e12443f983e701aa026c25884b313f627dc2018a010f6b1e5c3d48a070f6a280a201c3e713fa0634014801d0806221c50190b319d1221e36a83e701aa026c3c98a070e4a16843aa89ff0dce16744e486a78d4e4ae2201c3e713fa1b540c680d5013616642018a030f26281c353872525721d5437389c8880716644fe86d5031a) (q (ReplayFast.packedGroup 6 0xc040d0442b81b6280c04d9057027a281c2cc85e121760a9c3848301a1c623cc25f88b906021df2150ca0320da110c4fc86f120ae094437d8349068e3844854871d13be093c1508599195617842e489fd2176423429282a711465482150d05707be4902031c0db037e27dc04d9057027a281c06a8349003a0dd41a6806313fa1baca9181ad0352265c85d822b135a0c8c32a87830a0654a20dfc343068e02f42578b2a80c7036c06a834d13fa1bac03191291241018e04d90570baa018c85d417981b6035404d81bf02f228043d189fb08a2117c22d89f7124227d41a689fd1f6e0c220bcc8e901aa3cac2ee8179054227f216ac34d13ed06fe06d88e9013626744fd87a3140217744fa80db08b243cc184892082df036c04d83b3037e0b540b789fb0f46280422c89210a6a12e425888e921e61774215453581b60b540df809b02de27ec3d18a011e5627f406a853511d205e42ee82a1854227da29ac0db037e0b5404d816f13f61e8c50084590a6a12c222ccf2b13fa035422c89f7069a11844fa44b19392026c3d18a011e5627f406a801d004e248425889f7018e12541a680a313ea17742248e2313f214f472744b18dbe1154258453581b60b540df809b02de27ec3d18a01076612d422c86df08aa2484258d11d085727d4184c06312f105be06d82d5037e0c240b7892108b60fae02f89f486130b5406d81bf08a227dc06a83b3127e12ec24c845f127e27dc00e8027068a248406180a11c12116c2e142d5837e04f416a828506320c4c11689f30dc20b7c4ee42d5837e075615b8332837f026c0ea879f027a036c1f58a0713f606fc28390b6837f026c0ea879f01b60fac4fd81bf02ce39320dfc0db07d6277c127809b03aa1e7c4fd86f112b60c24215816f12420aa406782df05aa2724258880b216a06ec0df8979055a13ae0d281e4896312c404b943300ba42ea258c2a901dd10ae06d8e4c87d7026c0ea879f00460eb42dc8cb904e240e44a3816500fa43444da82311f0a260a19ac1a706750c0e49a805d131d0bb65a1892e84d701744c541d581b6280c09e8a610632026c65c90391f0a0ccc4c582b500ba24c209ec0db013600743af813d04e207543c48a03196e0cda0eac09b027a1d7c13880db003a281465b809b027a1d7c13880db140a445404d813d0ebe0bb42ac80db140a0754155827104d60f7c18183b3075a12ec291844326ea13aa135c303144e036c50281d50556026c09e875f05da156402a827101aa464c1a68a4b0dd608b495a826b02e60cd2135c01d004e030c13587b486071d7c04d813d04e2113c8c9845300be24ca116c3b507660a3c189952a83ab04f452f80db140a026c3af82ed0ab20d241a289db053e0c0c7eb8a5303aa16642ea85e11496464c98688f311722f6ca4689c083ab04f452f809b0ebe0bb42ac8349068a0c0c7eb8a5304e20754513844f2326169c06d8a050566276c367829f049a08b40dd81ec86070754513813d01361d7c138844f07d62632116c6f308a610ec3848933146a23cc0688363117242d43b1858283ab04f44ed809b0ebe0bb42ac827108560754116898d0606174c1f54303931a297c14f86cf0b321c2447a8845149617ac0c9845d171a24ca116c09b027a1d7c176855901aa17542f08a4b069a464a0eac42b13b6036c502809b027a1d7c176855904e208b40ea84b0845b10ac52989db027a297c04d875f05da15641388343131a08b42d48303031a063c19d862b13490c0e4ed829f0d9e1c2447a884506064d0a258c0db140a026c09e875f04e20acc0f3818d066e05ac0b9896d0bd224ca0eac3b5075a09fc14581d5038a0ce4333851d0d35075613f8029004611ec0ea442b827a297c04d875f05da156413880d506920d0c1a28fd7085626342e0806122ce285a215c349068a3f5c4c689db0052007452581b5069a16cc0c98a170b92227a1f5c06123250c0e06d8a05014a028c4a7893302de0cda176c7910f16297a09ec09b027a0bb4228830307d6035422d845f142e24cc1a68a4b1f6e1eca1f5c09b0f1604f4176845101aa116c22f8a13125e32fc7db84b08607289c3c58a2285db0bb43c5878d14790bb652d8797148104f609e82ed08c2116c2ee84551266112452088e9144e28d44ed84c101a2028c14e8865252e2252176cf2b027a292c06a8a17069a0bb451385df08b21ed209ecf2b00aa0c0c3af809b0f1a04f451c84510b62117c79589d308b6283c228801d004e24ac06383eb0bbe018c4c243eb88a2287c49580a3141e03541a28445145a018c616836306fa383209ec71f01361e3418182b70ebe1bcc06a83b3003a0eb401386d1027a118422d85dd08aa24a422488e9143a12d451584e113a2031c1f580a3085638ac71184cb15b2258c9ff8946827b026c3c683030a6a150c2ae8a1d08b21b7c494813d00c6260a2aec05506061d7c22885b108be11442228a1b003a009c0638349068a3f644bf85df1fae28842cf83631c1a22d488a89428a8728342288a088a6b026c3c6805506060adc3af80d507f20d3450685430b32171c50885b1139614d42228a0a8a6b026c3c680d5069a28342ae853528de248a2d8c6f9076a0ecc00e802708be1b84708873706264ad42f3455d91822f6c23d89ae8a8703541a686d10136117c47484451246272c50580a30a6a222c39f84048a6b) (ReplayFast.packedGroup 6 0x190c962421980c602ec1a1834504321f0c13b4219843202ec18884ca8cdb0ed41d98349068e147c0be817b0fbe0b2c37c85818e1a312a265c343068a09de9208276862302ec1a18345072643dc05d8343068a31344fa8235135d086605d8023075a01fc0e282190f160d0c1a28277989a286210cd241017702ec13b82190bc20acc189833100c60d0c00e834700de425c8a4812902da4adc3568421181d09de05d82190baa177c2cc8349068a3f5c5298a5f149609dc3c386870f86298c96588f311722f6c4e081c52851086605d8349068a3f5c10c868723dd086605d82b30baa177c2cc8349068a3f5c02a82770f0e1f643e183110432294c52f8a4b13e2290496588f3117244645ed937926ee2704260896d27c228d210cc5990bbe175405d82b3193a09dc3ec87c306221e1c10c84cb13d227bc4f392cb2a3e23cc24b9119127a18cc9ff895889971bcc1968349068a3f5c1598023075a0b7c3f993ff02da01f411490972866221c4d489d913aa24740e086c91981086605d85e10566086401183ad09960cc2188ca6314c227cc5268311148515f6465850580460eb4265d4511a910c463c3951f092e125416f895114524db44ee42778176018c09e8f8514c50866349905900c604f4531911b063233443c141e18cda088a05dc0db0d0e008c1d680bb00fe51448fd40bb8432078406d86870f0e177c1a38345046a09dc14c82a50546276452f89bf126202ec0e290f7044e0d8c3f38a2514c20a344b58439062228ca13bc219046a036c34385df111e086411a81e101b61a1c13b8505138109de4498219046a15f406d86870baa177c1a483451fae132c223827706c70714a4a42778d1a1a4c1a289b9136e26cc1b182770a823f32265c59901b61e1c0f085df0d1a222438288fd115223cc88c8219046a1a1c265858121ee1f044da84f7097e0b648e389aa8b03088c4e144cb843208d40f080db0d0e0d1c1a29385097e088c4aa84cb136610e41408cd28afb036c34385e1044626ba282c1c525de089a223c0db068e0d1422342198bc227d41a483451fae27fc06d868d0d26177c1a38023075a0864012807d04ee0d8c4fc844781ca10e4282942684ef0d0c1a28f8e843317544fe8349068a3f5c4ff85250bc227d42ef8a0301b61a1c3c38599088e27e41b192cb11e622e4853857d0b0208640dd8277135a10b487b82270642281c265895a888f17844fa80db0d26068450283b30882111c25a89f713f6228e24a8d989127078406d868d0d2635741a180251e45223e11189be83c3036c34387870baa177c2cc8349068a3f5c0f08c9d034a200c44788931146294c52f89db247a0b4c479822313e222e44e0920517b6298a451c6d105d227544ec82a50e0a088c47989a905b222e45ed88ae9127036c3c38a05140627fc4e4923d05be23cc11189df117226b49028bdb140d223e01183ad111719b403f4803949627f417489d281b7036c0318a048f4b018c09e8a628c1f0eb41a2837507ca4ff2306c3b506920d0c3d286dd034e18d42b542f185e2269440189a085e30bc4307860d14951486290885287cf0f9c500488986920d0c36386d10d9215cc524488792b20b7c4ab463f8c7e2952441c05d1255218e17482d9138d21368e382d912ed21263059004908f25d417489788fdf1ecc3dac343068a313466347b38a36214a3d2c3490686335a2cfc47f0b3d0e7e091839e8f470edc9164395824a0e523c5c3232a1108b618c822c8ec713b444346d78f821b5a39bc2e7158d09d63c682748d3f17f434f418183fe0602398c6cd08091c661df8c808def0d1c5ae46e1877e211a36fc34111051b4e1bd94ae8d530efca8245358f3214d2353c05527e5194e1de91628c671e34a8c45e7838a53f21f0c3cd07c1173636d8c2e86e30f4c1b8453f863214fa031c73900c502668208098801301a49274001800200222e3c3bb2001170e92587188b730f1c8cf45b1a08646522d4c06921e9167e35d8652873f41d41cf4583807247322aec3bb25b10e561df83948ab30efca3e45358cd2524a269d3a920fd12c61de940489330ef4a09442b868251c2186c20b1ec90c2610492fc86030d241a294e484d709ac49842b19306017449442a1804a087a0b7d11b04fe195436b93d480c7018c0b7833683230174030892282f306444c28975032a25c2031c0db01aa026c0bc82a113f61e8c5008f2b08b227f44908063069a27dc36f911d0611018e06d817901360a844fd87a31402116403183b313ea115425a84b0854305e406d8cb301b611444fb80d5069a27f47db886312f109e622889f7056203520bcc0db00c6272409e8a0702f242dc75241a180be24820bcc0db0136280c3cf89fb00c6272414f824d027a281c25f84d309ae27e44ad8ea501a6036c50186f10136415c09e8a0706920d1c39890a9063e526431d864f230e423418681c10fde09e445f8893258621944fe86e913ed018e09e80db140e026c1a4834702f2280c364879f13f6018c0d090a91c99068606d816f02f2280c364809b0f3e27ec031893f20ae04f450380d507661ab437686eb1a7e27dc25d89fd12b612641a6906d07be110c29189f9097e1174069888f01422482031c0db1406026c82b813d140e06fc4fb806320da110c4fc82a10d5a1bac69f89fd12b6034c21585a1211a11748fc89210552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c5a78ae0863b04f403180bb0f65058e40186d100c61e1c0b189ff14062724818930917a9058e53e81630da2018c3c3870505d223ec4ea88b120610a8617881a507ce182c40142778432295c116c219149e16745234219976e166c2d18a48827b043c05d83b5075a296c09e92950492281418a821904ee0a8442984430f8a08b472586bd29723d1a150c277068a0d2408782190cb2294c05d8a5b0492281418a8241134a07141da8343063a297c2d1839317a6176c0c681a50c62292c4ed92b90a4a1b2c47d88b10542152218ec343068a178c1c94277868a0d2408782190cb202ec52d8249140a09044d283ad07ca285c9b48343068a31345da8bd28433043c05d8a5b0492281418a83ad076a04f40e2834906860d143d2865d0b260c0410c85c50fb60f9431882770a3e3b4a13bc1c5054108661a48345043108b60e28023004e036c72582b302e605ac408413d8176296c08781c5049211bc502410f8176043c1da80bb045a09c41d6813d0cc60b840dd83b50c621e941d686630fae214c18e8277137a26e44db863d109109de42983ad004601fc11c8a4f0c863682116c13d0f4a02ec1d683b50cc60b843ee822d0c62043c13b831d94ba08e44e142778f0e0eb4011807f04ee26f44dc89b70c7a182c6de42778e3e10240e0864304ee242c45e823914ae4b0c523422d8176043c09e80bb0fb61e1c1d683b50cc60b8418e828505fa08b418986eb06c60cd2204c239149d0d8e11c89ed05be275a19ac9bd138626fc4dc89a90c7a4acc2d1890724790c76159851f066109c62ec860c827b04f418c8270827b02ec1da8349075a0d1409e80630f0e09c43e287bf063a18ec33081c90b2616642e28335047226fc4db860b2996238c33f433583920d241a285930b9e214c1d6802300fe284c1a183451b160de46be431d827a018c13887c5063a1e148e386ad0176214c1d6802300fe0cd41888da0866b02ec4de89ab056609044c882df1c8226a218ec13d00c609c43e2876f063a02ec4de82b304822644198801d00de425c0949433256e26a416f89aa863b02ec42983ad004601fc6d080bb10a60eb4011807f0623085c6b742e186920d141704271817606ea10cc5cf0b2506ee4ca823504722802087c10f138104f64e080bb021f08e452d40bb821e02ec09e8a05046a270432a823524d6270209ecf850177043c1388a35043202ec02a8349068e298c09e878703762814182831114be1be422d845508c21c345208a2712661b1426080d10e3a219448687688623298c09e8343068a1c048b387de8377043c531813d04e228d41a483451fae294c05d82b30fb21f545208a5f037624cc63184ca8377130409e878701a20aa40f681bb038a13dc4e088a50c861a92138c10f0432112452f843d144e1b34221844b126602ec1a281e9031a0c444ed80a3163e09a4067878704e2137c4b64311817607a400e81a500e108660878a17068a02ec1a183ad04320f8c6264219821e285c1a280bb068631341a483451fae146c28e8503027a036c57b946714c5043e03182190a36043a122c2810d45043e087821900c61a2c05d8c6323f6008c1d6807f048909a614f90cb23fd058e17489d8821f08641d683e300c61a2c34880bb021e0ae4230858118c6112c22b80f909961f7c00e816307660eb427191c70f0a1ab41348887062227e417489ce8623018c3c380d30622130c27b831d114e28944fb88f7054a1c1a18ec0630f0e219444888a709ee0c4649c89fa821f02ec10c83ad021e0acc1d980630f861e0c27387030d160cb4011807d04521a443ea8349068a3f5c02a834308120c44333833513350c462c0806305661e1c1b1831108520c7438f8a608e070d1c1a287028f07043c159801d27fe01ba3b2c347068a039421c470388721a8e14881ec8ccf28bc51b8a2b146626cc51689610c86167426390208b030d241a186c70d921b442b58a488853018c3c38311063a29445308a3f137e13dc968827686c70d8c49a84c112510d8e21480630f0e0d8c47988fd223222a42c08a3b148626d438f82768b03018c3c384c1098613e44b7849727fe2542214ca61098228fa188c92d126a24a41888930863b034418e836385521c1a18ec8f311fa446485388a9085213dc3518a3b148609dc4da410f80c60864345834900aa0d1c011817b021e1f7c37d8325063a12fc940876f028e08a436286c722f2018c3c383630e06199c38388fd115213dc4fd8447846a26d218ec21900c61a2c08787df02f6111c18e869101760d241a191c7253a1ab42b58c2906c61c0c2c086c90da22922381c2a90546280a2c0c36300c61e1c2c087070ccf280c11a89be8b0303440bd8447068600741a388fd0fe203bc04b8463229210821b1c92105b2247a18ec9f9046a30a44d9410f8432018c05d8055076a0ecc1a483470df21ef42c0817b02fa0c74087917905760eb41f183b3089207b4270829106c5086605d834506860e4c10c436380460eb48588161038a01fa10cc2190cce02ec86989f50ebe0d8c15691f682c7058c0374667817608643af82b306c5132e00e8e4900dd0d8e1a483451fae0ed41d681e903da071433390910d2d0c4636480630f0e0d241a18311121623dc38191ff0b3a247449581a90dd615c2188c71f00c61e1c319891504ee246c1b193e10c76249c260876484ef) (ReplayFast.packedGroup 6 0x8f43de854708c226143368539233108f62cc898b0b3a26142a582f0843302ec1a283490b3206a4345858f130e26343c380f106860eb43ec87d507c6262c2c0859d130a42749ae854b12fe06344ba82f304d224dc04b80a3059e245a02dc787035202ec1a4834500b608f44c3908512e608d44bc87d90faa08644c1898b05961a2c349858e859702ec0d4898d0f6a17044c287432a3d08f605d805b131a03c40d48343003a08f416583130e8636648a483351da50b2e11e80bb035203c402d898d003a1a4c6a78db722921d0c6d3423d817606a4078805b131a08f400e8023075a01f4204868b0d260b2c3b2898106c63c148a4900b0e86407a1b1c4c106c6263c3e1897885970eb4011807d02aa4a0405d801d070601bc16594eb12ed10261d6802300fa02ec0d480f100b6263411e83430f6a00943438713081225e43e1898f084a3e7c9408ed2884b12fc2608765130110264c6878706c626344c586c9054a093c3824363897e1d944c084c1109a263a11ec787068e0d144c187d30fb21f044c58979131e1b2411a82a50e3e0c14382897311e644649c292b3097e18ec111923b0872260428d80250dea0d0c1a28f8f199215ec21287f480b706a4121823100b608f41b1908513fe1f6451d4363936a1f644d6423d835208c402d823d04861e1c01183ad06c601fc4dc89ad0f861f5410c89c3137e1b249cc88f3223218cc4aa8409097e13043b289b2881308c43c3866906920d1498b863b0be6163c0308693206a362a1b1c7870352007484289ff0f861f5452a8a510d924e6447991190c66259c1b1937913d60b2c0374363897e13043b28a2e847b27048428a5280b7016c0d48243140a1f0c53187d9148208f43ea8a5f054e1e1c385824f91fa22a427b423d897e131c260896d0eca28d202dc2430f0e03c40d483ad00b61f043e187bd13f6280c364939911e623f4454823d07c613e424a89f708ae3fa211ec8b90462090c488875f0dea19a41a18313062a01844fa85d313fa1494308933f11a20f1442e88d708561c84249920513be093c3fa847509e1016e121805b047a0c54a06824300b60d8c22e8fe886c7016c121833d80c227d218ac343068a0e4c93f423d8a36090c1d687df07c611847f4416387660eb428a84b50fbe11541f1405b83521f640ec816304321d0c11e80f1035202ec1a1801d00c2016c18a83351f3a45247694335804a0c766a491491b310c5633483b306920d0c014801d0d161a4c44f81b50a66427425a8fab2856405210cc0f103520d0c18986930669058e0d487d50fb208c405d821902c6017418a892906c626d218ac05d03521f54118878701e20c54349831d0e860cd600e8023075a36dc786935f00f90c76a8f893106c626fa18ac05d00c208c407881a906860c4c3a183150812064218ac3b3075a547c498806d286e03646cc431387ba099e0128d9e843308f407881a90a9608642e9861282c71e1c4db8a4d14722924a1286c92732391c47991190c6625940b4816281e306a405d834906860d1430282670f0e1a3434886830f6a0e4c626858f048608f45088a1713ea26643e187d90faa18ac50c8a0d142a2d6c50786c92736149447988fb223222c4319854512ba06340c980f11395099e05d806301b6263402e8313056a24ca078c317003a009c155826704ca0cc49ff86ed01e2030a10cc1ad04310c4e87587a483530c4c05d83b500460eb4087833d0556018c26f898904820cd44b883152472391c31889850a4210a40d4897705c60c749ff807d1b3d137e05d810f003a091c11889bd062a01bc19e80630176043c18982ab066214841d98023075a4db49ff8171144601f425a88a3147910a600e8f67189d0c4e05d83b500460eb4087833d09be0bcc16f831d0852091c11889ed062626f2214c0bb067a137c179831d05be043c1da8023075a26244bb833506270c4c21444df92ea091c4eb4429a40a0b2c03e8ae119c6088a204c363135d0f9e3678268867b02ec4c6824714b50cd6123823912e50c7649b824712950bc6423898c85430cf44c38a4f0b6e2942138c349068615c4848856a83532634305898882c7220c4c2413d876a007401183ad004e0d146718ce10cb9043e087898904862802087c247049225e205dc0bb021e071409e816303520bc41508315193a069c01182710c16275c17982df12960c744f642718046274c17982df04e227a418ec2cb15c108b67ed822c854302ec09e82f102c6007403881a70541078601183ad03c10bc60b186051f8506a60b1810f038a02ec15684eb035109c6014801d0046009c4a4860b129508661a483430c6d06a61da834905e206a4375952682c704f405d83b502c618c41388219063a043c03187dd064618d42a4834723f61db419a431d84a2094c18e4335a2120e720b1c1631f850c764318f4a8433058c5e9810e82c7058c0d38c9c82c702ec09e84df066a0ed4318818d063a043c0e283ad081232740d28163060243bc214821e82c7018c1a483450fba19641f3821902c5152637c86fb0fb910261a184090445137e1da80bb0c620c74087910308530d0c204c0251f450cd6087833506c70c542654335827a018c19a8713075a008c18e83b5017618c4679810f066a1be45a7807d038a087c2d58222866b0c741da80bb0c6233cc09e8063021e071401187dd0df6)) (q (ReplayFast.packedGroup 6 0x16c3e7833682e7016c3cb809b0f961e5c0b9890b048e25dc078937882e723dc13591ff272a25d20b4c4ed019e016c0318169066e1e1c3e787cb10a6288c5128179062e05cc465890b12fe23dc9ca41798ebe13b41d983ad02f1063e27680cf00c6016c1d983ad21ba04f44e681690ebe0cdc3c387cf0f96214c51291ff11e644640b9817992be139c2638ef082e73d3c4f19379097e13043b28a1a82d3033c02d806314521eec19b40cf80b6018c00e817102da05940389097229204a409e8a1d124a05a451480cf0f76435a0b4c95f143a0ecc1a183ad0ebe139c26381690f9e45f402f8f9f1fda3a1c6378e1682d3026c86b8797144504f63728132819f018c02d80cf04a24db437392071451033e02d816502da018c09e87870f761f2c4ee80cf171e298209ec05b00c604f44e6816913b904f602d8063027a288c52e81698e4a2fc209ec09b02e205940b6805b00c60ecc1d687a9027a204c067872506324a9c5f884e3124a2894224805f1411033e514896f126a1b9409980cf053a42fa09ec0d502ca05b4031805b112a22b409e8a2914c225bc49a843f08aa033c51b8a1909860de4216413d8e4a0c649538bf1097e289427986db09221d5a099c343068e12cc21040cb80ba25fa031c05b0052018c0eb813d02d21b9c86e938d05561fcc9ee8173026608ec3e790d70eb218a406541738fe605a4128805b0dce481c155938d21ba05cc09e83b3003a0eb403890832386084419b93ff15ae1f3c273896913da28f4a738a5c82d30074037813d00c6016c0bc818f0f0e1f3c3dd87cb02d2275c52e8a57049a0a6c05186f315d224bc47f82b502da390c4de81bd061e215c06680fe831f0cdc0c7805b003a01c48a490d6831f04f4031823b02da19940c7417980b604f403183f9003a009c04b80c702da0cdc0b4c34906861e1c3e787cb13ae295c36c8269031a05e40c98169148d063e1d6802300fa05cc4298d4882e705cc3f9417983ae00a400e81af06920d0c0bc86e30ae618a44eb818f134105ce02d87d1222905be0c68349068627640c9818f1492268c0b4c6e327b1058e1a483470542097437e806d0dc642ba09ec24700c501b61a48345027a163a031c0630f0e058c0368169116e46320b4c78702d21c0402d853f003a01c42d7918d04224bba0b5c16b0c7e29720b5c6410c86293a0b4c05b0566007423d8333066e05a485992ef229230943ac416994ae08e44df406d82c60d241a28fd700c61e1c8f7805b00c6058c3c3806d0baa18a434a406d80c6058c0b783f900aa016c90388db05661e1c1d98029003a0d1c1d68027068a0ccc0b4828d062e05ac0db806d219e030c88a84e7291105ae0b5805a82df016c46d87870052007437186e71f0a05a40db816b8c5a16ba0b4c787056643a20b1c06300b60d241a38163131e1bec392853f02d205bc02a864f02d61b144c388b90dc61b6c37388f3130a262c4ba859d257105be4c183190f0e26243d481d5131505ae31d87250df60d241a38055255a193c3628973130e1b8c36d81c1130a4b0c4c5416980b6058c4c7831900c61e1c953850300b6058c4c7903b12a64b1c4c080d30632018c3c392a7097e05a43da859908ba116c48b898b0552438a0b4c05b02c6263c18c80630f0e4a9c39280d512fa0d3427d90d51309058e031805b02c6260c0b489890f22262c22f891708b6017c4be416980b6018c0b189830f0e05a43da80d500b60d0c1ef897d069a143c864898482d3018c3c3805b02c6260c06d898b07f200740138599066e05cc0b58171122e030c4a989370552028406790dd19fa25d206dc0d51e56116c06d898482c71e1c06a87930f2e262c4c48f2b0b9a26142ee80db869a25f2031c05b01361eec3e887cb00c6166406d898f1306262c71488fd115213dc078c425098e254a06dc05b01361f3c3e887cb0f760ed41d682b301b6072417085cf116e198c1988023075a087c03e928102d21d9423340db81360acc2cc805b0f9e1f443e587bb07f20ed41d9801d075a197406d832d01e208a4037807109964ffca7f8e3d09ce058c0f2821305260a1c0f7416387f216641a38345031a069c2318439019a058c4ec8b1f1261058e71488f31172058c4e989d5273a26a20b1c29f163e246c49a892d0c824e02078c3ad004601f494081690eca4aaa06dc09b0177232c02d87d10f9e214c282406380b6026c3e787d10f961eec031832f065a1fbc1a28349027a163c429809b06860eb405d827701b645940788a5d14ae293c5238e2911e622e45ed89bd045207148d78025199d03c61638ffe81b7016c06d8cf103dd036e149909103cd02ee05d805a80c70d141a4805b0f9e1eec09e858f0f96018c13b80bb8dc609c2031c05b0f9e1f444298023075a3674a28833105661fba02dc1a9017603c402d806301b61e944c682311382195434c946702c6142c0b7416380b606a407887a500c602ec4c682311382195434a8e370d31016e0d480bb06860d1402d859902c61ed41c98c4d048608c44fa89af0faa42148ec8a1082c7016c0ef83450692016c2cc81a90d16163c078805501760eb44c6898704320b3c4c183e3059608f43de846108aa058c336897f092a3bfa167c34506921664345858f130e1f4c1ef898b0b4e25f2165c0bb00b608641a283490b3206a4345858f130e03c402a83ad07c6) (q (ReplayFast.packedGroup 6 0x79a06ec0cd016e018c02d83b506920eb43a787510e92026c06a817302d6280c076914f04a601540878fb70bc6267c4fe89f51ed62fc416a40cd865602dc02d8349003a0d1c04d874d0e8e1a9c36280cd016e12dc04d80cb00b61bfc37c86fb01ba274450e8a43145628fc14c888d12c63d3c16d40dd8136037406580b70922016c07882a5236a091a078c3b3075a450437d86f9051e1bfc0138a6114660a6c2608f4f24ce3c7c64b40dd81e2037497640f181ba016c05b87470e9a0ecc1a483470d8a4af40c740dd816e016c00e80cd896601ba065c05b016e1d1c3a68349068e0944362828318f2032c20a92ec81970ecc9ee90e4816f016c00e806f00e202dc12886e727ba53fc9038303016e016c00e807100de4f74a7f82b100b60074038806f016e1b9c06e93dd29fe04cc07880cd019503c61218916819b016c00e8071016e1b9c066809b01ba09743ad871d04a2481ca7f82a304764c0402e80cd0136016c05b801d00e253fc4c58c090e261fba06ec05b016e007403793dd00c601c4a7f81d6819b02dc128801d00e2016c3c390d7017502de02d801d00e2018c05b80dd140e1bec07880cd033218b410c809b03de1dcc14381e10375066606684bf00c602dc02d80dd140e03c450189c913f61d643c3824f23fd033603180b700b6007403780dd140e03c4501872513920d1c1a281990eb239443c389f7035247fc481843911fa112c06687f1185624820d4c063016e007402d806f01ba281c39281990eb21edc4fd875b0d6639444fb86fb139227e40d488f311fa429c3f8939f12b6043c0dd8b4f01ae24820ccc063016e272402d801d00e2037450380f114060a7c392810113fa18143168a010432026c2d69477051a23ec14288e50f0a18ec33f40f18e4a1b6c8df40dd80c602dc00e807100b61d7c06e862d03aa026c0d787e281bb018c05b80dd13be27244fd805b0eb21e1c078890b11ee06640d7c05b003a01c4604885300c61c4c18a41a980b61d643c380630eb61b6c0ccd1ff140503c6391830b0ebe4ddc3b481a912b50376031805b003a01bc01183ad0e563d3c03e819902520b4205bc05b016e274416989e723ba111a05bc05b003a01c405b87870f361eb43d790d714ba4c9452b40b780b6026c12e80b70e4a1edc3ad826905a6016c04d87b704d502de02d80b701ba1ab438e872b047a03c453e829b054223cc88c81af05a627743b49377097e13044ab8765139d06be4f98769097e131c26081af12b103c6078805b003a01c403183b5075a30240878301038a19740f040f180b6037439580f085431c1c8ff870b0d96166413889d281e308d44d482d31355037605b809b04ba016c00e807100de018c1a48343004e0d1472881010eb6305c06386db046a0374349868b0b1e03c44df89a9136e26c448d89b9014616741f38e330a823802078c09b04ba018c02d8c17016e1d6c36386db01ba1a2c1218a7d23ba0a6c38388fd115213dc078829d838a078214dc9d905a627ba06ec243046a02dc04d825d003a01bc02d8e510eb61b6c3638063182e03742cc84690bc225cc078898f13164774a89897681bb026c12e805b003a01bc05b8e510eb61b6c1a18345072611a205bc09b04ba037405b425d80b60074038862d0d4e0a3206ec0dd04ba08a6169826a81bb016c00e807100de302406e822905a62762114c6bd0d6a0a9412388f3223208d4121829c81bb016c00e807118121cac11e871d06920d1c01183ad068a27bc4e389f323fe23cc11d91191fae1da425f84c101ba279205bc09b00b60074038806f00c6008c1d6875b0202305c36d80b713b20b4c4f78f4f00fa02a409490a2816f016c36386b30d56007403780b7054a1c1c4799119046a08a412182a10536278a150c6b30d560a76169897513ba26a49bb8b4f12ad0a6e1d98343075a26ac4bb89e913e6179c5a783e313c22564273834d098e3e7a114c05b003a01bc05b823506920d147a791dd04523f5c12189728177018c02d81d501760862146c06300b633940f7426b80c6016c0dd824923ba27b2134c05b0dce097612489d6848f02dc8ff87070d9a273211ec30505fe27ca099c0bd026508ee18288f322321da412180f08453008c1d683470766139c06e82a50e0e23cc88c823b045208d44e14229854a0c1426082290ed6288432189b0847708d44d94229898222343b589670c86255210cc40713f6280c3d48a0083cf11640ebcfe912f107563b1840113f5072611f8249134106de31d863d1b8a27fa0d7c76513c906a625f8765027905e61068bce82e71c04031805b080605e490387a90f5a05ca0c7c05510a6322a0bcc06313f6016c2018a3f240e1eac02a8a3c82e70154500416b8df21bec20141698d261a3c3ac413d93f2130450340f181e2263a031c01d00c601ba067c283051e0cc205dc6db240d018e05d80cf00b6018c19b87870fa21f2c50e8a3f26da1b9409980b713a2025c49486cf04d2063402e8c7b130502de05b813c8177033c02d818f2106470c0b4936d212a1b940bc81a92a2202ec0b983028177016c067818f210605a437281a909da05e4429834900460eb41a282b3119602ec721828b28a222dc4de859702d6368205dc1af0f2e026c06780ba835f016c067818f210605a437281a909da05e442990950afa0c0a0d4c7bb215905ce0b982ec82f3) (ReplayFast.packedGroup 6 0x24d2036c3f9004e029c06a809b00da02847cb834d0f2a2852069c0a7016e016c1a383450e4a4412068c02700460154053809b00b61b8c903805f019b28543ca8a188197008c02d86e304e2175402a920700c2263a050c02705460fe40118055014e035404d80b700b60d0c1a28a49141e1e546268f970b3240ec90389651f32028205dc02907f2008c05380b700b61194052c8db0322036a036c923069a24aa014c027016e116c221845d00520a8c15289308053009c01180a7013602dc02d802900da1b8c0508a49125628b4126879501a2035c5268ccd101640ec956859912ca26dc2d08d03148901b60138023014e026c02d8349068601b43ca8a490c52174c2b5406d8046015402d920700da174c52640a18dc61b9c4e9406d8046015402d920704e22932014c343068a00a42cc83928053009c01180b700b601b401480a50146244c05f82e5123100a603680970a66008c05b805b0052007405d89d912621b9c050894d017e31e413682ad036502ee01380a701361e5406580a70136009c3ca80ba8197008c02a805b123a175c49a40bb80460d0c1a283930bc20174011805500b625d42eb898e80db1b54011805500b601b405d870911fa1fc406592070dce273c297891c8197029c04d80270f2a28dc29789348177009c0118055014e02dc02d89d9146624c437380d1240e03bc530880b101a429c44288652632101425f896b0922148c0b3894d21ae0bac4d1406d8046029c02d825900da28cc49880d1163e06540b789a3131618b42f0869c80db1b540138023016e016c38488f511fa22143f882e505ce01b44a280bf133501b601180a700b61cc406b849121ae2462013c023014e035405b806300b609e4501802700da1b9437186e713ee27f44e4834d053e27d4221845d13f224840688ccc80db018c01180a7016e09e450180bb00da174c4fe86cb0bc225e415385c913fe015402d9207140e009c04d844f0886117438489f713f2248447980d11172438c3b088d080db02ec0318023014e02dc06a89f5019625e42ea806d13f9032e031833c817702ec0318023016e0f7c18a40bb80c609c44fe80a701aa02dc4fa806d869a27dc22981a0804f008c03180a7016e09e402d83490686166401386e31891009e2cc8a0323f227f42d981f08047018c0658a0100b602ec03680cb14ae03342cc80a70136018c00e8023004e0d143ca8a5d240e09ec1438ce1021e07243388276819b16641a483450d661b8c1168162819702ec053867d013501b605d8599014e035405b805b075a1b6c22d914f222e0f94903860f0f6a01b450985a5142102ee05380d5016e018c06e80f113fa02ec22889f7069a32ca05dc063017603c44e4824d01ba27f406580a701aa026c05b805b076a0eb480e8a030e4a40ec378829f019a256c4fb834d13ea110c4fc80d321c612fc95c90e10f0223cc17e83230b5643bc85a89ad0b9e06f44bc40f18492032a06ec0cb00b61b8c03183490686043c124824101ba265a065c06300b60d241a18a0101961b8c08781c901bb069c9ec40cb80c6280402d80b7014e026c0658a570f2a297481d89690e4a02ec4eb829901aa03345118cbf1426110c51880d321c612fc85b93da819b029c05b805b0dca12b43ab40cb814e035405b84510b6a02dc22f892f014e3edc5a140bb814e026c05b806300b6094437392070176280452e879514ae114422f88e908b624bc5098ce9168502ee02d86e704a2481c053809b016e018c80e845f08b602ec3cc8e52817702dc22f806307d62482053c05b016e1f34031810f075a0ed43dc80a70aee197414e81ba814f029c05b805b0f921f3405d824914ad02ee05b805b0f9a02ec52780cb00b602dc3e689d70452029a065c05b016e1f343dc806d0b32029c52e83050dfa0a943c3806306920d1c1a282510dce1b1438e870b11e644643b3863b1b8a06ea05dc249014f02dc02d87c90f9a018c5008a03014e16642d185b703e1029e031878700b602dc3e68a010f72281c05d87c9140603341a48347014e1b1439589df0196242c47b801d247a272471489f7037e01ba053c063016e016c3dc8a070f92280c3e68a010f0e1b8c37389fd13922f5447988b92232032c4ef80a713fe4e748ee89ac814f1e1c03180b700b61f2450187cd14021b9c4e486e313fa2f5447a88450dca27dc05d87b9140e03340f7834300da037405389790bde064c5c6845d1241037602d80b70f9a1ee403187871402281c3e48a030dce272437189fd17aa23cc88c80cb13be0ed41d682e123ba198a066c25104a627244ef829f0d9e032c48588f7153e1c142cc85a303e1032e391830b06920d14a8b8767036e26b205dc063016e016c3dc8a070f9a28041da83ad0dfa4a544ff863d0a3e328a05bc06300b6033405d809b016e1f1c0658a02816f016c05b80bb01361d1c3a680dd00c60d241a1834710a633943628ccb004a319a065c063019a02ec04d80cb13921b3c14f805b016e1d1c3a689fb09220d241a380550f6e1b1437f813d0e0e23f445484f48177037403180cd00b61e1c06a80bb00aa03c42018725240e4ab486686e50dce26b44fe89f713920d344fa89fd14060d241a2823112f23f5c2f089ff0d2a47e429281c10c7615fc95c40f181761e1c07840bb81ba03340318853140202ec33d8cf281e3018c066805b11b6)))) (q (q (ReplayFast.packedGroup 6 0xa6496a81e700ee0b92095c0ab04364b041ed8c771be2371ca5b82c3029216c4140825910b20e949448e1f2266517a042c09106820d840f49097025631341c994c712f635f46b78d9d1aba04f41678049006214f418b8085271d04ae84b909f025204f2042c08502560c7a069c89f1c323dc40af8e8881973db479a8e1502be3a12048d091019602448e18d4907b61d7416d82c91d623b0c6ea8eef1da60764018824681231a0406583410bf20b6c6a483db0436075494a846b0092322c75883831d86034c0ec803102fe019c161829b11f23bbc0a4927b1baa09644128859007649d41d285331df218c434f873921461d2c17c822d0492123c0488b3f07de079415c80c68197425c06580ab025201bc039909f003200b40fd831f062f35746b78d1b1b3235f40ec824782fe096c1bc832d2395032e09e824705920d0416d80cb009200bc18b8379068a395c7428e6304b607648e5817f06590d160338c6f1eda0a6c79a40cb8d020b6c2fc81d505920f6c63a8de51be238546e38dfd00920764018817f15d616c41618379077649843fb885910ce0e942998065069e387c31880eb07f2032c955874507e6123a123c341048e32b465d8c7d18ea01241a1c0690535057e0fe815e827b357468d82cf006a35746b78d33027a346a19ec48303a90cd61fe825b109e02b2196d2f910dd0a6e01a817f0586080c13b808905350c7e2419120862f3e747918dfd1cda50bc7a94315824a0cac39f919110c20862189d27310c20e92187c26d0dda1d4425d4309a0c60c22185c383023e3752182cc7718ea1b12114c25304510c0e7a98e6318de37c2180c6bb0d5a108217fd3e329e2123c358857081230244047848e85fb2004413827885f71984877821e819b06f4066875685eb48ac0d042ed83aa17e41ed929505da30d417a8c0a85e30eec2c142ef836a14b456d42eda62218c437281bd0ead0bae1778b3285cb049c01583f70129044e0e9878102a640dc00f811285c34cb429842db83fe082478d42d585163e2c87742cf83fe35ba050c0a10b2d0b2e39e91a8856710341ac42b18bf21a0c32e424f8d06093a156c5070eee466a155c47317fd09a62fe8268855314442a642a78112047c05642a581f2208a065c3db0bf21a0494a80cb11a90a8e11d817c854304943a1829f88da309a087c827109e043a126c42f04990a7639e8f8085371fac1d493488533147c1ed821b25820a36944932684f300d4092820904b6213c104825b227508ce0bf803501120b0c9a3825b103a20ac8348197046607ca13bc11f0112019c0bf82c30fd2206482842718e9e543c654426b858649ea116c3d704a608b43ab8585248d094e1eb825284d3121c0d0425d9f5a3ec206ec12301b9094e24386010341093e2fc91ce849b11f427d921b22b620da123c5f90d02034c1ed9294839317ec0e4424188fa0f640d0423d8ea2535211dc2ab04c906ce0479033036508b61eb81bd04530f5c94a906103410866104825b0e7e0bea0fcc06724e107c608f838283df06f424741e789a213743f1401d803a39120f0c01d1861075e00e8c6481c700740714059803a0162073c01d01cd070e00e81c283ab007483341d3803a47f20e6c01d2831072600e91e48383007432b41bf803a4cd20dec01d0e4d06ee00e92a2836f007439441b3803a484a0d7c01d20b506a600e864a834300741dc402b803a00aa0cdc32509ba026a0ccc1ff042e17dc8eb4195a76e23220c9cb191e25004e00983a726a6066a0c8c20d031f1d0c613417588e60044007910a82e70b0c0448f4082df508475e416b8e6a0b420b1c0112489057e01a825b029104f612d811f029104ce412907503f1043e4008827227503c61c181390b6246b441285332469034e00e85f920ce1a041ed941901a61c542c28631239e540466e40dd8bee11cc161881f0dbd036e37e8e6081af104498840d584022f3a069c01d0bf20f6c65a91de81a304ec0aa8f3107050336358848e819712143b980cb0b0a3372065d1a70e8a474205bc469016e119a05fc6ed219d02ee24691a4816f1ba48e240a991d647a40af40a7803a0c7ca0c90b6814b08bc9ea40a1803a07340e9802a8137007460594c50f01020e1c5924880db0f241bf836f23820db2031c283051e0cca02dcdcb02463892014c3791f91009e1de945680470d4c84584b0803b009c0118055014e026c05b806300b600a400e845b089e11745128795145240ec36b92070dce02a42838175216e02fc4c989e2803b00a405b84ed003a114422f854300be249200ec029004e008c053809b016e018c00e806d144a1e5451486d701a6035c232406d8046015405b805b0dca114c903806d00be009c05380cd013501b601380a70142026a014c0270046029c04d80b700b60d0c01483df0a3a143c0368f2b221e02ec011805500b61b8c90380ca80db02dc01183df07f2009c05380d500b601b47cb903b255a020a036c0a701aa02dc01183df004e026c02d879501ba117c052402987f2009c05380d5013602dc014806d08be034406d8f970f2a037650a834d1491036e05b80230dae01b4031801d01af4d6405440d18046015402d86e3240e0344065c0cb14310346011805b0dc609c42ea8027014e026c05dc795142a01844c5406d8052009c053809b016e02ec22280d300da0344050c9310f2a) (ReplayFast.packedGroup 6 0x31bc7ab4183959a2b141698abe82fb0fcc1f7846281c30384015414b95a62b443c48ace829348149bf8c4e82872b5455e8aca827b2b0c55c8ac105b22aea099cbb1175e1e845d0412790d62dcc5b64113864a026a084cadd017302e456f8ae681ef0104047865b01ed03a6620948f187e1e3c60840e581ca2fcc60040e581ca0ba416f8bf881cb2f8416c8be681c7338c10f866281a72f8ca778bf4818b0c94190866280cb52440c18c190a6a1e74610405380ca014c6c5806500a63cbc7b080c51cf2026477090971c0d0316032805301563b82029c5f907a6014c06286810b0e337487780d303cd031606280e31a92428402940e3807e014ca6381e923e611fc24085f919f2055c8509363083e48a40b5824f262221f419b8479083a09b485240c580a617e467c91f3018a05ac07190831a66047c68d40e3a98e07a46a48135154e467469940c580a6531c0f485f919f207348f9816b018a3c6c72b82db05862bf40718aa7023e3ac484b8de481c704d407140c5a3e617e40298cf902d6531c0f480c507ea0b6c57e80e505ae0b741718aff15f64e3458640e5954604d443e833715fd031601891f30bf2014c67c816b298e07a423581fb01ca031435986c119e231f465d85710a7a0b0c59e40e59cda3d4c2c8817f01ca37f412d8089023e065c97a810881cb425c76940c58bf2014c67c80e9018a0df47448f7101323862062c1fb23e617e40298cf902d6055c02794c703d20f4c0729125026a052c10d807f042a044c06285132512049c0be8327027a047c70c8df128420e6c099413d9d12398c7478cd50cfa410441f824a8227086c0299125029604d40ab94b7298e07a42fc8cf907a6044c55385132512049c556817d235606fc15b8ab50f262ac2072c5f900a633e41858053039a17e467c80e3298e07a409e811281c7013c1e9806b043601f40af80e301ca382c0c5413d80a6531c0f482b1024f055c027874f28120aa421e92e68227013c1b8933b26162aac0c580e100d600aa074d08300a503160ab83d30bf24cec59b80ed05c62d82029c0c523e603a4168804f00a503a634083d30bf2161c87791f30912044c069c287172d032e29e8148818b0f4c0628f35113e3574758931b212e02ac78d82db1bca032c72b85b11e46219c1be91ca818b0a640628d49212e04f2062c299018a488c0279131298e07a4065931b01d204e447c82b08197013c01f91f30702050a062c04f053247cc1e985f905da01fc03e80c501962bac06983752616510426d83f30ca20bfc24781bd0c61034e065830301a6436473680991bf9032e7428e15023e032a062c3d3009e01f410d945102ae07a48f985f9024e516c17084db0b16031411442b190fa0cdc554429985320ac484f81291a910ac614c8d7d05620df46ce42ed99ce332c6788cbb057f0df486c42b19b3a366486c8d6e853347cc245848d009e055c14c91310702521a14cc0ab05324fec76942999d863b4c77990d91ddd062639a82cc8227044c0c48052822747cc027811305a109861e985f90d02161ca5640e98d060ac2062c41b01d20a54388826101f6118c15f94810189014e8f983d30bf2226c340858705a243bc029821e831347cc245848d07a617e43408587252a52b488481890c61091e902937f059906263a5818923c1087602782ec822747cc245848d02ae0f4c2fc889b0d02161c884821d252618c466e82cd048e0a6408942eda882110c1b94299a3e6091c34185f90c5e1d2c14c42e5905646dc000421984322d2a0a1c3d30285049e84b803b024d0b8602783d323b6384c32893f6824f013c1e9821b1c26057c09380e285a30f4c2c38cdd06e61cbc26c42b187a617e43b982b10b1608a43a586310dba2a82167c03b025a01d214dcfab024a38020c4c3d30b1614c40c482fa85330f4c94a91e10b16187c29842478222384a116c325254d08665b7878f16e104ce01c817f18be0b0c09941e78bf21a0494a81a1037e15bc127415f975601f20a4c30920e5050e8128371086e0b92078c3fd18650246092812a80cb42440a1806501220d840f494c703aa03c4626839302920cf424082d11c5e2cda078c14303aa427c83f811d01e20cf484180d7090211fc2b185530c5620a41828cad1976057c63e40f180ca050c0ea8091298e0f6c2fc907f03f6427c7588ef31dde3b0c078811103ce008403e41e79de60dec6458c8f007e470c24482f5091a3754778931105fa0f0c43982e1230905267588ef31dde3b4c6618ec2828701946a4408585860212032d09100c904ae277846d07fa00dc2ae408583fe048c1d283ff10b101960328085258202441a0836103d231341c980ab212e313ca638b370b2201240a1812b1cad050e1618df1023e0d1409a8aaa82573a246e3853d04b62d648f38b288133047c0af4065a12e02141ed809103d202ac01f90a1213e41fc08e81fb298e032c0328cad1e3632bc72b82c30b6252dc42c83a502923cf2032c0850156427c08e8065197631f40af8c7480cb02141b08091015641fc0fd8031213e047402480d306f6428406594c7258200fc0f483db0bf240b409582fd0ff220f40328099197a52dc0a4814305da3ddc10a86690656092a04cc341010a02ac84f811d2142032c01f815f013231fc42d94b702923a3c195821882930a041ed85f9205a086c34191330e2e)) (q (ReplayFast.packedGroup 6 0x58e103816285df1d0c1dd854106a60bbc43783a928210bbe1dd92df06a50b9e0ed853b006a45449e292f08293047c0c08477029106963a181a4816302c401542db9ae6085c6dc42d1a2661f7a152c7cd14d50016106825b03b614ec00242a18ec20c5a133c69d00a61a6a127c1db164509161958c1a838715049e841a5991a232430d40f18a7203c20cac5f305b503861b7935701c105d62fb821702ea4d9a0a4c2c31cf903d6044936681b70eec06e40d381a6502a05bc37b25a5014605b80db00a23b4a06dc02500a23522011c5f3004501468bd80b700a23e8c1338051816e01447ce80db1da602ac736820d02463d4c0b1808723b6384c10a813b0745036e05b80511af902fe23480bf08cd01460128d99004a352419083bd004a0cfc06d8da31ade01a410093371b3a03d46c58c6708da1d0c02883691b4103d62fa8069006611b41de833f07860de49db916110ce21cc91b91cb25a60fe41528d1a80a3161c1e98551071203d438982d106120dc42f281e30abe014206fc395102a472a06dc3bd004a357401981d90a8235bc3a1820481af451c74d40d38fca0c643ed40bf87da039a05bc0d31dea53440699007016e428483f914d1fe23f347b981fb200e33cc67a8fff03be0dec36990051b3e427c84b94b701560f6c08e832f1d16052405f82c30b62092442c8b3517ee0be41a787390ad902de01f8381114237a42b480b71b3d034e190953101ae034c33c90a101be3f2c1e183411fde311c2368d9d0156425c57580da81bf42841068fef1b3a02ac84b8aeb0156476c7098e891ee2085409d83a302c5034e06b90a101ae425ca6880d701a6056ca98832101be3f447fa87591eee0d0423683bf0e8629642fa92550dc1037e06f8d9d041a427c6c58129017d037e0ad820d0156427c19e80df023a0d0405f8c4701b73dc49998e88817f41fc84f818d03be0dec1a2851f01b60cbc0b68165017e06b40d3835516ca29b457885e9165d02fe0229311081a115405f82ef048a07b404a81c281b741fc06d9311069e06b496a8195063622ea06dc04508aa15b43f1872505c9034ea6880d7041a54c419080db1fea400c3ac874303be2dfc5dd8c63034a421c5fa8c1b05ce034c5718129189d06565978b3f05a62d3206dc20d008a0e0428f9223114237a42b4840d016e036c67382a118e9036e45085690aae0d3406d86c507a646843b681bd01c61f8205bc15726c602da06fcfc71cf2058c7b040d781ae0e046f4841711423be46478c8b1a9202de1ea804f2616510406f843b0882149c12780b681af54c406b86791de5035ea9883211df23bcc0ef81951dde4e9406b84110a224a4483f9083073a37545b58b6509f20d844538a6d11ee028c9cb8b2f16362df20cacee1077e3b0c37080690bea06521b0c44b16ce13042618b8115e20c949df434f83d20e745cc434d9b32427c236811d041a1d0c613866f1b410d26257909e80a3147c62186c500a244cc3b887e2868b163445040f5871203d421b90ec800b452c4168004849f06f421d87db0e5a093c0d0432186920c84a69914d1e6d0c861a4832121423bc2190c321068a0d267cf80251b350d167fc8ff70cf20d241a28ff91fda00fca1188c910fe0b940de83c11ede0bf47e483d51b350d267f68ff91fee508c46487430c7619e47b78217073e2f74743822301563bc2190cffb06423fda1a2cf3718a2076c29d81e916e90c867fc820d1fda19e47788f6f0dc223246cd83db015616c474342e58eb615d42b4835e84ef14e433c914b119a4224740422f806209da052c0a51de202943c380531dee1d8433a887d045e3b0a0dfd4f90efa1cbc0d040a5814a06fc0558e87212e424470b8f3701323dba0dfc1bf015602920dfc1bf05ca19d43b0878700a60cac11780531cc6425c09a8df1023e2b94a338acc845f085c1909387183a08bc1a241bf85ca19d41e38761037e42441a483bb1eda0c5c79a43499e463d4c18bc217062d06fe17280a5037e0cfc05586750ec20cf417b8f6d09de1ec4487889924e6425c57542f780d20bda1a2c21708de2f7a17bc675078e17dc10b82f6837f3e740df80a505ca11b47a983451f1e0d1e33a85f7042e478c62e434587aa013c33a87610bee133219ed3ef065b11dc74242f790f23032172c0a500a60cac8488f3b041202ac84b8e8d1c3a3dd423b811f04b60b0c8288feb05ed09de12d820308ee09dc161811f20a220741728818814b366c18f86750ec20c443c3805306560c849c380a518390c865ef946717910c7e0298da0862f17dc9b293510c91033606681a086172ee43ca8ba2861310c41b64305888a51e20c4c18903410a662178298829351940a442cb841a0b2a17ec6732801058e1df816285db0f1432240d1829a0342170c20105c10b760fe82dc80130f1400442db80ce0b6a14cc3d905310ab624382ac85570efc155421d87aa08720cdc1a90d160f6c32a819b01010b8e034938e807300e497942e18cde132216ec6730b1100261a0800885b70cfc2e342d18712170a158ceb729d1036e149828f043e036a154c6af0d721d5a141c283052607b214cc14d24dd093e37d872f0d8a0fcc1f7846481cf039c21c40e39102038a0f3cef903ce3bc2114c86b0f1a1e7c5c241e789de3bba0dfcf9d09de3e7a028c051249a0a52029d09100a5062e7338f791be6) (q (ReplayFast.packedGroup 6 0x423c08e8d8d1a6a07ec6b882170da60b0c1ff8da710b211c41658dac804f01d40138137026a04bc08e83b9067e0ef4688838301120fa46a685b91a850fa61c893068773009c09a949d1a8901d60138135293a3514013813507d6353a013d49d044a0ee4112802700ea07ec66d83e880eb01d48a9803d1a81009e112852b004e07ec03a803d0402355a295d49d044a0ee68918d58804f0e44287931f0722448c019850f044a3504a6c916f075e356c6768f2906f20fe439c8026844b089433585f3077252748ea83fb04163f721fdcd7b29b235121dcc22523aa14aa112c3b9044a35fc6d3803f071a49945c881d91bd2352c68e818d159211c40b485d522d63e4c58a42258c7652746c18d45044a11c46c08d89054235aa1dcc3bd06960cfc0c685f30c7614b4287852f0cde008c1fd84b107f20dd41bc88c92522364469c83b900f236ba297c50f07220f8c1e483cb0a1e0ef419f85f30cde008ca2484b107f20de446492911b1e01e4698452da8920de4295cd8d0a4f53646a542fd9a8e350c17e8d4e8a4b0efc6c78d37078a4e82291c473083911e66bd8d2f06820f1423c44d99a82425c68943fb9b06512444f42319b32508c932838f119a346c26c9041041d08ae33785f30c7615e41708049207a2ff443b87ed045608c429986ef276235ba118c5790be619bc0248bfd207a21dc3f682310b7508ae2bc866f07f614e411585ba8a4330fc1ef8c3685ef0eec19f82f68a331ac4a1f451586f25122288c673253d1416101936e89eb3a3410b8e62830b061444544f38af20662275d0910049139e10682091f46424479144e3891205541ec81a1237a48cc04044df8bea1b8423994dc89b719ec33a84751f4910a6302842885430f1c33a82a085bf3b0c7708ef31d620b7477b424f8cf2093a056c3c5042e17dc0ff80690dbe43e488588071072003c16f80ac89b314cc2a088a11af90c6e18d808089a7007c1b340e1809e0f5407044d19a360ff46be44cb952a1e2454943b3879e0534a5c850b19a24f9c5bd94cf044211bc22583b285bf0b7c8aa42c5877a04d4a5e82c521b5131626581a088af11c41f4d123113d009e013908b246d083e1079262858b0fe439c82c487a3454c09a850f0c5618bc9c993f907d103b697187490c4e03b42628cec876b2004418936507a2398c01a83b487cf167c37b42a5898a12d2112c47d0a060f2c66894b9026a52f41f3843d08ae0a9411244cd8a064c1c7b493a289971e8c27084c9890e1cb40d044c78d7e180c37b44bb807e4c8225cc38b09a512de19f83411da112ce33a940e872b11b41dd833f0be6489c1ca44af8a8241ca253c3bb27ad12968488f3a87630e4499541b387620edc0d9449f87164caa24bc69700a10ee689b88c70a560ee2174ca6705d229ba249cff91ede058c74344859c3a37947038e1905ba37c223dc3c70b510d3e0ec834e88f3019c239840288eb014c7d1446786f63b6222ecc4509ed116624b8cee85ff1554a5842638eb2098a062d0910bf2014c1e681a1080a0bfc31880c5085a43c2167c33f077642e2054c03b059e08440544447880a105486a92a88887140c204443786fa0de47f044218e7619dc21086070c2d10c68d0855f0bc910b628d912685d717d464688c90c29087e1c2837124920f4c3448587228a4f04a5084450bda4bbc10f809b0cbd0b5661a82d5013504f609e873705d510aea32816b034110a6334867b00a10e9e3c383a6884b1cec61c43ef87de44f2210c73b0cee18520f7c4830341074e2fc8053079a06842538408818b07bc0d040a98bf2014c1e681a1091a074c202808f025a091c84d80c501510b9e10082e6883f06f4172437f8d124f32036cde502fe37c2021c043275a0f241bf9321264601b21d1c3cb074509b68f3826d0dda4c42162c54106a6083c162441d877e508c3a19070882f058c7a942058a7600c40ee8204872f3dc40b18e8883af0f2c0eb43458dfe0d1219ac12506690b9602282e4800b19e400242718a3209c2009c39700250bf61e282fc86ab00cc1aa4299890a0a6220ad05f00a50f861f08052881351fc0294407a08e014a202c68500a50cd601b833488070efca35423383fe08ca138c68d04e106661e28198880306f43a943f78af216f2009c00700250e662528399093d0fd61e6805287d719cc2f9820d1fb90b761e282dc87cf13f469441d789fa20240eb8d28804719bc0114349869237a21e8cdc7030237c2112c22509c50ee61e8847d0341089611284e0876b096c15343b38a0e4b721d6c48307590bbe10783fd024a0bba1d6c12f09710ea627384e5090a121c1a243a78d0e01421d1c489034105d60ff8174873748ec0af42f788da0bda1c4c3830302350a1b9c1c51a150dbe1ec826902aa46f490b808086d311f412083d906d10db6684861686d313ec11e859f228247b21b1c17f22fd0d8643992d2828f3df41618e94822b04a40a384891e7204520cec2f3033902ee01f83d307020acc4508c4301750d56018802f1bc50d3e044811f04b6337a1a6c155237a020418d8188868b01145cd907b087a0d6a17ac12307050b3616688a081c30e0407040bba0f615a405d42cd8ac60bd20c4c2cd0e66062219ed1e121790ace1c082b2865f0e0435091c1226d0bd68f682f486430e0498543199cd64edc738431787aa013c21b843302bd) (ReplayFast.packedGroup 6 0x60a02bc53300220fd42fc81a10152025c434805703070a7c6a59389059e351202bc0431cb60c7a008c043002242446b340118086354c0c681b30306010c0548097025204d46bb826d1a7a36ac1018d8718de004402b83428367060c02180a9012e0c7c8fa81b304764d8496d41b38086354a0c1c04321220c7c1118183036607a4a6b8c7a8367010c8488d670152096c0ec8209044635dc18f8b1115f6026411c8d531a7a2cbc094868f0c56427c6dc8b2d0a7a361a0c1c0432122359c0ec80a904b60c7c6bb81f3058634f40c181b3164e1a3c0f441838582010c18f832b05ae354c6e081290d22060c11b8ab683e7010c8488d6704120764054825b005e0c7c0bf8505104a41d40f9821103d21a3c11a81b2842308d459340c5880a17e4108887523ce18c2054c0a9018a347c84b8d4c818b03140218443063d031602182308153010c18f80a9018a361c9018d24818b10141fa8043063e03140548043063e098684b92031a8902a60548261053e34448418d4a853f10141fa804327260c7a130c0431b56420c69240a9808602a4118cd250457425c6a940a980860c7c1fa8405015203169c98d10815312441a584bf00860c7c84b80a9018a13b411583e0818b010c18f9097097e0d2c24880a90462351c2fc83f50342031447682608463010c18f9097097e0d2c24880a900660bd420283f50bf20eec236837918c207ec06288ed27120c4c6aa422b87220312021c2c505ba010c14f813105fa454c0398129046208ac1048217061908ae1a58d7129ae08aa186c2dd00860b1417e915300e604a411881d90c76088c1868af8846308c46af430d8262010c16e82c505fa535c0f442fd8c76088c6a1821703fe34446a081d904b62be49a28b8885bb010c84742db96a61e345a842cf9a222f2c1c142c58086497a14fc04324be010c84882c50b3207a40ef863b20fe088c3778d6b053e3562162d091008604c431d82c529561a3c94c83551ad635646c081fd26ca076415088331b12410447691b124e90b1611181e9298e0b6c6b9889f053f07f457c40438262010c84b821103f6535c28e94d909720a7c1628d6b1ae614446b642c582fe4d944199041058a0b7482a8d7a858b348401881d904b6141214fcd57113e1b4c6ad42799a42472c6c1422b845635ca118cd5709b203d4695422b9ad6032c68a41b397d208e45e24043842235040ec8043042e350a021c1310c7600c46a180690bee4d9441988311072410446b850504b6344484191c31a960e0c0428d550d2214246a683c7059e3514a55804305f904c66a4800d1b3e04c48488d5c826300c40ec8d6f26ca20cc820850504b6008e84b8d1a801b01d4006802321063662011c00d00ea008ca1188c90262048c69994bf250a35f46cd94f71add04c603a800d004604c4a1188c9077e18ec11183111ade24ec1cf92191a664a146cd402380ea3522006c0751a36008c6be800d09a215640928379083a362c239846d1a66366c43d8d48801b01d40068d5d025b00f418e402380ea008c6cc905300ea36640068d5d007a367409692251b15008e03a800d1aba08343378d1b0c761d0c092914d1b3a04b46c5832f07020a7c6cd400d80ea07640068491284623348db9041004600fc13c82311a36367491191d51b15008e0068075284623348208d4903b2082c6be80232892134409880f9231d064684f8d7c801b01d46a48d990a2604d40ec820b0cde17cc8508d7d067e0ef4011830d058a0fe400692d71b3504b61bd822a80eb009c24886050c7601d4096803f1ece06446a093b91a9e0834a1181df0e86232482788df1a8e0f245ca841f0446350c10b8b93073a2c820c8c075025a00fc7b3802703b2508c46691b7208209e49018d10825b06441c48d1100ea04b46a2833f004e0efc6a181b3284601a41d188c9225e35321c4c1911a8a009c31d83fd024a15641f5841d06f2353c235846d1a8e35341e48503086623b4262419180ea04a403981fb1ece00f408a9097004e0efc0c884d91a2e347c0ec830d0a820cfc1e3846d001a41320c8cf67007a00b408a8027077e06446ac8d8108da0f1c337863b044635ac377824f0b520a846c189bb0d2636220c8cf67007a045401383fd0322009c1fe812900e607ec7b3803d0be619bc011910d1aae14e417b84571ad106460118d6080eb009c03a8191070634e4a1188c9209e237ca6c8d30844b4cdc696419180ea0644013812108e6019c1128027077e508c20e88c907f20ff4a398d8309763642112c027024211cc03383bf24860fac20e83f91cb60fea0c8c0750322009c2398067077e3444690924329b234620c8d0971a9e480c03ccd45266e350a03ac66f004e01d403c819104161d0c1c483b908e6048c1128d45212e345a1dcc383212e343a1c4c02700ea01e433781912846233482091b7071234bc01f81d904f10e26013812108e6019c105866f077e1d0ca1188c928e60fec112c38d184d06466958d59024611cc1c6819080f301d4013807907fa008c69581230a4501e603a8391067e19bc01383bf0be61364a2484b1119208941c18079260e3532112d09729b20de468c413786820f145eb4075a772009c248820d28462324467907520de0e2484b882f004e0efc1c894d908e2334423c833f0a4a1aa490c8d78804f08940138d5f007a352c89194d91ece))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0435e86b3050e0a1413d9447289a0f9421693e903da0e2c22d87810672164c46e85f90ea615ac0328adb1a09034e01483cd00aa4e4c62d406da31600a602a8029288e316c06d8c73050a0a1c1138c710d7a1e1402a827b022e01b463686b703da19cc0ef8b8116f2190c58e406d80521af402a86b307221c4c069875b00da52a208bcc6b00520a1435e878500aa1b0c1448251023247c48c48c5902c2315c21c811f026a2a7206dc285050e089c6388c6b0d7a1e1402a87610cea33fc5ef40298a3a316c559802901b6146c28e8ca481b7143c28e8c911942321417b8c828053147464a400980120f3c008802880db0f3c008402980120f341e7806d0052036c6e04029801200a423683c9079a0f3c08b8dbd1b2611c46db86d31ae9045e03a84711b7219e408b8d870716427c83f811d03f6063a08bd3371aed036e03a8dbe805300241e683cf014a036a004c0091a92029408780091dea0efc03683db07aa3b84012849706823b4c8a68ef108da00a2004c10f014a00246cd8d9f1ade0efc2fa8069001a36841e98d8b276e219c0068da107a6362c1df83c1212e346c01781171afa13448894117a13e04a4053c1631a65002608780a507820f6c0a180a7001202ac24940a7a00a425c0558e1b01ea3a2a004c00907b60f0484b80ab00d2058c6e38e8d072a39b2004c3d50782002405581631cf100262fa83bf08da01a41ed83c106824edc1d5881b0012425c05580a71c3900261df85f50012225c46483bf078202ac84f907f023a07ec3a18397071e045a0a1c3d507b6043c05283c11ede3dcc7ba8f61212e02ac23683bf0be60d040248df11cc607e4090830710e6465c464889709864c3c1ba83791ea641fc0fd8743022f128c1ab861c821f0004086c0191d8504168e5886f10da20ac40283348003425c000406d814a13bc3c38491020a079c0868f9f1b360f547e4837900da3fec1e090970156000470b8e87032a3fe2086c10509de366c1ea8fc900da3fec248878703ce02ac83f80e11d0e4fbc0fd8ff900ce44b41df950c820b13bc03683cf01b736cc060c011001a36c2052c3d907960f5c03dc1311b4101b61ed83cd1b3500d616184de803303840088001212e3b4c00c80532122424c841811d03fe3bdc1c18eb1042e00d41ff8ef3104a474a01acef703fe3bbc1dd817501ba0f1c77092311de10006848801900a6038403680351da63bdc1c18eb11d8607c419f927904b6080c1a18833236e4104000403580da006402980351e763c6c72b808900f64d9c79a407b8032395c161811f00a63cec00884ff22a63cdc0fd84771cfa455201ac0110032014c07080c11ea600d47b6830306ea0de412f8f60806b01b400c80c11cc6047c65d80531eea32f4070825b0022452409a84ff22a6005c7b781d9006a3ddc31c8ca91f2607a4552403583f6022408f803504b6029419586750c5a036c15383b50ffe20f4821824b00f6483206dc3f902090306036803504b6006402980e10022030427f80db1f4a3a347fd833f045d036e0bf8203115620cc82081d9032d0306036801900a600d412d81d90a0a2094821907526ca3fcc053d4171d1901b600c805301c237546fe8e1d1be201b46e38de524f2080c419904120aa38640538e070182036c70a40c19be2014c70e8c75002204d427f82711c2e0a8470f40a780a603040084019814e470c00c40299dee3ac4761847b1de10066070801101563b4c00c803300a63bdc19f90911dde0eec6ea8eb11d863bc490c825b03b220942824019825e120c0148f4d003248fa014c0110156029c841812f23ea120c18780e11da6505401483ac814f0dbc008402988a6120c029946d089e114421d887d066e4c2c01480a71ac6045a014c10d00522f945f68bef17d61e248c0402985e6301c6118a85230200a404f87611c3904360a1814b2301038600880e1079e4ec41c5948520fd0386164803f0022014c08682b307aa055c1c0922326c60b34070410d85920434848909700a60b7a086c053021a38747e78f7500a61294024834100a600441a18e8d01563bda086c05305924244a638485021a227c79786d31e350436017907f03f6427c08e803f0022096c0878873021a237c7708f610156026473c410d80223bcc7b880ab01323a22015d23b00ee057c445810d039600aa04dc323013506ce2ea81e8835f0f3c1cd903e831b4a743c28183864602020b5ce651cf63a5c74985651d3105760ae805d09962a5a0aecb8116fa1e245bf40d1824e2e2c10c40c59116012c0ae951a8153004405583b3091d010e09d801121220e0c02b80431ba23b647688edd01a2025e90f88de80af3b547598efd1e0214447714043a1220eec0798dd91b9a50846e7401180ae00440219045063d015e00885f900ae06bc14f83f50342122c24681ef080a4a540548043063e35346a58c5b1a8a0bfc1dd8d41062a032c6588d5480af00441fa85f9080a02a404b8043063e015c0dd8269297204e412391f5105e352c1c18d43271235041198ac480af00441fa85f903421014054809700860c7c02b8415296203140b593930305015e00883f50bf2068420280a9012e015c0e9848123ea479c123829f03070e0c6a68d411a864e24117825b1389015e299801107ea17e40d0840500860c7c02b872f030600fc9d693a71869060e00880a9012e) (ReplayFast.packedGroup 6 0x4fc482a40f5879e0682005c00b0e9e03c628782a4814f06240a9831a81430b0c8b840858656096c08f82c304d651d2000c0010022045400080851a7600040538d2f0142089469c40a181420004a5c80750d1234f2042d097014e0284042800101e236146918cd106ea31ba078c0f501e202140908473014e02840008cd1297201d41ba8391077e360c6dc827907fa1a2c4368dbb20de4202078c085024211cc053800101fa1d0c07840fd8cf2048410680351ad503d605380011a2e03d469093371a2903d6050839119a1038e00880751a4634ec07a8d74814f536c050c507000202140088d9f077e04c46d08d6f092202846d1873b0cf6029c12980e31b3a099c0ef82051aba0b945bf832b210e306a071c0011ade02846d180a7026236846338c692965029e00080111b3e17d4042820122722334844867b077e04c46d08d7d00664cdc6ce93c11b16444c268928502b6029a050c0010262368412980010262368483c8d330ee635bc0088d9f04020f5c04284910246058c3a182c3006a19a460b832701c6239c8884085810a0004008917a810b00046cc8d710022334484b94b91b520dd468e80750bea36ac3448da7040251641c58d7e801708f403683cb08fa06841f381c88003000400580850765011601983792305000600080450ef203f2022c0850002002c1ec80d280030214005804500021a62022c085029a141c272919b090e0a6402280a1026e0d142758fa4826f02142808507038e02840a6800b2012466c243925d008a12fc79d81d92502000400b802521fe3e942a781e9026d028609f80a1298e0764283919b076e053492e804507b24a040008017004a494c791413f810a14040a6850709ca466c2438299008a002c1ec834521222dec9f380250eb211bc7d3830500c90286280814d0a0e139421a919b090e071c92e804500160f6425f813f026e4bbc83e80a0827f19d43378001200d04de5788b6b170204dc5bf90c3165e04fc27b845d114e2cfc47b926723fe09f43ab8b7d0e1e43ea09fc79325ee2df209bc78d0c664b4427b400b8016011614280fc8017067c0a6850d24ba0f64022800a81430dcc14a400b833e10cc050800b0a1a1e1c0a684bf0396074c09b94c703d20e4c6268b5f15de2d5c5aa84f7114e229447b8821260209bc139813e826f067c0a6850d24ba0f640ca81d3033e10cc050800b010a45640a7848908fa00040128fa31f4a3e3c7ce8dfd1e4639b409b8f52829f072c2868469029a49741ec814f031d07460e885ea83a7067c0a6850d24ba0f640ca8de88397067c0a6850d24ba0f642269326833f0534286925d07b24c9c0a6850d09ca1dd41ec925d031f2dec94440a1829a143492e83d927ce4c9c0c7819f06460284272418f8a1a053492e930307b20a320bbc74301272d0459982d316a1002e0a6850d24ba0f640bb800b00da4c9c050814f0125028622583ae8127053498192888017002c8488b310125011622093268017063c2088045031e05dc0428433087e10f400585610126095c360805501421792049c14d0a1a0f640c7817708824974993400b831e05dc042843d012610cc1f6814d0a1a49741ec800b07521dbc1a2418f82ee0534286925d010a0f640c791c9053210cc5e884ff00160ea43b7907b06ba065622593268017002c67b8c7d19ce336467994f319e1063e940804f010a13fc0559091004a3e3c7d18fa51f3a39b4273874306820efc1e293f481fb03f49404177a50214340a684e50eea03f60268b3b010b021407080fc810b0214029802508ea13fc7ce818f091239b4940804f010e105a042c18f091213fc940804f0042005c0a683d911de142ca238f4527ce102492e866900aa1954a678689089611241ba8215296e108c0bb817b20fa047419380710eb207ec1098b170a6602141ee819504ba3ec40e58faa832b0efc3ac81951ebe3d647d681cb83be21aa0cac5f5209623244699075108607dc12581df1ce502160198195032e0eec1a8886f1082092c0ef8f891d4202148154197a0263df474a81df07fe33120cac033077a212c1a883a10bea21bc43384e9209e185c96987431ec5063e0a6818f0a162424a23418f91aa075427f83d9004a3e9c23a8f9d09b60efc39d8f532516080430d8e6d0b6223220b0c6db0ea503f60b082ad029a141c92e8299007e52dc94094d101fa008483d8c8883070f6423e841128c246ec371835e82c34eec0368053197633641a08cf3001631f427f909719ce2bac043915c82af12542608275114a13c20a5c5f505cd050e7858ffd1b6a052c7a48157204607740a18e31005e0f3c0558f871d3e05fc101811f04b60b0c0cb882520ea2a2413541579e16055c7ef8ffd1b6a052c7a483cf29ae4d34a5390271f7214548144157a9b23ff20a5cffd1b6a05847ef818302ae40a40a18e311b6a3ff4848905d204e3e1c1ba86d320464ee40a58fb88307055c81481431c6236d47fe9091204e1a549dc8fb902c23f7c1bc814b8ab2052c8084161807a13520abcdb502ae3e1c7fe81612156408a0b0d091204e055c6da8ffd266e14dc7dc4157a122409c7fe8db50d12408c7c393371f725294785414ba5363c2a0a1d0971e15046616d87a70f362e1a08bc3cf0699036e01d946881a71dfc0ac818280db0154581802980520f3402a939301a601b401483cd00aa)) (q (ReplayFast.packedGroup 6 0x562fa83bd287a093c1ba90591e09004e0028053080a540c1c1909121063b1c75a80991bad004600283db00223fb47488efb212e23c47108f792022004c84881d51e7e11ac0bf82030109004e7f68f79201a4cdca53900a802300140008eef0a060e0c1ed840907c610b47628eff06ea3c0c006c5f5077a19eca1d8eb3224604740504005800a008c1c88011002600346df807520b23702009c0150026425c0ad4015800a01d400a873b0026425c3c38337002212443ac80230cf6354c34482448047004c01190971a9d009e0ec80c28047008c008800d004e36fc13b8014804f009c00990971aa1009e0099097002a1cec29c86771d0221bc27481790c2d008e009826100090036002851b002a449c0064015802a420c00940158026425c6a54013802a00145818012802b008c00980c1080a00540008d4f00f23542011c01329b6001200ac005002648440604013804600c46c080291af60f0c1a0801308da345c01380050022361421683bf1b1213bc39d802f009200e424d84a1023a02748918d59002a35aa01cc023002600c46c080291af60d041e180111b0a0efc2368897191a35aa018c0290026009c01180311a3e363c01c8daf06ee472c43784e9002236c429c8005077610b42108db48073462c002403188da00c468c83c30022348c00283bb085a349c39d80392316348201cc0111a460cfc29c867705d63452018c00500220ff40188d9300720dd48e5886d1a8e41bc47887191b2d00e60088d9307fa00141dd92491b2e1cec33d8719113a13a430d8d6c80630f0c1fe8037000a00441dd83792226219c436906f006210b40204031800a00441e6851d11e24e4c1f194a7006236dc6df84ef0256047489181e926ba2e740ef8b6880630ff423683bb067e323438c8d788053009c0028385080e00c40148005070a004c0139249007200cc1be8d111a9a01061fe8d55084a354201cc0231a8900c6a6c800480530014013802929b2353c002838506e20f3462186890b0e451410f91b906120bec2228430802700c400280130a4d00c601180131afe34746c68031002236a401b8c991ae100c60098027000a462c6d340238026008c6d2800d004600e46a640238026001401383cd00464d346a54023804e00c40114039aa6e0012018c00501060f341fc93b1269a3554299801120fe35440fd8608804f004c0068011000a36ac0138da8805300a400240239cb60012009c013293a0012009c0231a2e00146a2801122a6452494d8d8503f600b46ac807503b2361ca5188f11f762e7400983fb17b20124697808905c635aa011c01100620cfc0118005007235446d88d23253600dc6b281d9008236f4a6c8d9301fa36dc2388dbf054235d2020c00525363594a518b9d17b2536469d8d93011201241718d74807300440188005077a01d40208517229204d494d802d00720f34a5188f125760f8c5ce833b03d2531c334837516d2212c1a885f510de13a41b68739097a11545bb879f1af101060028075004634446a68d531a8617d48c58bd91a9e0e0c0f8938920ee11dca6e403183f6454c0bc40238046001425f849f01c5008e000800508fa0f2c00881a11aa217c403a8d531a860354934837f1a9d0016011807b1a9201046d180531b3e19ec0028d99026a00c40ec91231ab900c60028d99026a448c6ae803100a6367c07b8d7d018635ba07bc00521423662061c3bd038501060208d9d018635240298d9f1aba14ec0ee80051b3203dc415820f22ed03de0028d9900a6367c4378e81214235f2061c0050259010602983a6804700046a440059a9200340298d9f0082368c00080c31aba0e9c6ce80050045030e00090971a3635bc00680531b3e081c2fa8069024a366c3a180411b460efc63384290c360e9c01a88c91b3a34cc9db93371b1602ec6be40419ade00340298d9f0cf601046998d490002366c277873b077e186c467906f055501066a48129032235240008d9b001a014c6cf834b008221b4837871907f252ec2684041869635240008d9b001a014c6cf873b077e030c6ae804109a21c6444e84e90cf6186c6b74041801a014c6cf8e811b3a15440198d490f0e0efc2488c6718d203e402082631fce0cf41fc8141028a444c07b8d8a818700340298d9f1d0236740198541095e0d4c83584a71a360fe41ba8d8b011e03e472a80170185038e6a280011b010306006803900f6000400880271aa10036071909f01c6424c0088039001a36141dd80330262348c1fe80c12226364ca6c8d508183003400888671aa2000406094f71ae903ce07984c30939038e01c818f025204c484b80e2831f00e4006815b8022354201cc0391b56063c0ca823102b6361c6a980111b7a368400094d91b6636541bc80de82b736841c880111b7a0efc93293b91a4a359c6a9800114fe056c6d94195823a36ac0088dbd0e8636e46d08679041a09dc6c3838b184e11b46d980011aa5063e01c8dab002236f48919093213e359c69282ef1b0d056e18a8dc0807308ac69280391ace4a6c6a94039802236f46d0949d1b0e150410581d9077a096c01c83791b2a53646a94159a8a206dc81f40078b2a07d4026903e80070efc0018007225d053e356936a829b0e1c12f413f879605643ba93ea826f0ddc2794115976608fc60a40fd8ce614f42bc83770b7623144618827209e) (q (ReplayFast.packedGroup 6 0x35c0ae8139008206540018519087253341ce8107008603e436e856b0a5203d4088808103e6034413e832301fe1c6c3c3851b036e03940499539029d06de02e824303be2a1478687431df903460ae81f3010206dc00186dd0ad614a437c810700da0a5411082bd0e2e0b5432a81f903ea0f7c018805d023203420fac1cf255e07d40ef8b62839f073c5b041f5a55e1e3c0ef8b4483e706ac15b833081f308041b281f3066d031601e81950006041c0ae9123027201040149091211e07d40fb8c631196045c89580c5013607e403280e902160f7c059c0b3180a03e20fbc02902ba448c09c804103ea00f40ca8003020e424484781f704022c6c09f920100fa05cc08881a10c9a072422d81c68403000c0ae80c5013607e403280e902160f7c05980f9255e1e240ef8b5e83f33b7c78a8f030286037c6ef41f7807a05740d583371c8e10b409f41f5807a0654848815d037a15d43ac875b0a3610b438686b10dce10e409f8463022e4262062c51b085a03143ef41f38a36118a062c15d031a1cb424680f4800b0314002402b805600120d7c1af000906360c6800483e3138c00240d381a600120a6c14d000907be44580048307060c00240f581ea00120f5d3c30009079e12a800483bb090400241d7864200120eac3690009074e18b80048337066c00241d1843a00120afc15f0009072e71f80048393511c00241ab835600120e3d05d0009070e9dd800483773ed400241b7a60600120d9c6250009068ea4f8004833f52dc00240d981b200120ced451000900960128004832b135400241939e8a00120c8d3150009063e96080048313086c002418592020012043c087000901fe03f800482a7054c002404d809a00120bbc3db000901de03b800481030204002407d80fa00120b9d03f000905560aa800482bb0f3c002404f809e0012067ca6900c22a02001c005294a000a041c1df2542237a001c005019e0e347a283cf07ca1a4c9d885d1277206cc9da907f1bd20d2419b930708a606fc0018efb1d663c040418f028007001406793b9079e0e341f2869327624ed42ad85330cd23d142768de907f2427c08e9307037e114c83f83370ba206cc0018eb91e263c1c78a808383b21d84059805f14e1000e0fd80031e2e18247844003877e07ec2f980830c321cec46481431d7a000c0ec93d11d9d033e1c5803f000a0f3c1f293b102ba00149d883590dd23d141e783e502f2159c0b9907f069206b40c2828f1936327c64980cf0312077c0bb4185800a0f3c1f293b106b21ba402a81850342063c20691a0831f00141e783e5276205e47a285670a361a520c2c005079e0f949d881791e8a0d64374909f0692155c02a91e1240604e20bcd07f01c2084a0b9c7cd095a1002058d07f213e068c058415d8366069c83f415b81f230ea018c03102b62a6c3d38a8682b71e343cd8a8482b30014a2891fb03a2222a003c0070009055e1fb88de82a314ec1058b06829f2d245a3815716a5051600281ab284a1f7c1928080828300141e78158827f00140da92010309012e00282910096222a098c00501ea51741f7412d8706047c09483c505da3bf476481631e1904a67808ecd006a3c4a08fcee91dc600d47604117800a01340e2903e822709fc145833881370014089809b010103a6074810b82161e7c3c987ad1845042e085879b0f4e3152085cc1f0f1a3082083c10706f2119a083cee706fa3b42081d3ef065a3fb207ecedb06f23ba202dc05b024a047c74a40f98a421e5460340f7800a03d41e784b508c606f493e843881e34f3c00240e3800a0f3c0de84ab0eaa053c07a40d5a89a0012061c1230155030663f8ceb197a33d4055c2070069003e2fa82c308ee07dc41988352082206c083810b023e003c6f28dfd0ca615040ce40a78502483a050ce13000902768ed80048073049c02e8a8d00722a3a04cc3bb06c502166ee87611bad020e1df8399226a185203dd4ed16a101e615c82bb08c501d6055800480af116c0324043814e0012020c0050096054403e40398f3a057201bc8550009008e1c885ea80230014011836b29b6140c73a83d900020fa40088409260e0dd40378043002e2dec4454011800a00a4a6d83e900020ac419d802306d60e0c2818e7500e6511c98381e9002200dc0fd866906ea531c09090df16d2376c22c8dcc806f07a4a638aae8023000425f8ed50022015a018ca91151e1e3c5414029a246008e0028001022e04e200ec1170009002e00282410bf60f64134847d09fa4504036800a8027004400980050002527c7668ecb07d63b2200ac6bb098d004e00083830022004c0f88005011200cc16184fd08fa00049958375002a109c1fc89050276040c40e881920d2422491b8192802b001423e84cd027e13f4a23800102f209042f8873903d64afc09d8022802700040bc8005048217c400083b1210600a2008c011002600140008383002a13f41ed847d228206ec2ff85f1003a0734323837f279a4cac02a89090352193409d84e100fe075c225843d085e03c400f8017023a468439c86e7018e01c40fd802900463b2c9348ec8805337649348dda80470b0c04481730206207442f823505f1005600281cd0049004e0028013004a004c00a917b1d8d005600283db0c8e050c841917b1e0e03546eb83bd0bea19ec01b80151d6a448c08e90c522e1) (ReplayFast.packedGroup 6 0x7ac6374085815a3a0c042917b0346004a056ce83010a45ec00180190426035407881a326ba027ea6381e905622c1a042c085212e01d404f815d015a389474a900d028e11dca31881d20d2060480c818911e2026c80d832b0eb2425c03a805b02ba00640f3851d012619a40148123032d02b6042909700ea016c04f8003003202b47018e2d1b960eec16183131c7623c423894f51c7238cc0778e0e815b021484b807500b6027c00194d903ce024c1ee843718de3a7473f8ea1025603bc75488f11d4d021604f8eff1e0e11b406d91c31bb6021401e80031db60ff4019833f0776004c0ca918b1dd202b4789408580063b6c00c8eb9010a0764082807901f9036e0018edb1dfe0eec04f8f07003248248ba83131e2a11c40098084813f004404cc0db00024c1c1c88012810b3ae476d80991e19006610681ff03f6423c1048f2080173eec7af8e7701863ec2002c00b06560012005c7870015001600286750f0e05740df804b013e085c2fb8337010a044c60680190966238434781ff1086531c12541139d6a07fc0714085810a448a071c21703b22bca04fc7871d8e0cdc3b08391002607a4a638b52810b0474002878702ba06fc001837521220cdc0428dcf1d8e3b2c75f876102561cf461180e31d8902163c38337212200140ae81bf0096000c1ba82170bee00647838ed71bae04741de855922e23bec09790c480331e1c3b084b3179a1a5408c85e101fe0492002c15d0096000c1ba8f091bba3b3476e833f003204740958f01025e057c1c1804706863aec1c88004803305743c3912300de3aec00b81d902e607bc0e281131552046491d80ff0f0e044c0e28215023a0064005938706560494042812d22463aec0ec8a69013e0994593412d8cea1d8476391231d6a07649b281fd15d900667618019213e0094769400b80224f340058f68824b2d4c02e8a86824708540b28080823309fc13e8220815b04940564035806a0722086c15900fd041e09184de820342447f140f9827a4292002d29b000903de0ed815081df19cc09b40ab82ee2372047c1cd03a90236047808c814f02ac0df40a5814a029a021c043085503b61e8810e80f301e40a640e783660102072c0411c3503860208dfc81af01046ea40d3800205541c14005a1060012068c06100be29e45328a7721fa1e5453940c98a5215aa046c01f011a057a057c4ed0722056c22f85df039d02ae26480d2814f133c26b81c10101024e1c881ba81170fc40764053881e4c4401f82530006014c27d824d0305002e0e6800a80f30e1c0c84065880a4aa2020d097008101666738c7d19e6058c65d4057804a3e8a020d0831d86010476980e11dea3bbc20c92651de619e406480c3070501060868024806b057402b83e4805303440c94013805200d40cd8669211e448c21683370312424401e80052106004c8e18195023a000c02080590706029c06281df1e1a3bf40558ec880b344ac07480a6808300a401a819b211e10b419b8189212200f400290830026065400184ed07be01048958058808300148418029006a0f7c276819b211e10b419b9091007a004c0ca80030082117c02cc1070166029a020c10703ea029a01ad08f005210b419b9091007a0014841801302ba065400181c9038e140c22d809b006900a68479091007a00148418013032a000c0ae8029099a026c19b86950392071c22d803580ca029a014d08f212200f4002908323860654891811d0a36064c014853306ea072433481fb006a0e0c08f8083025100d63348035070500a628d81c90cd2064c01e8195000e423c84880052106004c0ae91c303f6448c08e806d008200a405e8455083604fc0a2828311961f7c3af81310be204b2020c15d009605cc0f7819d23f60a4c13f813f015e0162014c51b03260dd40e4866902ba012c8479091007a00148418013238606540fd9123023a01b400f804d06ce07b409f80b525da0a540a287010706047c0948029006b3c3477e80351d9100a60ef8156802705740de85750eb204043ad842d0dce04fc08b81ed09a607ba002c02901e20dd40ae8bd90856000c01e8195245e19a428784912246047484884b707060104009807908d6120423f84a901ae1a5402581af000a06343c38439004201343808b1b225607cc23080e5036a13e429988a7101e022c7868f0f1db23b2477383bd078a495a045c1df0b7e024c462814f102e0ca417482d920a2022c07740d780060624216819b066e029c068c0e9225600c6230803100ba031608c8218814f3b7c7768f111e2a3b3c0198c9880f3143c078806d02ba068425a841308161154002842d0336468419b80e9194d00160ae8695035e051402680048027143c248806d0006057425f81dd08fa486c8a080130826102c76c8ed11d7e46843698edc808300a45ec838301e20dd42878003007a06540ae922f0922423c0fd9123023a424439c84ab008212fc0098ed91da20f7475f93910da63b74477819b030a3b7c270813b0656108c799911106c101060ae81bd2246424472884ab0a1e2f6401e8195245e010458d93dd18f20a04053818501ed0106001909102ba448c25581a1008206f4728850f17b248bc03c86030312061432680a702e607b49004079807a065435f818701ce06d408b807903d901062948e9a805300f4848908f2246000c01480c5035a)))) (q (q (ReplayFast.packedGroup 6 0x9c539805d15fd009e0138ba10f2611845d240278f361e542308bae8047009c3cd80230052117c1218b0480531e541218b0a804f2bfc0308b9e8047008c02e8243019d008e532805f1601007e04d815d014e02943bd81c903c2195426e80808037043c00440078012043c5ec815d0086008c3488405014e1a3c841909100aa023c287932f000e07a4a63802701da454c09a91490c5a007c00d80f900c6022a013c10f0d1e4244a6381e90d22101419b81af002e01c431680c51bbe0e0c78b814302923b3a012cb7109862bd2011c0230a1e043a011c1c9021d007e13282af0545005600581e70cd2536428e8409039600541be80010006425c03a9091003e008c01280cb21b214f46f780831bf100960128dc301223972012c3bb18de37ac6f083c702e9008e0c590d91cb231bc6f3401f803e3cfc7e9929f201d007e2cc833f02d6007c7138f7f045e3d0a00fc01f029203bc704401f9ec6144478e40158a3a000400f801529ae102480a900b212e01d47118e9302923dea00ac01f002a024c809401fa9b20eec28e80150002000c00f8409294e407c7f0843700920f0c84b8e3310a2011407980751d41007e03a801f01263a8c0f5909718de38d200fc09300160eec0f590972122531c44f8209020a372470680dd1be90056302800a801f4244004400d822e07b2004c0190016009400a80091da63d4c0008075085239b4006803d2292030c7ce400d81c23b4c03a8e6d00023e7c0178f5300823c8c0068f8f013a028410a813b001d00360bf80e11da601d4736808900023e7c0178069068201241e187e911b220cc7ce9365285a45247d28215002e05dc03f4009a9a20054005914d001205dc00f8429004601d48509123031e062420f811d0182009c0438059033e4a2400680510f0e1cf41958c1b152a463402e8b7e801b00341334027807e013c1c080a106b602c46f4402380160054004801f085205dc6458ec31de2010c01180bb03a6075a011d14d1de6035c77080870682009c77793a506ea077c0248022804f0efc23681a4804700bc83f803f082248fc1af8383035a069c23b82c3164a2ce4a3180a30ff6206200fc0410002323c64580530002427c0f881388013453400580090002070c7618ef71de61b4c7704009a29a005400582c70d2e125c3c3801f0046428489187590e7a0cac60d816502e20a5c8608c3d17ba020460184f50012468a011c0d71d863bdc77881490705007e3c380751d863bdc778887d066e085c5e493870965005600580410032015c6798f7319ea039477a800100ea42840bc810300b63a2c7f881010112518c9b3881d200a217c0bb818f033e06241d2841f200e0144006c28100024a2438b851f05a206a43b6817d091d002e014918b0052002c042800302ba012c0068017005a00ec01e8173033a085408c91fb01fe00540538339099a068c1c881c7032619a4035801d03b2008c00f81bd218e058408640238e764ac40138ec4803f29bc02f80ae803b3aac7568ebb1d6a0bdc759401588e200a2006c01f003a002c001802900f212dc042802300ce00347628ecd08e60f14201400d810a002c014806f023a057400a808102760074011804300320b0c0158f010cde085c0068693178d00ae1618743020e2fec0b1402380e2084c00f801d0016000c0148079096e057400a808100fe01bc02580850032034c1c191c30222054c07a85f10006008c76a8ebf1dae3b7403483c308da100a011c37900463b1c6e780df1d89008e1bc8069004600ac78485591bad00ae1e1802a80470de40198c911e02324c0dc866f0332212c2bb853324022c6c011402b88da037c2018ddc803f00740058003005201e425b815d002a0204037811d010a00647608ed11dc63bac1de866f023e034ca1191431dc900760d18028802b00a40d1806f0056071c0c984ed00521a4c3348015009a50a403b801f023a0072035cebd1d9e126476f401d805201e40058085000600341c1801d2386046c235806b015a3b1c6e78ebf1d823b3c1bc812a80d73c0c76a8ec51dc63c0477d83bd068d00360058003005201e425b8085003204a408f83c500d63c0c76a8ec506f20032035c067077e4a32015c3910051005608c806f02ba012c005807d03de00ac149801d002a050404c80948053002c009800b0006006419d8213013d002e0428003003201d484b94d903ce024c0dd866906ea00a42fa800b28d20d54643801702e608548bd806b1e4a37fc0a58faa801700a40dd837503ce19a404994d9212e01d400080850006448c94d811d00d603547d48e6f1bfe3e447d5847705860b84a318faf103a23c442f82cb0015035619f83bd266e3f54749900b0786512a035c00100060efc2fa80690dc2030c46488cd21120c6499b91cb1b9100a60dd837503ce19a4049851d29b2425c03a8001010a000c00c806b253603547aa8e5f1eae3d447ac83bf00ce11cc02481df24ee1d0c7ae818911e2063c0cd87591ebe13bc014918d16dd0356000803301aa14e47bd8f8301be37d206ac3bd06a2212c43785f309d2185c06a88f10e860a7206ac7431efd01ae8bd807528d2024c0f494c700060cec84b8085003201ac6848213160d01ae7aa8ded1e32397c7ac812101ee14ec0358aae815b0efc3a1915f0c3502160428ecb000602147ad807522f6425c7348f7d1bee) (ReplayFast.packedGroup 5 0x26a00bc02b0f0e000419b801b006a005c58d80290012008600d815d006e42441958043298e54ca00bc007002e1e1c0008337003600d401180e902160f7c059802106fa009401880370e7e3bf2018c0070f0e1cfc89f8efe804b00cc03d4021800e000c1bc800d004207a401b85cb03a23b8c7578dd305de03f2010c1e30025003600680370015005e3c38001066e006c01a8023002e03a408583df01660084003801b00060cac3c3833702ba017c76a873f150a036415c80fe8043001c00d800306561e1c19b807b0e7e3b5200bc01b00061e1c19b80350052001c1958787066e3b5476b84ef0e7e01ec22d8c128003008c00d87870a3a005c017800101d207240c980290061005e00b80230f0e006c0ae81ab19f61474199918d005e0adc15a800100420424093805d151e0bcc53d4021800e147400a8003017208a40ef809305350006000815d0135005e003801b02ba06ac19380150a3a000401180030f0e05940b68333231a00bc050807d01020adc00b8021042a02fc1c880391f523e447d583c303be19f4125883b209e02dc04d80251626049a01cc00700361474000815d02ca01f4010816d0f0e06ac0118333056e028400b80bf07220204017918d002a000c01c84ef1f661cfc0ef867d10d62dfc32a81be8073001c00d851d000205740b2807d004205b43c381ab00460ccc15b80a1002e02fc1c88281005e4634001803908c60c04967812700ba1cfc54740398f0e006c0ae81ab19f6000c21c83f30d621aec9678039024e531c07a92010c46032201eca9b0f2a2a62019c24310e22e0a017c00721ae0722016d37b045a0202015c0070022006a011c0070036057401580230f0e423c038803b0022026c19b8ba90492090c0168bbd161e4c140c9402d800e006c3c3815d00e200ec008809b211e00ac011824904862ef458783df022e00a40f28bad05720342015c01b02ba01c4039802d002e00ac0b3807c8057006c000802302ba1e1c017818f037e2ecc5d487a7005500be00d8001004601b40ae8787005e04545d086fb037e4a9c121819f02660aec582402f8002008c00d815d0f0e00bc3d3809b175100be00d800100461e1c01592a7174e09243d6824317762efc0148b0c80572f0c5d482490f5a090c5de8bc111b62c3a011c01b004600ac016c15d00e201cc00b816500f900ae01180278f0e0cda011c0270056008c58482431745008e013802d00461e5c3cc845b1741008e011802b804e00b415d801b0056178c006402da9160c2a015c1c70035009e0038027003600a43a08169211e07a2014c5df05760032013c01b00460f7c01380290f362c1402e8a748053)) (q (ReplayFast.packedGroup 4 0x146c76f400d800e0004002851b1e060eec8c58f1100263b3c1be816e800b001c0008003000a3b7c781800d1e2a09dc788839103250036003800100063b7c78183bb21224c7401b8ebd1fca1ff4788400583921a440054001803600040fd8005000e497c0084005800e001400081fb0032019400d8017003a000c006401d800e000c00a9156802f06c40004005800207ec8478007003605740008019037a00140fd80030f0e01c401d8011088e0036104801c800b006c3c380070a3a057487887590812079c0de862101520682000c001212e001c0008023003605743c38009000a18b431381c92386140c0664005804e1e1c00d8009001a00140108034801b057400f400584b2001c00d800507220dd4000800302ba1e1c8e18013066e07a4a63832b00862cd49c8838305863b2476282f11d5500160008023003605743c380e7038e4c1c8498005016a02f40048037080e188c47481a1009611941f98438800b001c00d819309da1e1c0ae9307013600040468023038e435c19b803b000a02cc02f80210062009400b80fb0019008600380230f0e435c00d8037004242440f44017807a2a12002c45f08a2031a000c0070002008c00d815d0f0e005c01790d70eb2542c1548503006e00b40e393e90156001200bc007003605743c380170022) (q (ReplayFast.packedGroup 3 0x47e2401f80023c4200cc00300023d7a00bc0011d9d004e0008ebc8023000c0008f2c801f147400d400d8a36006a001c0030035002e34881c8800b001c002801b002a000c0ae8327212e01d4005851d03260dd4006817b00fa03ac023800f002600047028e77069e3cb2006c0070002425c03a851d0392003400a80030276024c0098e77000e00040088fb08027072c0044011800238147cd8fbf1f8a025c798400d880a0022005c00529b2006a002c01b000a0034008800b2122004c28d800700020cfc7818f171d7a3b3c1dd846d08f5004e000851b0a06050a008c001000a000c008400d8002000c00680050023) (ReplayFast.packedGroup 2 0x49091004a002c00180070002005c00982bf003d000e00490910016000c00c8011001e008c00a84090cd20014010400b801a002c00d4015803a006a003c007002a006a002c00501c5009601b801a8047079c00d40018002001c78140038006000476f40218006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34834 : (runProg 6 (evenMask 217) (s34834,get4 s34834 0) p34834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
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
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h24 h30 h68 h70 h85 h88 h94 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u8 (R u4 Z359 4) 8) 24)
  have u16 := (R u24 (R u8 (R u4 Z370 4) 8) 24)
  have u40 := (R u24 (R u8 (R u4 Z372 4) 8) 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s34834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z7813 u40 40),(R u1 Z3 1)⟩,⟨(R u24 Z1099 24),Z4540,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2138 u44 44),Z5691,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 Z2740 101),Z7253,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3668,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1381 91),Z5002,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6282,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2886,Z7368,Z2886,Z2886⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨(R u27 Z1558 27),Z5317,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,Z6690,Z2465,Z2465⟩,⟨Z3052,(R Z7477 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z842 1),Z4284,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u108 Z1846 108),Z5414,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2618,(R Z7132 u7 7),Z2618,Z2618⟩,⟨Z3260,(R Z7622 u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,Z7844,(R u65 Z26 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4604,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2168,Z5751,Z2168,Z2168⟩,⟨Z2781,Z7278,Z2781,Z2781⟩⟩,⟨⟨Z472,Z3754,Z472,Z472⟩,⟨(R u27 Z1399 27),Z5072,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2353,(R Z6342 u16 16),Z2353,Z2353⟩,⟨(R u57 Z2917 57),Z7392,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z678,Z4080,Z678,Z678⟩,⟨(R u91 Z1596 91),Z5338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2481,(R Z7049 u7 7),Z2481,Z2481⟩,⟨(R u57 Z3111 57),(R Z7498 u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z914,Z4356,Z914,Z914⟩,⟨(R u37 Z1880 37),Z5457,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2651,(R (R Z7150 u7 7) u40 40),Z2651,Z2651⟩,⟨Z3277,(R Z7744 u40 40),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4668,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u108 Z2253 108),Z5851,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2815,(R Z7297 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z506,Z3792,Z506,Z506⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨Z2388,(R Z6434 u85 85),Z2388,Z2388⟩,⟨(R u121 Z2943 121),(R (R Z7414 u16 16) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z751,Z4152,Z751,Z751⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5361,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,(R (R Z7068 u7 7) u16 16),Z2560,Z2560⟩,⟨(R u30 Z3176 30),Z7553,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u27 Z954 27),Z4416,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,Z5507,Z1958,Z1958⟩,⟨Z2674,(R Z7172 u7 7),Z2674,Z2674⟩,⟨Z3298,Z7766,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3604,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1349,Z4728,Z1349,Z1349⟩,⟨(R u108 Z2269 108),(R (R Z6118 u7 7) u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2855,(R Z7323 u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z554 91),Z3825,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1509 30),Z5177,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2429,Z6594,Z2429,Z2429⟩,⟨(R u121 Z2976 121),(R (R Z7453 u16 16) u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z776,Z4224,Z776,Z776⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨Z2583,(R Z7090 u7 7),Z2583,Z2583⟩,⟨Z3219,(R (R Z7597 u40 40) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z1019,Z4476,Z1019,Z1019⟩,⟨(R Z2058 u102 102),Z5591,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2692,(R Z7202 u85 85),Z2692,Z2692⟩,⟨Z3314,Z7791,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R Z7817 u40 40),(R u1 Z9 1)⟩,⟨(R u30 (R u24 Z1106 24) 30),Z4556,(R u30 (R u24 Z1106 24) 30),(R u30 (R u24 Z1106 24) 30)⟩,⟨(R Z2143 u44 44),Z5716,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2762,Z7259,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z411 1),Z3713,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1385 91),Z5019,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),(R (R Z6317 u16 16) u40 40),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2891,(R Z7373 u40 40),Z2891,Z2891⟩⟩,⟨⟨Z643,Z3881,Z643,Z643⟩,⟨(R u27 Z1565 27),Z5323,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2469,Z6704,Z2469,Z2469⟩,⟨(R Z3076 u44 44),(R Z7481 u16 16),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u65 Z872 65),Z4300,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u108 Z1852 108),Z5418,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2630,(R Z7136 u7 7),Z2630,Z2630⟩,⟨Z3265,(R Z7627 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7848,(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z4620,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2193 u44 44),Z5773,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2790,Z7282,Z2790,Z2790⟩⟩,⟨⟨Z480,Z3762,Z480,Z480⟩,⟨(R u27 Z1404 27),Z5077,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,(R Z6350 u85 85),Z2362,Z2362⟩,⟨(R u57 Z2929 57),Z7396,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u70 Z699 70),Z4096,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u30 (R u24 Z1617 24) 30),Z5342,(R u30 (R u24 Z1617 24) 30),(R u30 (R u24 Z1617 24) 30)⟩,⟨(R u121 Z2519 121),(R (R Z7053 u7 7) u16 16),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 Z3137 121),Z7527,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z924,Z4372,Z924,Z924⟩,⟨(R u37 Z1885 37),Z5463,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,(R Z7160 u7 7),Z2656,Z2656⟩,⟨Z3281,Z7754,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3569,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4684,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u108 Z2257 108),Z5857,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2830,(R Z7302 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z510,Z3810,Z510,Z510⟩,⟨Z1467,Z5137,Z1467,Z1467⟩,⟨Z2394,(R Z6537 u40 40),Z2394,Z2394⟩,⟨(R u57 Z2947 57),(R (R Z7419 u16 16) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z755,Z4168,Z755,Z755⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5365,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2565,(R (R (R Z7074 u7 7) u16 16) u40 40),Z2565,Z2565⟩,⟨Z3192,Z7560,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1985 101),Z5538,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2679,Z7184,Z2679,Z2679⟩,⟨Z3302,(R Z7771 u40 40),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3633,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1356 u94 94),Z4941,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2275 108),(R (R Z6140 u7 7) u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2859,(R Z7329 u85 85),Z2859,Z2859⟩⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,⟨(R u30 Z1513 30),Z5191,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2433,(R Z6607 u40 40),Z2433,Z2433⟩,⟨(R u121 Z2980 121),(R Z7458 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z809,Z4240,Z809,Z809⟩,⟨Z1788,Z5397,Z1788,Z1788⟩,⟨Z2587,(R Z7094 u7 7),Z2587,Z2587⟩,⟨Z3234,(R Z7602 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4492,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2063 u72 72) u102 102),Z5604,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2696,Z7211,Z2696,Z2696⟩,⟨Z3321,Z7795,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3437,Z7836,(R u1 Z16 1)⟩,⟨(R u70 Z1140 70),Z4572,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u108 Z2154 108),Z5735,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),Z5041,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,(R Z6326 u16 16),Z2329,Z2329⟩,⟨Z2899,Z7383,Z2899,Z2899⟩⟩,⟨⟨Z648,Z3930,Z648,Z648⟩,⟨(R u27 Z1572 27),Z5327,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),(R (R Z7038 u7 7) u16 16),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u108 Z3094 108),(R Z7485 u16 16),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z896,Z4316,Z896,Z896⟩,⟨(R u108 Z1861 108),Z5428,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2642,(R Z7141 u7 7),Z2642,Z2642⟩,⟨Z3269,Z7735,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3519,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4636,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u108 Z2198 108),Z5780,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z2800 u102 102),Z7286,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z492,Z3776,Z492,Z492⟩,⟨(R u91 Z1424 91),Z5085,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,Z6382,Z2371,Z2371⟩,⟨(R u121 Z2933 121),(R (R Z7403 u16 16) u40 40),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u70 Z708 70),Z4112,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5349,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2537,(R Z7059 u7 7),Z2537,Z2537⟩,⟨(R u121 Z3144 121),Z7535,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z931,Z4388,Z931,Z931⟩,⟨(R u101 Z1896 101),Z5492,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2661,(R Z7164 u7 7),Z2661,Z2661⟩,⟨Z3288,Z7758,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4700,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),Z5870,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2839,(R Z7306 u16 16),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z522 27),Z3816,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5146,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2412,Z6558,Z2412,Z2412⟩,⟨(R u57 Z2951 57),(R Z7444 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4188,Z761,Z761⟩,⟨Z1735,Z5371,Z1735,Z1735⟩,⟨Z2571,(R (R Z7079 u7 7) u16 16),Z2571,Z2571⟩,⟨Z3201,(R Z7588 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),Z4444,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1995 101),Z5546,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2684,(R Z7192 u16 16),Z2684,Z2684⟩,⟨Z3306,(R Z7775 u40 40),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3642,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1364 27),Z4951,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2284 37),(R Z6162 u7 7),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2864,Z7357,Z2864,Z2864⟩⟩,⟨⟨Z592,Z3854,Z592,Z592⟩,⟨(R u30 Z1518 30),Z5204,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6614 u40 40),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7463 u16 16) u40 40),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z819,Z4256,Z819,Z819⟩,⟨Z1814,Z5402,Z1814,Z1814⟩,⟨Z2591,(R (R Z7101 u7 7) u85 85),Z2591,Z2591⟩,⟨Z3241,(R (R Z7608 u40 40) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z1044,Z4508,Z1044,Z1044⟩,⟨(R u121 Z2100 121),Z5616,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2700,(R (R Z7219 u40 40) u85 85),Z2700,Z2700⟩,⟨Z3337,(R Z7805 u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7840,(R u65 Z21 65)⟩,⟨(R u24 Z1155 24),Z4588,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2158 108),Z5747,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2776,(R Z7268 u40 40),Z2776,Z2776⟩⟩,⟨⟨Z462,Z3743,Z462,Z462⟩,⟨(R u27 Z1395 27),Z5054,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,(R Z6334 u16 16),Z2348,Z2348⟩,⟨(R Z2909 u88 88),Z7387,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z669 u69 69),Z4064,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1586 91),Z5333,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2477,(R Z7044 u7 7),Z2477,Z2477⟩,⟨(R u108 Z3098 108),(R Z7491 u85 85),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z905,Z4332,Z905,Z905⟩,⟨(R u37 Z1875 37),Z5441,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2647,(R (R Z7146 u7 7) u40 40),Z2647,Z2647⟩,⟨Z3273,Z7739,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4652,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2222,Z5787,Z2222,Z2222⟩,⟨(R Z2805 u102 102),Z7290,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z499,Z3784,Z499,Z499⟩,⟨(R u91 Z1428 91),Z5115,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u102 102),(R Z6410 u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2939 121),(R Z7408 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4132,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1657 u88 88),Z5354,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2553,(R Z7064 u7 7),Z2553,Z2553⟩,⟨Z3158,(R Z7542 u40 40),Z3158,Z3158⟩⟩,⟨⟨Z935,Z4404,Z935,Z935⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5503,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2667,(R Z7168 u7 7),Z2667,Z2667⟩,⟨Z3293,Z7762,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3598,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1307,Z4713,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R Z6106 u7 7),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2850,Z7315,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z3821,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1504 30),Z5165,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2420,(R Z6570 u40 40),Z2420,Z2420⟩,⟨(R u57 Z2956 57),(R Z7449 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z770,Z4208,Z770,Z770⟩,⟨(R Z1760 u102 102),Z5376,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2578,(R Z7085 u7 7),Z2578,Z2578⟩,⟨(R Z3208 u94 94),(R Z7593 u85 85),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u24 (R u4 Z1001 4) 24),Z4460,(R u24 (R u4 Z1001 4) 24),(R u24 (R u4 Z1001 4) 24)⟩,⟨(R u101 Z1999 101),Z5574,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2688,(R Z7198 u16 16),Z2688,Z2688⟩,⟨Z3310,Z7786,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z345,Z3661,Z345,Z345⟩,⟨(R u27 Z1377 27),Z4965,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2294 37),(R Z6234 u16 16),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u24 Z2872 24),(R Z7362 u40 40),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u108 Z604 108),Z3861,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1524 30),Z5313,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z6624 u40 40),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7467 u16 16) u40 40),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4272,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u4 Z1822 4),Z5408,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,(R (R Z7106 u7 7) u85 85),Z2600,Z2600⟩,⟨Z3253,(R Z7618 u85 85),Z3253,Z3253⟩⟩,⟨⟨Z1067,Z4524,Z1067,Z1067⟩,⟨Z2117,Z5656,Z2117,Z2117⟩,⟨(R u101 Z2729 101),(R Z7225 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3352,(R Z7809 u40 40),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R Z7814 u40 40),(R u1 Z4 1)⟩,⟨(R u30 Z1100 30),Z4544,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z2139 u44 44),Z5703,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R Z2748 u85 85),Z7254,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z352 u69 69),Z3670,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1382 91),Z5005,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R (R Z6298 u16 16) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2887,Z7369,Z2887,Z2887⟩⟩,⟨⟨Z639,Z3868,Z639,Z639⟩,⟨(R u27 Z1559 27),Z5319,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2466 108),Z6694,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R Z3073 u44 44),(R Z7478 u16 16),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u1 Z849 1),Z4288,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1847,Z5415,Z1847,Z1847⟩,⟨Z2619,(R Z7133 u7 7),Z2619,Z2619⟩,⟨Z3262,(R Z7623 u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7845,(R u65 Z27 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4608,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,Z5752,Z2170,Z2170⟩,⟨Z2783,Z7279,Z2783,Z2783⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨(R u27 Z1400 27),Z5073,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2354,(R Z6344 u16 16),Z2354,Z2354⟩,⟨(R u57 Z2924 57),Z7393,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4084,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1597 91),Z5339,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,(R Z7050 u7 7),Z2485,Z2485⟩,⟨(R u57 Z3118 57),(R Z7523 u40 40),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z916,Z4360,Z916,Z916⟩,⟨(R u37 Z1881 37),Z5460,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2652,(R (R Z7151 u7 7) u40 40),Z2652,Z2652⟩,⟨Z3278,(R Z7745 u40 40),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4672,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u108 Z2254 108),Z5852,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2824,(R Z7298 u16 16),Z2824,Z2824⟩⟩,⟨⟨Z507,Z3793,Z507,Z507⟩,⟨(R u30 Z1455 30),Z5127,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2389,(R Z6438 u85 85),Z2389,Z2389⟩,⟨(R u121 Z2944 121),(R (R (R Z7415 u16 16) u40 40) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z752,Z4156,Z752,Z752⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5362,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2562,(R (R (R Z7069 u7 7) u16 16) u85 85),Z2562,Z2562⟩,⟨(R u30 Z3178 30),Z7555,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u91 Z964 91),Z4420,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),Z5508,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2675,Z7174,Z2675,Z2675⟩,⟨Z3299,Z7767,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3613,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨(R u108 Z2272 108),(R Z6130 u7 7),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2856,(R (R Z7324 u40 40) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1510 30),Z5188,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2430,Z6598,Z2430,Z2430⟩,⟨(R u121 Z2977 121),(R Z7455 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z804,Z4228,Z804,Z804⟩,⟨Z1773,Z5381,Z1773,Z1773⟩,⟨Z2584,(R Z7091 u7 7),Z2584,Z2584⟩,⟨Z3220,(R Z7599 u85 85),Z3220,Z3220⟩⟩,⟨⟨Z1030,Z4480,Z1030,Z1030⟩,⟨(R (R Z2059 u72 72) u102 102),Z5594,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2693,Z7205,Z2693,Z2693⟩,⟨Z3315,Z7792,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,Z7833,(R u1 Z10 1)⟩,⟨(R u24 Z1108 24),Z4560,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 Z2144 108),Z5718,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2764,Z7260,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z417 1),Z3715,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),Z5020,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),(R (R Z6318 u16 16) u40 40),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2893,(R Z7374 u40 40),Z2893,Z2893⟩⟩,⟨⟨Z644,Z3883,Z644,Z644⟩,⟨(R u27 Z1566 27),Z5324,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2470,Z6706,Z2470,Z2470⟩,⟨(R Z3077 u44 44),(R Z7482 u16 16),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z878 u85 85),Z4304,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1855 108),Z5421,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2632,(R (R Z7137 u7 7) u40 40),Z2632,Z2632⟩,⟨Z3266,(R Z7628 u85 85),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,Z7850,(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 Z1202 24),Z4624,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2194 u44 44),Z5774,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2792,Z7283,Z2792,Z2792⟩⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨(R u91 Z1421 91),Z5078,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z6362,Z2365,Z2365⟩,⟨(R u121 Z2930 121),(R (R Z7398 u16 16) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z701,Z4100,Z701,Z701⟩,⟨(R u30 (R u24 Z1621 24) 30),Z5345,(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨(R u121 Z2525 121),(R Z7054 u7 7),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3138 121),Z7528,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z926,Z4376,Z926,Z926⟩,⟨(R u37 Z1888 37),Z5469,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2657,(R Z7161 u7 7),Z2657,Z2657⟩,⟨Z3282,Z7755,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1223 24),Z4688,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u108 Z2258 108),Z5862,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2834,(R Z7303 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z511,Z3811,Z511,Z511⟩,⟨(R (R Z1494 u85 85) u94 94),Z5138,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2401,(R Z6538 u40 40),Z2401,Z2401⟩,⟨(R u57 Z2948 57),(R (R Z7420 u16 16) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z4176,Z758,Z758⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨Z2567,(R (R Z7076 u7 7) u16 16),Z2567,Z2567⟩,⟨Z3195,Z7561,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z973 91),Z4432,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1986 101),Z5540,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2680,Z7185,Z2680,Z2680⟩,⟨Z3303,(R Z7772 u40 40),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3635,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1357,Z4945,Z1357,Z1357⟩,⟨Z2276,(R Z6150 u7 7),Z2276,Z2276⟩,⟨Z2860,Z7353,Z2860,Z2860⟩⟩,⟨⟨Z565,Z3835,Z565,Z565⟩,⟨(R u30 Z1514 30),Z5192,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2434,(R Z6608 u40 40),Z2434,Z2434⟩,⟨(R u121 Z2981 121),(R Z7459 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z813,Z4244,Z813,Z813⟩,⟨Z1789,Z5399,Z1789,Z1789⟩,⟨Z2588,(R (R Z7097 u7 7) u85 85),Z2588,Z2588⟩,⟨Z3236,(R Z7604 u85 85),Z3236,Z3236⟩⟩,⟨⟨(R Z1039 u68 68),Z4496,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u57 Z2067 57),Z5605,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2697,Z7213,Z2697,Z2697⟩,⟨Z3325,Z7796,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3439,Z7837,(R u1 Z17 1)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z4576,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u108 Z2155 108),Z5736,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2771,Z7264,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z450 65),Z3722,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z5051,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,(R Z6328 u16 16),Z2332,Z2332⟩,⟨Z2902,Z7384,Z2902,Z2902⟩⟩,⟨⟨(R Z665 u69 69),Z4052,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1580 91),Z5328,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2474 108),(R Z7039 u7 7),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u108 Z3095 108),(R Z7486 u16 16),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z898,Z4320,Z898,Z898⟩,⟨(R Z1867 u68 68),Z5429,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2644,(R Z7142 u7 7),Z2644,Z2644⟩,⟨Z3270,Z7736,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3521,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u24 Z1208 24),Z4640,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2201 108),Z5782,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z2802 u102 102),Z7287,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z495,Z3780,Z495,Z495⟩,⟨(R u91 Z1425 91),Z5086,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,Z6390,Z2374,Z2374⟩,⟨(R u121 Z2934 121),(R Z7405 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z710,Z4116,Z710,Z710⟩,⟨(R (R Z1654 u88 88) u94 94),Z5350,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2541,(R (R Z7060 u7 7) u40 40),Z2541,Z2541⟩,⟨(R u121 Z3149 121),Z7538,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z932,Z4392,Z932,Z932⟩,⟨(R u101 Z1898 101),Z5493,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2662,(R Z7165 u7 7),Z2662,Z2662⟩,⟨Z3290,Z7759,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4704,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2262 108),Z5871,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2840,Z7310,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z531 27),Z3817,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1501 30),Z5147,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2414,Z6560,Z2414,Z2414⟩,⟨(R u57 Z2952 57),(R (R Z7445 u16 16) u40 40),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4192,Z764,Z764⟩,⟨Z1737,Z5372,Z1737,Z1737⟩,⟨Z2573,(R (R Z7080 u7 7) u16 16),Z2573,Z2573⟩,⟨Z3205,(R (R Z7589 u40 40) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z982 91),Z4448,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1996 101),Z5548,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2685,(R Z7193 u16 16),Z2685,Z2685⟩,⟨Z3307,Z7782,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3644,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1365 27),Z4955,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2285 37),(R Z6166 u7 7),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u24 Z2866 24),Z7358,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u108 Z595 108),Z3858,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1519 30),Z5206,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6618 u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7464 u16 16) u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z822,Z4260,Z822,Z822⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨Z2592,(R (R Z7103 u7 7) u85 85),Z2592,Z2592⟩,⟨Z3245,(R (R Z7609 u40 40) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z1063,Z4512,Z1063,Z1063⟩,⟨(R u121 Z2102 121),Z5636,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u37 Z2703 37),(R Z7222 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3339,(R Z7806 u40 40),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,Z7841,(R u65 Z22 65)⟩,⟨Z1193,Z4592,Z1193,Z1193⟩,⟨(R u108 Z2159 108),Z5748,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2777,(R Z7269 u40 40),Z2777,Z2777⟩⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,⟨(R u27 Z1396 27),Z5056,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2350,(R Z6336 u16 16),Z2350,Z2350⟩,⟨(R Z2910 u88 88),Z7388,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z670 u69 69),Z4068,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1590 91),Z5335,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2478 108),(R (R Z7045 u7 7) u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3100,(R (R Z7493 u40 40) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z906,Z4340,Z906,Z906⟩,⟨(R u37 Z1876 37),Z5443,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2648,(R (R Z7147 u7 7) u40 40),Z2648,Z2648⟩,⟨Z3274,Z7740,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3545,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1212 24),Z4656,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2250 108),Z5788,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2806,Z7291,Z2806,Z2806⟩⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),(R (R Z6418 u40 40) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2940 121),(R Z7409 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,⟨(R (R Z1658 u88 88) u94 94),Z5356,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2554,(R Z7065 u7 7),Z2554,Z2554⟩,⟨Z3172,(R Z7544 u40 40),Z3172,Z3172⟩⟩,⟨⟨Z936,Z4407,Z936,Z936⟩,⟨(R u37 Z1910 37),Z5504,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2670,(R Z7169 u7 7),Z2670,Z2670⟩,⟨Z3294,Z7763,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3601,(R u8 (R u4 Z153 4) 8),(R u8 (R u4 Z153 4) 8)⟩,⟨(R u30 Z1324 30),Z4716,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2266 108),(R (R Z6110 u7 7) u16 16),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2852,Z7316,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z546 91),Z3822,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1505 30),Z5171,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2421,(R Z6572 u40 40),Z2421,Z2421⟩,⟨(R u121 Z2973 121),(R Z7450 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z771,Z4212,Z771,Z771⟩,⟨(R Z1761 u102 102),Z5377,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2579,(R Z7086 u7 7),Z2579,Z2579⟩,⟨(R Z3209 u94 94),(R Z7594 u85 85),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u24 Z1002 24),Z4464,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z2000 101),Z5578,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2689,(R Z7199 u16 16),Z2689,Z2689⟩,⟨Z3311,Z7787,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3663,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z4984,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2296 37),(R Z6236 u16 16),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u24 Z2874 24),Z7364,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u108 Z607 108),Z3862,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1526 30),Z5314,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u108 Z2462 108),(R Z6626 u40 40),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7474 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4273,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u4 Z1828 4),Z5409,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,(R Z7128 u7 7),Z2606,Z2606⟩,⟨Z3257,(R Z7619 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z1095,Z4528,Z1095,Z1095⟩,⟨Z2122,Z5661,Z2122,Z2122⟩,⟨(R u101 Z2732 101),Z7248,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3353,(R Z7810 u40 40),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R Z7815 u40 40),(R u1 Z6 1)⟩,⟨Z1102,Z4548,Z1102,Z1102⟩,⟨(R Z2140 u44 44),Z5714,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2753,Z7256,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3708,Z406,Z406⟩,⟨(R u91 Z1383 91),Z5010,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),(R Z6310 u16 16),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2888,(R Z7371 u40 40),Z2888,Z2888⟩⟩,⟨⟨Z640,Z3875,Z640,Z640⟩,⟨(R u27 Z1560 27),Z5320,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),Z6698,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3074,(R Z7479 u16 16),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1849 108),Z5416,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2621,(R Z7134 u7 7),Z2621,Z2621⟩,⟨Z3263,(R Z7624 u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7846,(R u65 Z31 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4612,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2181,Z5760,Z2181,Z2181⟩,⟨Z2784,Z7280,Z2784,Z2784⟩⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,⟨(R u27 Z1401 27),Z5075,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2355,(R Z6346 u16 16),Z2355,Z2355⟩,⟨(R u57 Z2925 57),Z7394,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4088,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1598 91),Z5340,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R Z7051 u7 7),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3132 121),Z7525,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z920,Z4364,Z920,Z920⟩,⟨(R u37 Z1882 37),Z5461,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2654,(R Z7158 u7 7),Z2654,Z2654⟩,⟨Z3279,(R Z7746 u40 40),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1219 24),Z4676,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2255 108),Z5853,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2827,(R (R Z7299 u16 16) u40 40),Z2827,Z2827⟩⟩,⟨⟨Z508,Z3794,Z508,Z508⟩,⟨(R u30 Z1456 30),Z5134,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2391,(R Z6446 u85 85),Z2391,Z2391⟩,⟨(R u121 Z2945 121),(R (R Z7417 u16 16) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z753,Z4160,Z753,Z753⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5363,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2563,(R (R Z7072 u7 7) u16 16),Z2563,Z2563⟩,⟨Z3186,Z7557,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z967 91),Z4423,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z5510,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2677,Z7179,Z2677,Z2677⟩,⟨Z3300,Z7768,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3620,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R Z1354 u94 94),Z4937,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2273 108),(R Z6134 u7 7),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2857,(R Z7326 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1511 30),Z5189,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2431,(R Z6605 u40 40),Z2431,Z2431⟩,⟨(R u121 Z2978 121),(R Z7456 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z806,Z4232,Z806,Z806⟩,⟨Z1782,Z5386,Z1782,Z1782⟩,⟨Z2585,(R Z7092 u7 7),Z2585,Z2585⟩,⟨Z3232,(R Z7600 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4484,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z2060 u72 72) u102 102),Z5598,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2694,(R Z7207 u40 40),Z2694,Z2694⟩,⟨Z3316,Z7793,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3433,Z7834,(R u1 Z13 1)⟩,⟨(R u30 (R u24 Z1110 24) 30),Z4564,(R u30 (R u24 Z1110 24) 30),(R u30 (R u24 Z1110 24) 30)⟩,⟨(R u108 Z2145 108),Z5730,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2766,Z7261,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),Z5039,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R (R Z6319 u16 16) u40 40),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2896,(R Z7375 u40 40),Z2896,Z2896⟩⟩,⟨⟨Z645,Z3885,Z645,Z645⟩,⟨(R u27 Z1570 27),Z5325,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,Z6710,Z2471,Z2471⟩,⟨(R u108 Z3090 108),(R Z7483 u16 16),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z883,Z4308,Z883,Z883⟩,⟨Z1856,Z5424,Z1856,Z1856⟩,⟨Z2639,(R Z7139 u7 7),Z2639,Z2639⟩,⟨Z3267,(R Z7631 u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4628,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2195 u44 44),Z5776,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2794,Z7284,Z2794,Z2794⟩⟩,⟨⟨Z484,Z3764,Z484,Z484⟩,⟨(R u91 Z1422 91),Z5081,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R Z6370 u40 40),Z2367,Z2367⟩,⟨(R u121 Z2931 121),(R Z7401 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u70 Z702 70),Z4104,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1642,Z5346,Z1642,Z1642⟩,⟨(R u121 Z2529 121),(R (R Z7055 u7 7) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3142 121),Z7530,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z927,Z4380,Z927,Z927⟩,⟨(R u101 Z1894 101),Z5472,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2658,(R Z7162 u7 7),Z2658,Z2658⟩,⟨Z3283,Z7756,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4692,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2259 108),Z5863,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2836,(R Z7304 u16 16),Z2836,Z2836⟩⟩,⟨⟨Z512,Z3813,Z512,Z512⟩,⟨(R (R Z1495 u85 85) u94 94),Z5144,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2406,Z6554,Z2406,Z2406⟩,⟨(R u57 Z2949 57),(R (R Z7421 u16 16) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,Z4180,Z759,Z759⟩,⟨Z1726,Z5369,Z1726,Z1726⟩,⟨Z2568,(R (R Z7077 u7 7) u16 16),Z2568,Z2568⟩,⟨Z3196,Z7562,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z977 91),Z4436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1987 101),Z5541,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2682,(R Z7188 u16 16),Z2682,Z2682⟩,⟨Z3304,(R Z7773 u40 40),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3637,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R Z1358 u94 94),Z4948,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2278 37),(R Z6154 u7 7),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2861,(R Z7354 u40 40),Z2861,Z2861⟩⟩,⟨⟨(R u4 Z567 4),Z3840,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u30 Z1515 30),Z5196,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2435,(R Z6610 u40 40),Z2435,Z2435⟩,⟨(R u121 Z2982 121),(R Z7460 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z815,Z4248,Z815,Z815⟩,⟨Z1812,Z5400,Z1812,Z1812⟩,⟨Z2589,(R (R Z7098 u7 7) u85 85),Z2589,Z2589⟩,⟨Z3239,(R (R Z7606 u40 40) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4500,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u121 Z2093 121),Z5606,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2698,(R Z7217 u85 85),Z2698,Z2698⟩,⟨Z3326,(R Z7803 u40 40),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,Z7838,(R u1 Z18 1)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨(R u108 Z2156 108),Z5737,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2774,(R Z7266 u40 40),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3724,Z455,Z455⟩,⟨(R u91 Z1393 91),Z5052,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,(R Z6330 u16 16),Z2341,Z2341⟩,⟨(R Z2907 u88 88),Z7385,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z666 u69 69),Z4056,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1584 91),Z5329,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2475,(R (R Z7040 u7 7) u85 85),Z2475,Z2475⟩,⟨Z3096,(R Z7487 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z901,Z4324,Z901,Z901⟩,⟨(R u37 Z1873 37),Z5431,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2645,(R Z7143 u7 7),Z2645,Z2645⟩,⟨Z3271,Z7737,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4644,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u108 Z2203 108),Z5785,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2803 u102 102),Z7288,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z497,Z3782,Z497,Z497⟩,⟨(R u91 Z1426 91),Z5087,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2376 u102 102),Z6394,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2935 121),(R Z7406 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u70 Z712 70),Z4120,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1655 u94 94),Z5352,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2544,(R Z7062 u7 7),Z2544,Z2544⟩,⟨(R u121 Z3150 121),(R Z7540 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z933,Z4396,Z933,Z933⟩,⟨(R u101 Z1899 101),Z5494,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2663,(R Z7166 u7 7),Z2663,Z2663⟩,⟨Z3291,Z7760,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3578,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4708,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2263 108),Z5872,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2841,Z7311,Z2841,Z2841⟩⟩,⟨⟨Z534,Z3818,Z534,Z534⟩,⟨(R u30 Z1502 30),Z5155,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2415,Z6562,Z2415,Z2415⟩,⟨(R u57 Z2954 57),(R Z7447 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z765,Z4200,Z765,Z765⟩,⟨Z1752,Z5373,Z1752,Z1752⟩,⟨Z2574,(R (R Z7081 u7 7) u16 16),Z2574,Z2574⟩,⟨(R Z3206 u94 94),(R Z7591 u85 85),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z985,Z4452,Z985,Z985⟩,⟨(R u101 Z1997 101),Z5550,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2686,(R (R Z7194 u16 16) u40 40),Z2686,Z2686⟩,⟨Z3308,Z7783,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3645,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u27 Z1372 27),Z4959,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2287 37),(R Z6202 u40 40),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u24 Z2868 24),Z7359,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u108 Z598 108),Z3859,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1520 30),Z5207,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6620 u40 40),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7465 u16 16) u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4264,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨Z2593,(R (R Z7104 u7 7) u85 85),Z2593,Z2593⟩,⟨Z3247,(R (R Z7610 u40 40) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z1065,Z4516,Z1065,Z1065⟩,⟨(R u121 Z2106 121),Z5648,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u37 Z2710 37),(R Z7223 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3341,(R Z7807 u40 40),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,Z7842,(R u65 Z23 65)⟩,⟨Z1194,Z4596,Z1194,Z1194⟩,⟨Z2160,Z5749,Z2160,Z2160⟩,⟨Z2778,(R Z7270 u40 40),Z2778,Z2778⟩⟩,⟨⟨Z466,Z3747,Z466,Z466⟩,⟨(R u27 Z1397 27),Z5065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2351,(R Z6338 u16 16),Z2351,Z2351⟩,⟨(R Z2911 u88 88),Z7389,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,⟨(R u91 Z1591 91),Z5336,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2479 108),(R Z7047 u7 7),(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3105,(R Z7495 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z908,Z4348,Z908,Z908⟩,⟨(R u37 Z1878 37),Z5452,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2649,(R (R Z7148 u7 7) u40 40),Z2649,Z2649⟩,⟨Z3275,(R Z7742 u40 40),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3546,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4660,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u108 Z2251 108),Z5848,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2811,(R Z7293 u16 16),Z2811,Z2811⟩⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,⟨(R u91 Z1430 91),Z5117,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u102 102),(R (R Z6420 u40 40) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2941 121),(R Z7410 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z4144,(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨Z1659,Z5357,Z1659,Z1659⟩,⟨Z2557,(R Z7066 u7 7),Z2557,Z2557⟩,⟨(R u30 Z3173 30),(R Z7545 u40 40),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u27 Z941 27),Z4408,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1911 37),Z5505,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2672,(R Z7170 u7 7),Z2672,Z2672⟩,⟨Z3295,Z7764,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3602,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1331,Z4720,Z1331,Z1331⟩,⟨(R u108 Z2267 108),(R (R Z6112 u7 7) u16 16),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2853,Z7319,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z548 91),Z3823,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1506 30),Z5175,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2424,Z6590,Z2424,Z2424⟩,⟨(R u121 Z2974 121),(R Z7451 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4216,Z773,Z773⟩,⟨Z1762,Z5378,Z1762,Z1762⟩,⟨Z2580,(R (R Z7087 u7 7) u40 40),Z2580,Z2580⟩,⟨(R Z3210 u94 94),(R Z7595 u85 85),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u4 Z1005 4),Z4468,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z2043,Z5582,Z2043,Z2043⟩,⟨Z2690,(R Z7200 u16 16),Z2690,Z2690⟩,⟨Z3312,Z7788,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3665,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z4988,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),(R Z6262 u40 40),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u24 Z2877 24),Z7365,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u108 Z610 108),Z3863,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨Z2463,Z6678,Z2463,Z2463⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7475 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4276,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u4 Z1834 4),Z5412,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2615,(R (R Z7129 u7 7) u40 40),Z2615,Z2615⟩,⟨Z3258,(R Z7620 u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u24 Z1096 24),Z4532,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2135,Z5671,Z2135,Z2135⟩,⟨(R u101 Z2734 101),(R Z7249 u40 40),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3357,(R Z7811 u40 40),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R Z7816 u40 40),(R u1 Z7 1)⟩,⟨(R u30 Z1104 30),Z4552,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z2141 u44 44),Z5715,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2760,(R Z7257 u40 40),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z408 1),Z3712,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1384 91),Z5011,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),(R Z6314 u16 16),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2890,(R Z7372 u40 40),Z2890,Z2890⟩⟩,⟨⟨Z642,Z3880,Z642,Z642⟩,⟨(R u27 Z1564 27),Z5321,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2468 108),Z6702,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R Z3075 u44 44),(R Z7480 u16 16),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z866 65),Z4296,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1850,Z5417,Z1850,Z1850⟩,⟨Z2626,(R Z7135 u7 7),Z2626,Z2626⟩,⟨Z3264,(R Z7626 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7847,(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z4616,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2188,Z5767,Z2188,Z2188⟩,⟨Z2788,Z7281,Z2788,Z2788⟩⟩,⟨⟨Z479,Z3760,Z479,Z479⟩,⟨(R u27 Z1403 27),Z5076,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2359,(R Z6348 u16 16),Z2359,Z2359⟩,⟨(R u57 Z2926 57),Z7395,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z698,Z4092,Z698,Z698⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z7052 u7 7),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3136 121),Z7526,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z922,Z4368,Z922,Z922⟩,⟨(R u37 Z1883 37),Z5462,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2655,(R Z7159 u7 7),Z2655,Z2655⟩,⟨Z3280,(R Z7747 u40 40),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4680,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u108 Z2256 108),Z5854,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2829,(R Z7301 u16 16),Z2829,Z2829⟩⟩,⟨⟨Z509,Z3799,Z509,Z509⟩,⟨Z1461,Z5136,Z1461,Z1461⟩,⟨Z2392,Z6536,Z2392,Z2392⟩,⟨Z2946,(R (R Z7418 u16 16) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z754,Z4164,Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5364,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2564,(R (R Z7073 u7 7) u16 16),Z2564,Z2564⟩,⟨Z3187,Z7558,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z970 91),Z4424,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1972 37),Z5528,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2678,(R Z7180 u40 40),Z2678,Z2678⟩,⟨Z3301,(R Z7770 u40 40),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1355 u94 94),Z4939,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2274 108),(R (R Z6138 u7 7) u40 40),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2858,(R Z7327 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1512 30),Z5190,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2432,(R Z6606 u40 40),Z2432,Z2432⟩,⟨(R u121 Z2979 121),(R Z7457 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z807,Z4236,Z807,Z807⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨Z2586,(R Z7093 u7 7),Z2586,Z2586⟩,⟨Z3233,(R Z7601 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z1037 u88 88),Z4488,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2061 u72 72) u102 102),Z5601,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2695,Z7210,Z2695,Z2695⟩,⟨Z3317,Z7794,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3434,Z7835,(R u1 Z15 1)⟩,⟨(R u30 Z1113 30),Z4568,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2148,Z5732,Z2148,Z2148⟩,⟨Z2768,Z7262,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),Z3718,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),Z5040,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,(R (R Z6320 u16 16) u40 40),Z2325,Z2325⟩,⟨Z2897,(R Z7376 u40 40),Z2897,Z2897⟩⟩,⟨⟨Z647,Z3888,Z647,Z647⟩,⟨(R u27 Z1571 27),Z5326,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2472 108),(R Z7037 u7 7),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u108 Z3092 108),(R Z7484 u16 16),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z894,Z4312,Z894,Z894⟩,⟨(R u108 Z1858 108),Z5426,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2641,(R Z7140 u7 7),Z2641,Z2641⟩,⟨Z3268,(R Z7733 u40 40),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3517,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u24 Z1206 24),Z4632,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2197 108),Z5778,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2797,Z7285,Z2797,Z2797⟩⟩,⟨⟨Z491,Z3775,Z491,Z491⟩,⟨(R u91 Z1423 91),Z5082,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,(R Z6372 u40 40),Z2368,Z2368⟩,⟨(R u121 Z2932 121),(R Z7402 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u70 Z706 70),Z4108,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1651,Z5348,Z1651,Z1651⟩,⟨(R u121 Z2532 121),(R Z7058 u7 7),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 Z3143 121),(R Z7531 u40 40),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z930,Z4384,Z930,Z930⟩,⟨(R u101 Z1895 101),Z5491,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2660,(R Z7163 u7 7),Z2660,Z2660⟩,⟨Z3284,Z7757,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4696,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2260 108),Z5869,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2837,(R Z7305 u16 16),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),Z3814,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1496 u94 94),Z5145,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2411,Z6556,Z2411,Z2411⟩,⟨(R u57 Z2950 57),(R (R Z7422 u16 16) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z760,Z4184,Z760,Z760⟩,⟨Z1734,Z5370,Z1734,Z1734⟩,⟨Z2570,(R (R Z7078 u7 7) u16 16),Z2570,Z2570⟩,⟨Z3198,Z7563,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z979 91),Z4440,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1988 101),Z5545,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2683,(R (R Z7189 u16 16) u85 85),Z2683,Z2683⟩,⟨Z3305,(R Z7774 u40 40),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3639,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨(R u27 Z1363 27),Z4950,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2281 37),(R Z6158 u7 7),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u24 Z2863 24),Z7356,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3841,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u30 Z1516 30),Z5198,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2438,(R Z6612 u40 40),Z2438,Z2438⟩,⟨Z2998,(R (R Z7462 u16 16) u40 40),Z2998,Z2998⟩⟩,⟨⟨Z816,Z4252,Z816,Z816⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨Z2590,(R (R (R Z7099 u7 7) u40 40) u85 85),Z2590,Z2590⟩,⟨Z3240,(R (R Z7607 u40 40) u85 85),Z3240,Z3240⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4504,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u121 Z2096 121),Z5607,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2699,(R Z7218 u85 85),Z2699,Z2699⟩,⟨Z3327,(R Z7804 u40 40),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,Z7839,(R u65 Z19 65)⟩,⟨(R u24 Z1152 24),Z4584,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u108 Z2157 108),Z5745,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2775,(R Z7267 u40 40),Z2775,Z2775⟩⟩,⟨⟨Z459,Z3742,Z459,Z459⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨Z2345,(R Z6332 u16 16),Z2345,Z2345⟩,⟨(R Z2908 u88 88),Z7386,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z668 u69 69),Z4060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1585 91),Z5330,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2476,(R Z7043 u7 7),Z2476,Z2476⟩,⟨(R u108 Z3097 108),(R Z7488 u16 16),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z904,Z4328,Z904,Z904⟩,⟨(R u37 Z1874 37),Z5432,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2646,(R Z7144 u7 7),Z2646,Z2646⟩,⟨Z3272,Z7738,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1210 24),Z4648,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2205 108),Z5786,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2804 u102 102),Z7289,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z498,Z3783,Z498,Z498⟩,⟨(R u91 Z1427 91),Z5102,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u102 102),Z6398,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2938 121),(R Z7407 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u70 Z715 70),Z4128,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5353,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2547,(R Z7063 u7 7),Z2547,Z2547⟩,⟨Z3155,(R Z7541 u40 40),Z3155,Z3155⟩⟩,⟨⟨Z934,Z4400,Z934,Z934⟩,⟨(R u101 Z1901 101),Z5496,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2665,(R Z7167 u7 7),Z2665,Z2665⟩,⟨Z3292,Z7761,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3579,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4712,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2264 108),(R Z6102 u7 7),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2847,(R Z7312 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z541 91),Z3820,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1503 30),Z5156,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2418,Z6564,Z2418,Z2418⟩,⟨(R u57 Z2955 57),(R Z7448 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4204,Z768,Z768⟩,⟨(R Z1759 u102 102),Z5375,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2577,(R (R Z7082 u7 7) u85 85),Z2577,Z2577⟩,⟨(R Z3207 u94 94),(R Z7592 u85 85),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z989,Z4456,Z989,Z989⟩,⟨(R u101 Z1998 101),Z5572,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2687,(R Z7197 u16 16),Z2687,Z2687⟩,⟨Z3309,Z7784,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z343,Z3649,Z343,Z343⟩,⟨(R u27 Z1374 27),Z4963,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2291 37),(R Z6204 u40 40),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2870,Z7361,Z2870,Z2870⟩⟩,⟨⟨Z603,Z3860,Z603,Z603⟩,⟨(R u30 Z1521 30),Z5276,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z6622 u40 40),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7466 u16 16) u40 40),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4268,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1821,Z5405,Z1821,Z1821⟩,⟨Z2594,(R (R Z7105 u7 7) u85 85),Z2594,Z2594⟩,⟨Z3251,(R (R Z7611 u40 40) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1066,Z4520,Z1066,Z1066⟩,⟨(R u121 Z2109 121),Z5653,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u37 Z2716 37),(R Z7224 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3351,(R Z7808 u40 40),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,Z7843,(R u65 Z25 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4600,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2161,Z5750,Z2161,Z2161⟩,⟨Z2779,(R Z7271 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z471,Z3749,Z471,Z471⟩,⟨(R u27 Z1398 27),Z5066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2352,(R Z6340 u16 16),Z2352,Z2352⟩,⟨(R u57 Z2916 57),Z7391,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4076,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1592 91),Z5337,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2480 108),(R Z7048 u7 7),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u57 Z3106 57),(R Z7497 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z909,Z4352,Z909,Z909⟩,⟨(R u37 Z1879 37),Z5454,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2650,(R (R Z7149 u7 7) u40 40),Z2650,Z2650⟩,⟨Z3276,(R Z7743 u40 40),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3547,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4664,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u108 Z2252 108),Z5850,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2813,(R (R Z7294 u16 16) u85 85),Z2813,Z2813⟩⟩,⟨⟨Z505,Z3789,Z505,Z505⟩,⟨Z1446,Z5123,Z1446,Z1446⟩,⟨Z2382,(R Z6430 u85 85),Z2382,Z2382⟩,⟨(R u121 Z2942 121),(R (R Z7413 u16 16) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4148,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5359,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2558,(R Z7067 u7 7),Z2558,Z2558⟩,⟨(R u30 Z3174 30),Z7552,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u27 Z945 27),Z4412,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1913 37),Z5506,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2673,(R Z7171 u7 7),Z2673,Z2673⟩,⟨Z3297,Z7765,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3603,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1347,Z4724,Z1347,Z1347⟩,⟨(R u108 Z2268 108),(R Z6114 u7 7),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2854,(R Z7322 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z550 91),Z3824,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1507 30),Z5176,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2427,Z6592,Z2427,Z2427⟩,⟨(R u121 Z2975 121),(R Z7452 u16 16),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z775,Z4220,Z775,Z775⟩,⟨(R Z1763 u102 102),Z5379,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2582,(R Z7089 u7 7),Z2582,Z2582⟩,⟨Z3211,(R Z7596 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u4 Z1008 4) 24),Z4472,(R u24 (R u4 Z1008 4) 24),(R u24 (R u4 Z1008 4) 24)⟩,⟨Z2054,Z5583,Z2054,Z2054⟩,⟨Z2691,(R Z7201 u16 16),Z2691,Z2691⟩,⟨Z3313,Z7790,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3666,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z5000,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R Z6264 u40 40),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2880 u40 40),Z7367,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z612 u68 68),Z3864,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1554 27),Z5316,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,Z6682,Z2464,Z2464⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7476 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4280,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1845,Z5413,Z1845,Z1845⟩,⟨Z2616,(R Z7131 u7 7),Z2616,Z2616⟩,⟨Z3259,(R Z7621 u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u30 (R u24 Z1097 24) 30),Z4536,(R u30 (R u24 Z1097 24) 30),(R u30 (R u24 Z1097 24) 30)⟩,⟨Z2137,Z5690,Z2137,Z2137⟩,⟨(R u101 Z2738 101),Z7251,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3412,(R Z7812 u40 40),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34834 ok34834)
