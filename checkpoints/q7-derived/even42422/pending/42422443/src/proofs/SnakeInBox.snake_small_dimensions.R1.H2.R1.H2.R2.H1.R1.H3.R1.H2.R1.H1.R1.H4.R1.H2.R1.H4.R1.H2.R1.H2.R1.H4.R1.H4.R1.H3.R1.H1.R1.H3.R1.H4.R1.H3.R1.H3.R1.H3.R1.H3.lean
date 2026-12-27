import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s22421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913531397734458) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 9371900858127027437632) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 745549) (lf 990869989521211404) (lf 745549) (lf 745549)) (lf 991351)) (node (node (lf 1171471) (lf 7896107267041817853976) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 1112511162878771208) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 8191020979543525720078) (lf 1761367) (lf 1761367)) (lf 3383707)) (node (node (lf 88520954929301) (lf 6420223629252828135454) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526453) (lf 1112477079225761818) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 8191201126827155750932) (lf 139103053717661) (lf 139103053717661)) (lf 3195211)) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 6936615357632695353352) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2040037) (lf 120954869891164) (lf 2040037) (lf 2040037)) (lf 900803493189845003))) (node (node (node (lf 1089541) (lf 963880284506996808) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8265105225299742343240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 761933) (lf 738675003700232204) (lf 761933) (lf 761933)) (lf 16980599019)) (node (node (lf 270345) (lf 8264898035527627112476) (lf 270345) (lf 270345)) (node (lf 1482931) (lf 135800021008396) (lf 1482931) (lf 1482931)) (node (lf 8120885321) (lf 8191075022739054264334) (lf 8120885321) (lf 8120885321)) (lf 3326229)) (node (node (lf 87421711769747) (lf 8264916056523206393896) (lf 87421711769747) (lf 87421711769747)) (node (lf 16845873339) (lf 135800424349728) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424395685918) (lf 8191093043734633545754) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211615)) (node (node (lf 122606218076303) (lf 9150548925446248644652) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 666607520231620616) (lf 12819325087) (lf 12819325087)) (lf 13429788191944845590572) (lf 1008913529384468508))) (node (node (node (lf 4765048839) (lf 1026938375871692886) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 8412724220483030745172) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 846766893925957644) (lf 13893165199) (lf 13893165199)) (lf 114852675792889672658419772)) (node (node (lf 83418980840616371656237060) (lf 9150368772665060474908) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 12013387788) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 846754803861651470) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 33537051025421) (lf 8265006128515753967656) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 1112510067527876678) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 891800694397911072) (lf 53332690051105) (lf 53332690051105)) (lf 3260783)) (node (node (lf 2214830105) (lf 8265042160611307880494) (lf 2214830105) (lf 2214830105)) (node (lf 869299194305118368) (lf 720650714552205320) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023651) (lf 954870334661230632))) (node (node (node (lf 92919001325703) (lf 1144052856904466556) (lf 92919001325703) (lf 92919001325703)) (node (lf 128654538801314) (lf 98415417589768) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430134419) (lf 108860241657868) (lf 14430134419) (lf 14430134419)) (lf 70927023841377)) (node (node (lf 5838725143) (lf 7896161312436369653788) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 1112510063769780238) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 5903651739295679725588) (lf 53332555767837) (lf 53332555767837)) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 9371954888128416448552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 639585914816921608) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 891802893555384356) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 123708011454617) (lf 7896161325630509187124) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512367419398) (lf 8191345235418162102280) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8389566549) (lf 1026927929101942830)))) (node (node (node (node (lf 9518673074317735018500) (lf 900827140743299136) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 125906229436579) (lf 9150593972437638709312) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695949) (lf 78073915621388) (lf 1695949) (lf 1695949)) (lf 2040055)) (node (node (lf 113811198828687) (lf 8265096191712208519192) (lf 113811198828687) (lf 113811198828687)) (node (lf 104465350049934) (lf 135798813720584) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553951430) (lf 5903651735997144842254) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195149)) (node (node (lf 101715631349909) (lf 7822320294045380313118) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526441) (lf 999897533902471194) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 990873289130475540) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3342667)) (node (node (lf 86441664369572614550798358) (lf 7822320301741961707564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 639585921125171208) (lf 4362592303) (lf 4362592303)) (lf 2040009) (lf 1026927927625547800))) (node (node (node (lf 106501) (lf 1117002671837872200) (lf 106501) (lf 106501)) (node (lf 6912548903) (lf 9298167929425630068808) (lf 6912548903) (lf 6912548903)) (node (lf 6241755149) (lf 999883785980035084) (lf 6241755149) (lf 6241755149)) (lf 17114816731)) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 135800692178956) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 6936714440123032567822) (lf 8120967253) (lf 8120967253)) (lf 3244315)) (node (node (lf 981871590655615122) (lf 6641611585233067819048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 1112510065246175268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 990876587799576602) (lf 123710025162911) (lf 123710025162911)) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 9371954890327439704108) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 7305604282303086018568) (lf 17114325151) (lf 17114325151)) (lf 13429788191944442740780) (lf 878300893987373086))) (node (node (node (lf 13355786375) (lf 1026943873429831776) (lf 13355786375) (lf 13355786375)) (node (lf 12416524453) (lf 9371954912317672259668) (lf 12416524453) (lf 12416524453)) (node (lf 1843407) (lf 90167201529868) (lf 1843407) (lf 1843407)) (lf 139104664395965)) (node (node (lf 99516071190661) (lf 7084387479601361141788) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 16576937996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 891790798927478798) (lf 14967087323) (lf 14967087323)) (lf 3359031)) (node (node (lf 33537319477269) (lf 7822320299542938452008) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311917) (lf 120958292426844) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 990879886334459936) (lf 8657838173) (lf 8657838173)) (lf 3359091)) (node (node (lf 6509830169) (lf 9150539919346505515054) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 8191093033839028895752) (lf 1630403) (lf 1630403)) (lf 2056403) (lf 1135014319756378152))) (node (node (node (lf 110512261243017) (lf 6346436649659320827928) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1112470480947937288) (lf 1417261) (lf 1417261)) (node (lf 761941) (lf 120954869743628) (lf 761941) (lf 761941)) (lf 70927023611969)) (node (node (lf 14429659287) (lf 9298113862040845713436) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 135799216373774) (lf 2023575) (lf 2023575)) (node (lf 105180088500219139439820828) (lf 693635713857699860) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3178821)) (node (node (lf 103914386186389) (lf 9297942734051098345516) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472885) (lf 738665108095467528) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 8191246184813662093372) (lf 15369789605) (lf 15369789605)) (lf 3539325)) (node (node (lf 1008911880453079192) (lf 8412670162993851039802) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 999873891315466248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852433461) (lf 878307492533633076)))) (node (node (node (node (lf 1597573) (lf 1026927930309902400) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 9372062987713613070400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695939) (lf 846758097832804364) (lf 1695939) (lf 1695939)) (lf 2039929)) (node (node (lf 113261375897743) (lf 7895918118056491204636) (lf 113261375897743) (lf 113261375897743)) (node (lf 385065) (lf 135798813884424) (lf 385065) (lf 385065)) (node (lf 9076798001593970114710) (lf 8191048001141289992206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326221)) (node (node (lf 720660063086346376) (lf 9150485867354883948574) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 806234503990509600) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 81372451274772) (lf 53332690034719) (lf 53332690034719)) (lf 3277145)) (node (node (lf 105014166282395) (lf 9150485875051465343020) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 5903624711100845686792) (lf 8523341883) (lf 8523341883)) (lf 1117019166727536808) (lf 878288799225069596))) (node (node (node (lf 11074084997) (lf 1008922871206674443) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 9298276015816687157320) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 738678302235164684) (lf 7449731143) (lf 7449731143)) (lf 68727732019293)) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 135802974158860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120868889) (lf 738668411462385678) (lf 8120868889) (lf 8120868889)) (lf 3359007)) (node (node (lf 1286173) (lf 8412499016312405999656) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1112510066856788028) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 8117306070738196004896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195245)) (node (node (lf 8191210140627843072142) (lf 9372080991117006307372) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575905) (lf 693629116787933192) (lf 4362575905) (lf 4362575905)) (lf 13503584176538449985582) (lf 963877533244899358))) (node (node (node (lf 13355901063) (lf 1144037463741677664) (lf 13355901063) (lf 13355901063)) (node (lf 11745468579) (lf 9150593984532266614870) (lf 11745468579) (lf 11745468579)) (node (lf 1843401) (lf 990895278289027084) (lf 1843401) (lf 1843401)) (lf 139104597278908)) (node (node (lf 7822122132367603810436) (lf 7896071240443822080028) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 806232303759261710) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 990869990729809934) (lf 14967070931) (lf 14967070931)) (lf 3359035)) (node (node (lf 51131384602653) (lf 8265096200508301541416) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810909) (lf 122057804054622) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321437) (lf 87968313081888) (lf 15101321437) (lf 15101321437)) (lf 3252619)) (node (node (lf 106113677910173) (lf 9371972905825460846638) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459221260487196744) (lf 846751503984590856) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1728691) (lf 900827139401121836))) (node (node (node (lf 7379454317793297612932) (lf 7895981166252251250712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009357) (lf 806234502379896840) (lf 4094009357) (lf 4094009357)) (node (lf 121510330785941) (lf 7382859788) (lf 121510330785941) (lf 121510330785941)) (lf 70926620958785)) (node (node (lf 14429708439) (lf 8412724189696705167388) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1112492471986126868) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715324264476) (lf 8117288049742616723476) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3293509)) (node (node (lf 121506840682645) (lf 7084387488397454164012) (lf 121506840682645) (lf 121506840682645)) (node (lf 103915996946589) (lf 999873890375270408) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219110) (lf 990900776921169990) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 878287699444989976)) (node (node (lf 15235063971) (lf 8412616123096857378880) (lf 15235063971) (lf 15235063971)) (node (lf 598087) (lf 74775381508104) (lf 598087) (lf 598087)) (lf 16712114357) (lf 1008913530995081268)))) (node (node (node (node (lf 1335443) (lf 1135014321366990912) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 8412670170690432434248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925315) (lf 81371108376588) (lf 1925315) (lf 1925315)) (lf 8523849851)) (node (node (lf 122889) (lf 6346436651858344083484) (lf 122889) (lf 122889)) (node (lf 532521) (lf 135799215603724) (lf 532521) (lf 532521)) (node (lf 5839167513) (lf 6051252710184853962766) (lf 5839167513) (lf 5839167513)) (lf 3178773)) (node (node (lf 828750302635262088) (lf 8412670147600688250910) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94905178124558541550665754) (lf 1112511164489383968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 8117288053041151606810) (lf 69825364418591) (lf 69825364418591)) (lf 3277149)) (node (node (lf 105014166282383) (lf 8412670155297269645356) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 8117233999950018412552) (lf 12953575599) (lf 12953575599)) (lf 1925347) (lf 900827138327379996))) (node (node (node (lf 1006706695) (lf 1117009268907638868) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 8412679184486756958292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 999887084514967564) (lf 7449731087) (lf 7449731087)) (lf 70926889492541)) (node (node (lf 46732801187861) (lf 6862972507520915324956) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 135804584968204) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120770585) (lf 8117414147233648443406) (lf 8120770585) (lf 8120770585)) (lf 3457321)) (node (node (lf 51129505521691) (lf 7084360464600666636328) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 135802303381564) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 8117414157129253093408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342701)) (node (node (lf 2214846493) (lf 9298023799943902789678) (lf 2214846493) (lf 2214846493)) (node (lf 106115691421857) (lf 7305631303900850290696) (lf 106115691421857) (lf 106115691421857)) (lf 2056437) (lf 878296496611885096))) (node (node (node (lf 4899151881) (lf 1117019164512288870) (lf 4899151881) (lf 4899151881)) (node (lf 12550791331) (lf 9372063005305799114848) (lf 12550791331) (lf 12550791331)) (node (lf 14430150867) (lf 990900775847247884) (lf 14430150867) (lf 14430150867)) (lf 140204511772862)) (node (node (lf 7822230220957885309060) (lf 7822320292945868685340) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 806234502782550030) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 999877191192526862) (lf 16846119067) (lf 16846119067)) (lf 3277117)) (node (node (lf 51131384569869) (lf 8265105207707556298792) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 135804585246814) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709958095008) (lf 846766897147379748) (lf 123709958095008) (lf 123709958095008)) (lf 3449251)) (node (node (lf 123708011454623) (lf 7379562419573154644020) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221260487196676) (lf 8191246156226359771144) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 8121131109) (lf 878307492130979886))) (node (node (node (lf 122891) (lf 7822284261949826400280) (lf 122891) (lf 122891)) (node (lf 59927477723149) (lf 1112497968739041288) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098999269653364884) (lf 5903624714399380570126) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162371)) (node (node (lf 2214797333) (lf 9298185919634883772444) (lf 2214797333) (lf 2214797333)) (node (lf 4362543129) (lf 98416223698964) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 720657312829931540) (lf 139103322218709) (lf 139103322218709)) (lf 3227975)) (node (node (lf 990879889489084564) (lf 9297996777246626889772) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7084401006900703232156) (lf 5460875831733246869512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892581) (lf 999920070803832924) (lf 1892581) (lf 1892581)) (lf 878297595049787416)) (node (node (lf 1351717) (lf 7896161332227578953792) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 720654007852449804) (lf 1646791) (lf 1646791)) (lf 16443547861) (lf 878307492936286266))))) (node (node (node (node (node (lf 155653) (lf 1116999922454822970) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 8265105220901695832128) (lf 95119098552483) (lf 95119098552483)) (node (lf 876621) (lf 999877188910170124) (lf 876621) (lf 876621)) (lf 1040503)) (node (node (lf 3154370575) (lf 8265042148516679974936) (lf 3154370575) (lf 3154370575)) (node (lf 7449468943) (lf 74774038863880) (lf 7449468943) (lf 7449468943)) (node (lf 6376054855) (lf 666610817424326670) (lf 6376054855) (lf 6376054855)) (lf 3211529)) (node (node (lf 84122774184073) (lf 7822194193255813709854) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 1112492472388780058) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 846758102396534804) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3244363)) (node (node (lf 18144022454287) (lf 9150449846254446313516) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808193998979228) (lf 7305550239107557474312) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876169) (lf 122054381502558) (lf 1876169) (lf 1876169)) (lf 900827138058944536))) (node (node (node (lf 1409359877) (lf 1008916280780783688) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 9150548940839411433544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 893005) (lf 846761396367736844) (lf 893005) (lf 893005)) (lf 16980599003)) (node (node (lf 1812111379) (lf 9297915703657241051164) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 98417028366348) (lf 1532083) (lf 1532083)) (node (lf 5839069209) (lf 720654012952870926) (lf 5839069209) (lf 5839069209)) (lf 3490073)) (node (node (lf 102815008792731) (lf 9150359772062875484200) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 98417029152800) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195679) (lf 8117414153830718210074) (lf 123710025195679) (lf 123710025195679)) (lf 3244383)) (node (node (lf 122608365592731) (lf 9371909854331165917228) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 5903651732698609958920) (lf 17114325179) (lf 17114325179)) (lf 13429720636300764741676) (lf 1116999920441557020))) (node (node (node (lf 9597689991) (lf 1117010368419266646) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 8486511196778003169364) (lf 11342766245) (lf 11342766245)) (node (lf 14966972559) (lf 891802890870751244) (lf 14966972559) (lf 14966972559)) (lf 114852675792889672658288700)) (node (node (lf 99516071190675) (lf 9297942725255005323292) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7986855948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376104027) (lf 8117459183229922230286) (lf 6376104027) (lf 6376104027)) (lf 3473717)) (node (node (lf 51129237069837) (lf 8486367057400671240232) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 135802974470214) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 891800694532128800) (lf 8657838175) (lf 8657838175)) (lf 3285391)) (node (node (lf 35736342732825) (lf 9298059828740921819182) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304800) (lf 720650715760164872) (lf 106115624304800) (lf 106115624304800)) (lf 2023635) (lf 1008913530189774888))) (node (node (node (lf 110511187370119) (lf 7822122132363240767512) (lf 110511187370119) (lf 110511187370119)) (node (lf 128655344124076) (lf 135798812934152) (lf 128655344124076) (lf 128655344124076)) (node (lf 8043744303020015894674) (lf 999920069864292364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70927023841345)) (node (node (lf 10268893331) (lf 8265096193911231774748) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 78072573747214) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 6936669407425293664276) (lf 68725987057693) (lf 68725987057693)) (lf 3440961)) (node (node (lf 88521223397525) (lf 9298275998224501112872) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100906021037) (lf 666607512983797768) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693667) (lf 990882085223497764) (lf 7315693667) (lf 7315693667)) (lf 3375485)) (node (node (lf 864779649745649816) (lf 8265096207105371308084) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127008023044231) (lf 990866692060708872) (lf 127008023044231) (lf 127008023044231)) (lf 8389566517) (lf 1116999921649516590)))) (node (node (node (node (lf 1106053) (lf 954870336271843392) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 9298167925027583557696) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679555) (lf 693635708220506124) (lf 1679555) (lf 1679555)) (lf 2089207)) (node (node (lf 95668115988614) (lf 8265105198911463276568) (lf 95668115988614) (lf 95668115988614)) (node (lf 3154485289) (lf 98415418392584) (lf 3154485289) (lf 3154485289)) (node (lf 1108007568553951382) (lf 6051225688587089690638) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244301)) (node (node (lf 101715094446217) (lf 7896107270340352737310) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 98416626335770) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 990873289264693268) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162451)) (node (node (lf 86441664369572614550765582) (lf 7896107278036934131756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 639585921259388936) (lf 4362592287) (lf 4362592287)) (lf 2039977) (lf 1116999920173121560))) (node (node (node (lf 172037) (lf 1135017070347386952) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 9371954905720602493000) (lf 6912598055) (lf 6912598055)) (node (lf 7315496973) (lf 84669643309068) (lf 7315496973) (lf 7315496973)) (lf 17114816699)) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 103366105989132) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256153) (lf 7305649321597894688782) (lf 6510256153) (lf 6510256153)) (lf 3277083)) (node (node (lf 981886983952629915) (lf 6862972514117985091624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 1112511164757819428) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 990876589007536154) (lf 140202833862815) (lf 140202833862815)) (lf 3457381)) (node (node (lf 8191075032088930599054) (lf 9150611975841031946284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8117261021547782684680) (lf 1581121) (lf 1581121)) (lf 69826438291503) (lf 878307491057238046))) (node (node (node (lf 10134610055) (lf 1035951072684589152) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 9298185950421209350228) (lf 11342749833) (lf 11342749833)) (node (lf 15101173961) (lf 90167335747596) (lf 15101173961) (lf 15101173961)) (lf 139105000128732)) (node (node (lf 117110136316053) (lf 7822257242551085383708) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 693632411363393550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 891790800135438350) (lf 14832853203) (lf 14832853203)) (lf 3408183)) (node (node (lf 51129505521685) (lf 7896107275837910876200) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311901) (lf 135804450865244) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 999887085454999584) (lf 6510321697) (lf 6510321697)) (lf 3391859)) (node (node (lf 6510092321) (lf 9298113871936450363438) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 738665114269679624) (lf 1728707) (lf 1728707)) (lf 2056371) (lf 1144021519011135528))) (node (node (node (lf 756688309476966532) (lf 7084306412609045069848) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094009381) (lf 806229004821676040) (lf 4094009381) (lf 4094009381)) (node (lf 6241820693) (lf 122053039210508) (lf 6241820693) (lf 6241820693)) (lf 70926889590881)) (node (node (lf 10671546515) (lf 9371900838335818137628) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 98415821045774) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715726983196) (lf 693635715065659412) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3195205)) (node (node (lf 121506572230805) (lf 6862999537914772619308) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 846751500762972168) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547813) (lf 8191345264005464424508) (lf 16443547813) (lf 16443547813)) (lf 3383707)) (node (node (lf 1008911880453062808) (lf 7822320312737077985344) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486466154191170060422) (lf 999873891449683976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980582645) (lf 900827139937992756)))) (node (node (node (node (lf 1204359) (lf 1035935129564659776) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 9372081002112122585152) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794255) (lf 891794094777597964) (lf 1794255) (lf 1794255)) (lf 13872528070710259515448)) (node (node (lf 927837191354310790) (lf 8264852999531353325596) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 532527) (lf 78068748238860) (lf 532527) (lf 532527)) (node (lf 6510272597) (lf 693632415188598798) (lf 6510272597) (lf 6510272597)) (lf 3162383)) (node (node (lf 828750302635278484) (lf 9371846796239801221150) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 846775146974248992) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 81372451291156) (lf 69825498701911) (lf 69825498701911)) (lf 3178845)) (node (node (lf 122606352326811) (lf 9371846803936382615596) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 6051198663690790535176) (lf 4228243487) (lf 4228243487)) (lf 1925227) (lf 878296495806578716))) (node (node (node (lf 11074183301) (lf 1008922877850550356) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 9372062992111659581512) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 846764694902669324) (lf 5302181903) (lf 5302181903)) (lf 68727732019261)) (node (node (lf 29139004497941) (lf 9150359765465805717532) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 120958292295692) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967241) (lf 738668411596603406) (lf 8120967241) (lf 8120967241)) (lf 3490079)) (node (node (lf 18143888236565) (lf 9150368779262130241576) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311931) (lf 999902483382517820) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 8191093047033168429088) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244397)) (node (node (lf 8191210140077751713934) (lf 7084360467899201519662) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575997) (lf 693629117995892744) (lf 8657575997) (lf 8657575997)) (lf 13503584176538181550126) (lf 1026927928028200990))) (node (node (node (lf 13356032135) (lf 1117018065000661092) (lf 13356032135) (lf 13356032135)) (node (lf 12550791341) (lf 9371954913417183887446) (lf 12550791341) (lf 12550791341)) (node (lf 123159128408264) (lf 999902477677985804) (lf 123159128408264) (lf 123159128408264)) (lf 2089087)) (node (node (lf 7822230220957885309074) (lf 9150449837458353291292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 720654013691068430) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 990869991937769486) (lf 16846151899) (lf 16846151899)) (lf 3391803)) (node (node (lf 33537050976269) (lf 9150539916047970631720) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 135804585082974) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 87969521041440) (lf 123710025212065) (lf 123710025212065)) (lf 3375481)) (node (node (lf 123705863954589) (lf 7084387492795500675124) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459212463857270788) (lf 846751504118808584) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 9224480056518695862450) (lf 1116999921515298860))) (node (node (node (lf 900812294652502150) (lf 9150359763266782461976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7315365933) (lf 846775145363636232) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206549) (lf 8590819340) (lf 134705007206549) (lf 134705007206549)) (lf 14167680482238421270592)) (node (node (lf 14429642887) (lf 9150593952646429409308) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 891811142442729492) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 8191075026037589147668) (lf 123709890978005) (lf 123709890978005)) (lf 3342661)) (node (node (lf 121508719763613) (lf 7822257251347178405932) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971885) (lf 74774038544392) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007367) (lf 990900778263347270) (lf 15504007367) (lf 15504007367)) (lf 878288798956634136)) (node (node (lf 1368227) (lf 9150485886046581620800) (lf 1368227) (lf 1368227)) (node (lf 4899528713) (lf 74775381524488) (lf 4899528713) (lf 4899528713)) (lf 16980549861) (lf 1116999922052169780)))) (node (node (node (node (lf 1597587) (lf 1144021520621748288) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 9150539933640156676168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925339) (lf 81371242594316) (lf 1925339) (lf 1925339)) (lf 8389615675)) (node (node (lf 270351) (lf 6420223628153316507676) (lf 270351) (lf 270351)) (node (lf 1369129474180087848) (lf 98416222961676) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510272585) (lf 6936696425724523053070) (lf 6510272585) (lf 6510272585)) (lf 3195157)) (node (node (lf 1269787) (lf 9150611968144450551838) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 98417028988960) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424664186958) (lf 720660610022637594) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293533)) (node (node (lf 122606352326799) (lf 9150539918246993887276) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 8191020976244990836744) (lf 12953575583) (lf 12953575583)) (lf 2056427) (lf 954848888546885643))) (node (node (node (lf 4764803079) (lf 1135023667417153620) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 9150548947436481200212) (lf 1384489) (lf 1384489)) (node (lf 1695943) (lf 87968178241548) (lf 1695943) (lf 1695943)) (lf 70926889361469)) (node (node (lf 83418980732527781374738436) (lf 7822203199355556839452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 12013371404) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900407449786155080) (lf 8191201123528620867598) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3326257)) (node (node (lf 15944730714125) (lf 9150395800859894513704) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 103366106546236) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 8191201133424225517600) (lf 1843297) (lf 1843297)) (lf 3162479)) (node (node (lf 35736342749213) (lf 9371810776238875213870) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171361) (lf 8117288043145546956808) (lf 106115557171361) (lf 106115557171361)) (lf 2007251) (lf 878297596123529256))) (node (node (node (lf 4899282953) (lf 1135033563021803622) (lf 4899282953) (lf 4899282953)) (node (lf 15772115119) (lf 9372081019704308629600) (lf 15772115119) (lf 15772115119)) (node (lf 14698586323) (lf 999907975236206604) (lf 14698586323) (lf 14698586323)) (lf 1148555360443547838)) (node (node (lf 1237015) (lf 8265042150715703230492) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 738668412200583182) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 78072708431886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309885)) (node (node (lf 85835946946058649289785356) (lf 9150548923247225389096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 16576938092) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 846766898489557028) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 106113677893785) (lf 9298023803242437673012) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 891787500258377736) (lf 1630279) (lf 1630279)) (lf 8121131093) (lf 900827139535339566))) (node (node (node (lf 221195) (lf 7896071238244798824472) (lf 221195) (lf 221195)) (node (lf 12684992677) (lf 990890333439754248) (lf 12684992677) (lf 12684992677)) (node (lf 134154714497172) (lf 6936642382528994508814) (lf 134154714497172) (lf 134154714497172)) (lf 3252619)) (node (node (lf 1677893641) (lf 9371972895929856196636) (lf 1677893641) (lf 1677893641)) (node (lf 8120705081) (lf 98416223846420) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 8117306064141126238228) (lf 123709890928797) (lf 123709890928797)) (lf 3260743)) (node (node (lf 990895282853224602) (lf 7379562415175108132908) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697964) (lf 5682236760618164142088) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2040039) (lf 999920070938050652) (lf 2040039) (lf 2040039)) (lf 878300893584719896)) (node (node (lf 55528088969251) (lf 8265096213702441074752) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512009) (lf 738668406630367244) (lf 13490512009) (lf 13490512009)) (lf 16443547829) (lf 900827140340645946))))) (node (node (node (node (node (lf 90119) (lf 1135014320964337722) (lf 90119) (lf 90119)) (node (lf 99517145063587) (lf 9150548936441364922432) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 78072573444108) (lf 876635) (lf 876635)) (lf 974951)) (node (node (lf 81605370723245044522893318) (lf 9150485864056349065240) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 98415418376200) (lf 11745419407) (lf 11745419407)) (node (lf 122609976631495) (lf 666610817558544398) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 88520954929289) (lf 8264916051025648255006) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 990890334647713818) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8117459186528457113620) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260747)) (node (node (lf 52229017165851) (lf 9298023798844391161900) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 8117206978352254140424) (lf 1564735) (lf 1564735)) (node (lf 1876137) (lf 122054381518942) (lf 1876137) (lf 1876137)) (lf 954870333587488792))) (node (node (node (lf 73733) (lf 1026930679290298440) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 9371909869724328706120) (lf 1368103) (lf 1368103)) (node (lf 630797) (lf 891797393312530444) (lf 630797) (lf 630797)) (lf 16980598971)) (node (node (lf 10134659219) (lf 6420241642551826022428) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 135800423710732) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 720654013087088654) (lf 8120885273) (lf 8120885273)) (lf 3162395)) (node (node (lf 102815008776339) (lf 9297933724652820332584) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325083) (lf 135800424497184) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162959) (lf 8191201130125690634266) (lf 123710025162959) (lf 123710025162959)) (lf 3277151)) (node (node (lf 122606218043535) (lf 9150593961442522431532) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 6051225685288554807304) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845393964) (lf 1135014318951071772))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 9150593983432754987092) (lf 11342766217) (lf 11342766217)) (node (lf 15101190345) (lf 990882084149297164) (lf 15101190345) (lf 15101190345)) (lf 114852565098911132447113276)) (node (node (lf 99516339658901) (lf 6862999529118679597084) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 16576790540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 8191246159524894654478) (lf 6241869851) (lf 6241869851)) (lf 3506485)) (node (node (lf 51131384569883) (lf 9150449844055423057960) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 108863664685126) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 891800695740088352) (lf 6510338081) (lf 6510338081)) (lf 3309935)) (node (node (lf 6509830173) (lf 9371846805035894243374) (lf 6509830173) (lf 6509830173)) (node (lf 106115624272032) (lf 7305649318299359805448) (lf 106115624272032) (lf 106115624272032)) (lf 2023603) (lf 1026927928699289640))) (node (node (node (lf 92919001325701) (lf 8264843990133075312664) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344107682) (lf 806222407751811080) (lf 128655344107682) (lf 128655344107682)) (node (lf 1744981) (lf 120953527566348) (lf 1744981) (lf 1744981)) (lf 70927023808609)) (node (node (lf 10671562903) (lf 8412670146501176623132) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 98415821029390) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 7305604288900155785236) (lf 68725718556701) (lf 68725718556701)) (lf 3522881)) (node (node (lf 103914654638235) (lf 8264925065921484406828) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138605) (lf 693629111150673928) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315693605) (lf 990882085357715492) (lf 7315693605) (lf 7315693605)) (lf 3391869)) (node (node (lf 1008894837821505688) (lf 9298023806540972556346) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486466157489772093634) (lf 990866692194926600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7852564565) (lf 1135014320159031342)))) (node (node (node (node (lf 1204357) (lf 963877535526600768) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 9371954901322555981888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794253) (lf 720657306387382284) (lf 1794253) (lf 1794253)) (lf 2023655)) (node (node (lf 113260302033030) (lf 9150548914451132366872) (lf 113260302033030) (lf 113260302033030)) (node (lf 385069) (lf 135798813736968) (lf 385069) (lf 385069)) (node (lf 1108003719927611542) (lf 7305604285601620901902) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 101715631349897) (lf 8265042151815214858270) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 98416626499610) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 990873290472652820) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195219)) (node (node (lf 88521357615255) (lf 8265042159511796252716) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 639585922467348488) (lf 8523358271) (lf 8523358271)) (lf 1646761) (lf 1135014318682636312))) (node (node (node (lf 303109) (lf 1144024269602144328) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 9371972920119112007752) (lf 11342766243) (lf 11342766243)) (node (lf 1810637) (lf 84669777526796) (lf 1810637) (lf 1810637)) (lf 9372081034554964132026)) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 135802302988300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868937) (lf 8117306060842591354894) (lf 8120868937) (lf 8120868937)) (lf 3326235)) (node (node (lf 981886983818403986) (lf 7822203205952626606120) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 98417297424420) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 84670986158106) (lf 140202699579551) (lf 140202699579551)) (lf 3539303)) (node (node (lf 8191210140627843104918) (lf 9298276000423524368428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8657575999) (lf 8191047997842755108872) (lf 8657575999) (lf 8657575999)) (lf 13503584176538450182222) (lf 900827138461597726))) (node (node (node (lf 11208351879) (lf 1117015865977405536) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 9372062998708729348180) (lf 12416524425) (lf 12416524425)) (node (lf 1679561) (lf 90168543707148) (lf 1679561) (lf 1679561)) (lf 139105000128700)) (node (node (lf 117110136348821) (lf 9150422815860589019164) (lf 117110136348821) (lf 117110136348821)) (node (lf 319511) (lf 693632415926796302) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 8191345238716696985614) (lf 16846135515) (lf 16846135515)) (lf 3424567)) (node (node (lf 33537319477261) (lf 9371846801737359360040) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 120958292443228) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313249) (lf 999887085589217312) (lf 70925010313249) (lf 70925010313249)) (lf 3506547)) (node (node (lf 87046201075363972919820312) (lf 9298167915131978907694) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1859779) (lf 8117414143935113560072) (lf 1859779) (lf 1859779)) (lf 1859795) (lf 878300894926897196))) (node (node (node (lf 900803497552822404) (lf 7084324427007554584600) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020201997) (lf 1112473779482869768) (lf 3020201997) (lf 3020201997)) (node (lf 696341) (lf 122053173428236) (lf 696341) (lf 696341)) (lf 70926889590849)) (node (node (lf 14429642899) (lf 8265105201110486532124) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 135799216537614) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 6051252713483388846100) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3227973)) (node (node (lf 121508719730843) (lf 7084360466799689891884) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 891787497707765768) (lf 139101174472877) (lf 139101174472877)) (node (lf 134155788370084) (lf 103362683830332) (lf 134155788370084) (lf 134155788370084)) (lf 3277185)) (node (node (lf 11208532131) (lf 7896107289032050409536) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 999873892657643528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712114405) (lf 954870335466537012)))) (node (node (node (node (lf 1335431) (lf 1116999922857476160) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 7896161336625625464904) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925327) (lf 990873288056143884) (lf 1925327) (lf 1925327)) (lf 136905708437688)) (node (node (lf 1006739465) (lf 9150296715071022415900) (lf 1006739465) (lf 1006739465)) (node (lf 368681) (lf 98415820259340) (lf 368681) (lf 368681)) (node (lf 5839167561) (lf 693632415322816526) (lf 5839167561) (lf 5839167561)) (lf 3211535)) (node (node (lf 828746454143238280) (lf 7896161313535881281566) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11584834534455804051482) (lf 990890335050367008) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690001951) (lf 6051252716781923729434) (lf 53332690001951) (lf 53332690001951)) (lf 3195229)) (node (node (lf 88521357582479) (lf 7896161321232462676012) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 6936642379230459625480) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 878300893853155356))) (node (node (node (lf 90169886703749) (lf 1026937276360065108) (lf 90169886703749) (lf 90169886703749)) (node (lf 11745419399) (lf 9372081006510169096264) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 891800691847462924) (lf 7449862223) (lf 7449862223)) (lf 70926889558109)) (node (node (lf 46731190542357) (lf 9297933718055750565916) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 135804450734092) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510157849) (lf 738668412804562958) (lf 6510157849) (lf 6510157849)) (lf 3326241)) (node (node (lf 18143888236557) (lf 9297942731852075089960) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 1112511166368432188) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 738678307067035680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260781)) (node (node (lf 1318945) (lf 7084387489496965791790) (lf 1318945) (lf 1318945)) (node (lf 8657575969) (lf 6051252706886319079432) (lf 8657575969) (lf 8657575969)) (lf 111830139851395718072385586) (lf 1116999920575774750))) (node (node (node (lf 1122313) (lf 1135032463510175844) (lf 1122313) (lf 1122313)) (node (lf 15772016813) (lf 9298185957018279116896) (lf 15772016813) (lf 15772016813)) (node (lf 5839167571) (lf 103361341259788) (lf 5839167571) (lf 5839167571)) (lf 70927023726687)) (node (node (lf 7822230218758660702340) (lf 9298023790048298139676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 1112477078420455438) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 999877189850349582) (lf 14967070875) (lf 14967070875)) (lf 3440955)) (node (node (lf 51129237020685) (lf 9298113868637915480104) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919622172) (lf 122057804071006) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321377) (lf 87969521057824) (lf 15101321377) (lf 15101321377)) (lf 3408249)) (node (node (lf 106113677910169) (lf 7822257255745224917044) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259950292996) (lf 846751505326768136) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 2007157) (lf 1135014320024813612))) (node (node (node (lf 900812294652502148) (lf 9371720692151699734552) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7315234829) (lf 1112492471180820488) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 8590835724) (lf 134155184283858) (lf 134155184283858)) (lf 14167680482238152835136)) (node (node (lf 7895918115861830975622) (lf 9298167905236374257692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 98416223682580) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 720657311487754260) (lf 139103322218715) (lf 139103322218715)) (lf 3162439)) (node (node (lf 121508719730837) (lf 8264979109117012951084) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905971869) (lf 74774172762120) (lf 139100905971869) (lf 139100905971869)) (node (lf 15503777959) (lf 999907977518104646) (lf 15503777959) (lf 15503777959)) (lf 878294296514854936)) (node (node (lf 15235080355) (lf 9298059838636526469184) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 666610811518697484) (lf 4899528713) (lf 4899528713)) (lf 16980549845) (lf 1135014320561684532)))) (node (node (node (node (lf 1597603) (lf 954873077803057163) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 9298113886230101524552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173398220994) (lf 81372450553868) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8523833403)) (node (node (lf 106505) (lf 7822176177757792567324) (lf 106505) (lf 106505)) (node (lf 434227) (lf 135799618306060) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 7305631307199385174030) (lf 8120967255) (lf 8120967255)) (lf 3227925)) (node (node (lf 32437673631771) (lf 7084324435803647606824) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 135800424333344) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 720660610156855322) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342685)) (node (node (lf 87421577519247) (lf 9298113870836938735660) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 666607518889443336) (lf 17114341567) (lf 17114341567)) (lf 68726792429613) (lf 954870333855924252))) (node (node (node (lf 4764852231) (lf 1144030866671910996) (lf 4764852231) (lf 4764852231)) (node (lf 2751766537) (lf 9298122900026426048596) (lf 2751766537) (lf 2751766537)) (node (lf 1827023) (lf 87968312459276) (lf 1827023) (lf 1827023)) (lf 68727329366109)) (node (node (lf 83418980840614172431630340) (lf 7895990175650529263644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 16576774156) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691792315561036808216) (lf 846754802519474190) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3375413)) (node (node (lf 33537051025429) (lf 9150422822457658785832) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 135802303545404) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 846764698124124192) (lf 6510338141) (lf 6510338141)) (lf 3211631)) (node (node (lf 35736342749209) (lf 7822320302841473335342) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 8191075019440519381000) (lf 869299194305118368) (lf 869299194305118368)) (lf 2007219) (lf 878307491728326696))) (node (node (node (lf 40134926082057) (lf 1135043458626453624) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115107) (lf 9372081032898448162936) (lf 15772115107) (lf 15772115107)) (node (lf 14295916691) (lf 108858899480588) (lf 14295916691) (lf 14295916691)) (lf 140204243140798)) (node (node (lf 2080579607) (lf 9298059818845317169180) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 891811142040076302) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 78073916391438) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 9150593959243499175976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 12013535342) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181492323) (lf 8191246171619522560036) (lf 7181492323) (lf 7181492323)) (lf 3539321)) (node (node (lf 123705863938201) (lf 7822320306140008218676) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687899719) (lf 891787500392595464) (lf 56630687899719) (lf 56630687899719)) (lf 8121131061) (lf 954870335063883822))) (node (node (node (lf 3020136461) (lf 9150449835259330035736) (lf 3020136461) (lf 3020136461)) (node (lf 12617883812) (lf 1112510063367127048) (lf 12617883812) (lf 12617883812)) (node (lf 1098999269653364884) (lf 7305577264003856629774) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3514795)) (node (node (lf 2214797321) (lf 9298275991627431346204) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 135799619190804) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218701) (lf 8191093040436098662420) (lf 139103322218701) (lf 139103322218701)) (lf 3342663)) (node (node (lf 990895282651873428) (lf 7896071249239915102252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401697948) (lf 5903597689503081414664) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892553) (lf 999920072146010204) (lf 1892553) (lf 1892553)) (lf 878304192119652376)) (node (node (lf 29140078370853) (lf 9150539929242110165056) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 846754799297871884) (lf 13490512009) (lf 13490512009)) (lf 16443416757) (lf 954870335869190202))))) (node (node (node (node (node (lf 155655) (lf 1144021520219095098) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 9371909865326282195008) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519692063703050) (lf 78072707661836) (lf 12175328519692063703050) (lf 12175328519692063703050)) (lf 974935)) (node (node (lf 96217938911367) (lf 9371846792941266337816) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819226767) (lf 74774777528328) (lf 12819226767) (lf 12819226767)) (node (lf 122609976533143) (lf 666610818766503950) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 88520954912905) (lf 9150359766565317345310) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 1112510064575086618) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 891794098670321684) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3293515)) (node (node (lf 52228882915343) (lf 9371810775139363586092) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 8190993954647226564616) (lf 4362592315) (lf 4362592315)) (lf 16711983305) (lf 1008913529116033048))) (node (node (node (lf 1409392645) (lf 1035937878545055816) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 9150593976835685220424) (lf 3154452519) (lf 3154452519)) (node (lf 7315628109) (lf 990876586591076364) (lf 7315628109) (lf 7315628109)) (lf 17114816747)) (node (node (lf 10403094675) (lf 6641602571436743295004) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 98417296834572) (lf 1466515) (lf 1466515)) (node (lf 6510256201) (lf 720654014295048206) (lf 6510256201) (lf 6510256201)) (lf 3195163)) (node (node (lf 837756402579759250) (lf 9371720700947792756776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 1112497970618089508) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862871) (lf 891797397205205018) (lf 140202833862871) (lf 140202833862871)) (lf 3318163)) (node (node (lf 122608365592719) (lf 9298167914032467279916) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 6936669400828223897608) (lf 17114325167) (lf 17114325167)) (lf 110016824868412175078228012) (lf 1144021518205829148))) (node (node (node (lf 11208302727) (lf 1144031966183538774) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 9298167936022699835476) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695945) (lf 999889283538255884) (lf 1695945) (lf 1695945)) (lf 139105067049149)) (node (node (lf 117108525703317) (lf 7084360458003596869660) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 12013535244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087579) (lf 891790798793261070) (lf 6376087579) (lf 6376087579)) (lf 3522869)) (node (node (lf 18143888187405) (lf 9371810772940340330536) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 999920075568562268) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329633) (lf 990879886200242208) (lf 70925010329633) (lf 70925010329633)) (lf 3482023)) (node (node (lf 4362346521) (lf 8265096203806836424750) (lf 4362346521) (lf 4362346521)) (node (lf 106115490054304) (lf 8117306057544056471560) (lf 106115490054304) (lf 106115490054304)) (lf 2056419) (lf 1116999921246863400))) (node (node (node (lf 110511187370117) (lf 7379409281792660979736) (lf 110511187370117) (lf 110511187370117)) (node (lf 128655344124066) (lf 1112467182413004808) (lf 128655344124066) (lf 128655344124066)) (node (lf 5704933397) (lf 120953661784076) (lf 5704933397) (lf 5704933397)) (lf 70927023808577)) (node (node (lf 10268893319) (lf 9150539909450900865052) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 78073312411662) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983244) (lf 8117261028144852451348) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3547567)) (node (node (lf 121506840682651) (lf 9150368781461153497132) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557138589) (lf 720650709317550088) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604257418382426148) (lf 999889285820432420) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3416479)) (node (node (lf 1008911880453079196) (lf 9371846811632964010042) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7896134315035445444742) (lf 990866693402886152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852564533) (lf 1144021519413788718)))) (node (node (node (node (lf 1335429) (lf 1008913531800387648) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 9298276011418640646208) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925325) (lf 738671705165299724) (lf 1925325) (lf 1925325)) (lf 2023639)) (node (node (lf 113261375774854) (lf 9150593950447406153752) (lf 113261375774854) (lf 113261375774854)) (node (lf 4362461225) (lf 98415418540040) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553853078) (lf 8117261024846317568014) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293453)) (node (node (lf 6789122479188201341064) (lf 8412616104405159706654) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 135800021843994) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 999880489727410196) (lf 1826911) (lf 1826911)) (lf 3211609)) (node (node (lf 88521357615247) (lf 8412616112101741101100) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 5682263782215928414216) (lf 4228341791) (lf 4228341791)) (lf 16711753897) (lf 1144021517937393688))) (node (node (node (lf 10000343173) (lf 963886881576763476) (lf 10000343173) (lf 10000343173)) (node (lf 11745435815) (lf 9371981927318366765128) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 84670985486348) (lf 6375989319) (lf 6375989319)) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 7822194192156302082076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 108863664209932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704851481) (lf 8191093037137563779086) (lf 5704851481) (lf 5704851481)) (lf 3490077)) (node (node (lf 981886983952621714) (lf 8264925063722461151272) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 1112497972228702268) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 6936714450018637217824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178861)) (node (node (lf 8191210140627843104910) (lf 9372062976718496792620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362575929) (lf 693629116653715464) (lf 4362575929) (lf 4362575929)) (lf 13503516619794991923246) (lf 954870333990141982))) (node (node (node (lf 13355835527) (lf 1135030264486920288) (lf 13355835527) (lf 13355835527)) (node (lf 828755251310133384) (lf 9372081013107238862932) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843405) (lf 891816085010481164) (lf 1843405) (lf 1843405)) (lf 139104999932092)) (node (node (lf 6641530511650192507012) (lf 7822284264148849655836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 720654009127665678) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 990869990595592206) (lf 14832853147) (lf 14832853147)) (lf 3522871)) (node (node (lf 51129505521677) (lf 7896161319033439420456) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 120958292590684) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838113) (lf 999887086797176864) (lf 8657838113) (lf 8657838113)) (lf 3539315)) (node (node (lf 88521357631641) (lf 9150611976940543574062) (lf 88521357631641) (lf 88521357631641)) (node (lf 6778691657) (lf 8191201120230085984264) (lf 6778691657) (lf 6778691657)) (lf 1859763) (lf 878307491996762156))) (node (node (node (lf 900812293645844612) (lf 7822194189957278826520) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7315234853) (lf 806232303356608520) (lf 7315234853) (lf 7315234853)) (node (lf 6241820693) (lf 122054381387788) (lf 6241820693) (lf 6241820693)) (lf 70926889394241)) (node (node (lf 10671546503) (lf 9371909845535072895004) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 806232304161914900) (lf 4362543157) (lf 4362543157)) (node (lf 105181121517887267174711324) (lf 6936696429023057936404) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3260741)) (node (node (lf 103914654638229) (lf 9297969755648862617644) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 990866690986311688) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 103362683846716) (lf 1892455) (lf 1892455)) (lf 3309953)) (node (node (lf 1351843) (lf 8265042170506912530496) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 74774173548552) (lf 1646665) (lf 1646665)) (lf 16712114389) (lf 963877534721294388)))) (node (node (node (node (lf 1597575) (lf 1135012667535654923) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 8265096218100487585864) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794243) (lf 999880487445102604) (lf 1794243) (lf 1794243)) (lf 2056315)) (node (node (lf 122893) (lf 9371657643955939688476) (lf 122893) (lf 122893)) (node (lf 532525) (lf 78073311641612) (lf 532525) (lf 532525)) (node (lf 8120885333) (lf 693632416530776078) (lf 8120885333) (lf 8120885333)) (lf 3326223)) (node (node (lf 828750302635278472) (lf 8265096195010743402526) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751533025091634) (lf 1112510064977739808) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701855) (lf 6936696432321592819738) (lf 69825498701855) (lf 69825498701855)) (lf 3244381)) (node (node (lf 122606352326807) (lf 8265096202707324796972) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 7305577260705321746440) (lf 12953575611) (lf 12953575611)) (lf 7315742819) (lf 878307490923020316))) (node (node (node (lf 1105927) (lf 1035944475614822484) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 8265105231896812109908) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 990879885126008844) (lf 6375989263) (lf 6375989263)) (lf 70926889492573)) (node (node (lf 46732801155093) (lf 9371720694350722990108) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 122057803939852) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967193) (lf 7305757407988951777294) (lf 8120967193) (lf 8120967193)) (lf 3309861)) (node (node (lf 33537319477275) (lf 9371729708147047514152) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 103366106382396) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 738678308409212960) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309933)) (node (node (lf 18144022470681) (lf 9150449847353957941294) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268288241696) (lf 6936696422425988169736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2023669) (lf 1144021518340046878))) (node (node (node (lf 2751668233) (lf 1144039662764933220) (lf 2751668233) (lf 2751668233)) (node (lf 15772115117) (lf 9298276029010826690656) (lf 15772115117) (lf 15772115117)) (node (lf 12470404365078758055954) (lf 103362683437068) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 140204511772894)) (node (node (lf 7822230220957683957892) (lf 9371810766343270563868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 738668407637180430) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 999877189984567310) (lf 14698569883) (lf 14698569883)) (lf 3506491)) (node (node (lf 51131384569877) (lf 9371900844932887904296) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187765) (lf 122057804218462) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101304993) (lf 8191201135623248773156) (lf 15101304993) (lf 15101304993)) (lf 3424633)) (node (node (lf 123705863954585) (lf 9297996781644673400884) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221260487163908) (lf 8117459179931387346952) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 8389599349) (lf 1144021519279570988))) (node (node (node (lf 106507) (lf 7379562404179991855128) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 891811141637423112) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574963860) (lf 5682263785514463297550) (lf 120960574963860) (lf 120960574963860)) (lf 14167680481138641207360)) (node (node (lf 1253401) (lf 9371954881531346681884) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 135799619026964) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 720657311621971988) (lf 123709890977949) (lf 123709890977949)) (lf 3211591)) (node (node (lf 846764701413228692) (lf 9150422824656682041388) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100905906333) (lf 74775380721672) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108012517094375590) (lf 108860241969222) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 878296495538143256)) (node (node (lf 1859747) (lf 9371846814931498893376) (lf 1859747) (lf 1859747)) (node (lf 598025) (lf 693632409685573644) (lf 598025) (lf 598025)) (lf 16980549813) (lf 1144021519816441908)))) (node (node (node (node (lf 873787397950718084) (lf 954873085252239432) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 9371900862525073948744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 720660604922314764) (lf 1679437) (lf 1679437)) (lf 17114833147)) (node (node (lf 270349) (lf 7895963154052764991516) (lf 270349) (lf 270349)) (node (lf 483379) (lf 98416625664012) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 8117288046444081840142) (lf 6510272537) (lf 6510272537)) (lf 3277077)) (node (node (lf 85232590831888008332066826) (lf 7379472340983537303592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107355) (lf 98417029005344) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664121374) (lf 7305649328194964455450) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162463)) (node (node (lf 105014032031887) (lf 9371900847131911159852) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 666607519023661064) (lf 12819325103) (lf 12819325103)) (lf 13429788191944845590604) (lf 963877533110681628))) (node (node (node (lf 4764917767) (lf 1008923977362178134) (lf 4764917767) (lf 4764917767)) (node (lf 10920724715757726105608) (lf 9371909876321398472788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695887) (lf 87969520418828) (lf 1695887) (lf 1695887)) (lf 68726792364093)) (node (node (lf 83418980840616371454885892) (lf 8264925057125391384604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460757) (lf 7382392844) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900407449651839000) (lf 846754802653691918) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3391797)) (node (node (lf 51129237069845) (lf 7822284270745919422504) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 990900781685899334) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 8191246169420499304480) (lf 70925010329693) (lf 70925010329693)) (lf 3244399)) (node (node (lf 4362346527) (lf 7896107279136445759534) (lf 4362346527) (lf 4362346527)) (node (lf 106115624304824) (lf 720650714417987592) (lf 106115624304824) (lf 106115624304824)) (lf 2056439) (lf 900827139132686376))) (node (node (node (lf 79791760605869319544422404) (lf 1144050657881211000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102266259734690) (lf 16576774195) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698602707) (lf 108859033698316) (lf 14698602707) (lf 14698602707)) (lf 70927023841401)) (node (node (lf 5838675991) (lf 9371846795140289593372) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 990890333842407438) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 78073916407822) (lf 68725987057749) (lf 68725987057749)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 9298167911833444024360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665325) (lf 16576938094) (lf 103916399665325) (lf 103916399665325)) (node (lf 8634112179769926238370) (lf 891802893421166628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3187075)) (node (node (lf 123708011454621) (lf 9371846808334429126708) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854519879) (lf 891787501600555016) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 8389566565) (lf 1008913530592428078))) (node (node (node (lf 81000834017453136196747268) (lf 7822320290746845429784) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 999897532694511624) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 8117234003248553295886) (lf 134155184283796) (lf 134155184283796)) (lf 3547567)) (node (node (lf 84626873552489231146975240) (lf 9372062967922403770396) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 806232304564568090) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 8117414150532183326740) (lf 139103322218653) (lf 139103322218653)) (lf 3162443)) (node (node (lf 990895282853224596) (lf 8265006130714777223212) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9298023808194401632412) (lf 6051171642093026263048) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892521) (lf 120953661915228) (lf 1892521) (lf 1892521)) (lf 878307490654584856)) (node (node (lf 55528894308389) (lf 9298113881832055013440) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646729) (lf 891790796242665484) (lf 1646729) (lf 1646729)) (lf 2023543) (lf 963877535123947578))))))
set_option maxRecDepth 524288 in
private def p22421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d362218e0a8e8f009c6f3474380f637aa351c13b0d451cee2fe8db48e5310f46d9447f8c1611fa2b8c6050ae10c5614f83148c271804309411f80f6047a156c29d05590ac614e82b0810b01e4042407f80ee01fa36ec4431a2d0b3e3ac82ce8d5b1b7435646a18dba1a8234bc6dd0d2d115e3b084568dff1d8437f46af8e521aba395c7470e551c9e3b387648da71d9c36946b18ed61ac238fc7270edd1b6e39386da8e231d0c3b6470d8e861c4237cc7510df11c0e3af87028cf31d7c33c40098ebe0022385c75f0e751c1e3af871e8b6b1d3c2da47058e9a16d222bc70d08ad1c0e3858456880f1c1420347018e06101a37fc701080d1b3638384068cf31bfc20342cf8d9a0b3a004c679001119ee211867a9be718246f94df788c237da6e2c60b1b8924e617e893887db0f241f643e587920f9232bc60b0cad1966305865888c70f2c231465d8c161972057c2a7015d0b1e15082c69b1318346c445778c1a15da1f5c3c907d50f9e1e483e68abf0f342af4d878c1e361a244c60f0911124630784908917183c245448f8c1e123a744c43f1c2116c62d8851f1d0f1d04392c7430e49379e03b813b0146379c03f4e8585d6042415b80ce9cdb13347364e8383de007a740c483080e0f8438087610ded39fe20484130a091d1639387449cfb19542d84e7b808a011c17540758b2a16c2039c073001601d23a5c63f09d91b2e16785b50e961b2a111c24905d5086e111800f043539e6180830b019d39de0ce82ea9cdb132c2e946e7849a0baa367c2cf0dce1b3a353c7610d4d38c62cc8e309a2f13540d08e6c826b04d46198c230272314209acd17026a053c6914d179a72050c68b4e75813a2f3a344c7610d1115362a686371415363e1518d8e9ce7203c40d866510291c6638c87430ddd39c626485049cdf02745c64e6d9c9a04a2735c6290cb539a631f85a49ccf02746374e6584aa1072731c28705d539860218e5f805e01aa725c5090a0a18942fa8e4a9cbb39740a6813702a2309a72ece5d02b2051460f4e5d986e050468c4e5b8a9a13b2194c2a30651396604f8b749caf166c2e94e5583de0992246c60f09191aee36e86ba9ca7079c0f2830b077d394600a821c9c9f04bc726c01301191ace39486b29c9711c472085d29c93152c2744dfb81ca37ea723c0170839383e0d08e0e8d371d8434d4e45813e318270dc52f0c1e03c4246469d8ea21a72352c6a50ebe1ba2705ce0b0a62023422c8e1a9c8707bc10f4e41879a166420e4e3f8b3638f62cc85d28d6b1b7435a4de58c1e379271dc549148d38e62a484e69c6f10b42ab84529c6b006c20e4e3389aa04aa718c1f704cd38be018810d048e01d2716c3cd0ba538ae0f782189c530c2c1de4e278a7e13b2712c0431b29388e083806c9c4308f46214e1f8e6a0d5436cc7430db11a4636e86909c3b005404747158ec21c5270dc04b0919386626485349c2f17d43264e1582a213b2709c0a70ca13846021808c9c1f029c706c4d50251382e307860b0a71382620684091c0f183c305852e8d571d0c3554e0583de099a701c19b0a6938062d28dff8a6e1c6a6fec2a7054a007a6cbcd970b4937ee037806d061e044a39bc19503320baa29bc7270e6d14ce29b84130a6537e620a841b0a6137de076848a9ba3182c1d18dd08cb7182c32d4df58542031418282c68e131c2420346158c121852398c7610e6136963048da49be70c446d24df1873a0f1218cc29f023a0c626f7c29f063137b62c5858900dd37ae2638187023d37a617083c48dd71d843754de7823e36643434de588b212326f1c6910dba1bca360c7590d811b463b586d09bc306bc1574ddf8be6192a6eec3091bb70e741df4dd98bee0b22363c157184d19fe33f86c6855f0a741574dd78c16187c32b4dd585420da418085f7058d1ae63a386b89ba71b8c3abc7590ead0b2e15082ca8d7f0a8418082c6835f1afc3aa41ab83560b840d74ce3827e307a3a4cce3028633fa372c67f0dc91a0634087490b692e4e05b81ff17251afe3b386be9ba318ac32d46c98d021b241674dcf829e33826e6c5cb05d5372e2fd82c88d47050c09a8cf08cfb19f43514dc98546182c31585d2858b0a8416242c985420b226e3c61b062f0a7c18b4dc58c3e19626e1c17103d537060f78260928b02ec4a0c6ef0d3f1d0c34f493f88b211ea328c4cf02510b0e15082c28c9f19442dc864e92730bec17a8938878f251449f84a912810466234846d18fd044608c82d702210f0e1e382d3078536fe05381289b7b25fc33389a89b771ccc376c7510dd936de16f83be8e1f1bac3b0870e87d30f241f4447f9b6e0b8432e447788ee16ec23f4db98b72172423a4db78c16122c2e486569b6b032c23d495d9b6a256c4ae849312a536d66da8959092e25426dac49d0952253a6d9c5550a6d19ee1ea86ed0cf61ccc2d14db186020f026d7c4ed1b5b1a346d5c7430e3136a62118565005a0f5235bc6f10e4e1ada6d3c31d0322049a6d2c5eb0c29368e0c7808c8e971d9c3a546f58ebe1bd26d0c015001e01ba6cfc2cf0d7a1dac3644d9d849601ba6c8c3a90c3e3642349c75f0d25366e08282ea9b331d7c3524d978e6e1c9c3474d95887e023a6c9c40f082a114a6c8c60b0a56196a6c7c3a30c560ca26c6c30b03b6044a6c5c60b1b1308dc2bb4d8781d2122a2b8c55b0ae1) (q (ReplayFast.packedGroup 6 0x3bc6fd810b045e0baa7dcc06f01de1b9a7dbc23705113ed62d98e870a353ece1b583c2856700c4159824704313cce2678f329f6319242e94fa9899210f47d44fa7899e05b47d34faf84f6086a18dc2eb1cc60c6c12f4fad863e049a79ac1691e693eae2848505083a192432384711c593ea62a885349f4f0c7c095474f8e9e04b27d2c30907893e8e220804f0ea20f9c0c084810a393e862aa84529f3f0c141614f9d809201ba7cdc46b09791b8620c801e89af029c37084d70ca23e66760847501a13e5e33489f29ca3002c7284f9588760fec02483e89f2710ec71b4f91815606340944f8f86060b0a7c6c2bb0431370613d8dc09f1705a470745b1811a023c0c0827f0b613e2631f85951b2d3e1e18280cb02291db601982bb043e006415281ed0ed93e1618f82629ab313641918d589f070fdc6f34f81843a086c0f882bd0ba53dfe1fa803b09063a7c1f04f7d898a04e408f4f7b82a2150426184270e953c160c08f049ef3109401483d29eef07bc18f82649eeb15442294f7383de097a7b8c3d30e32139a7b7c45901e2122a7b6c40d08a51436286807e9ed7066c3a84f699ed212b42538a089ed327ec25989fc9ecf10b42824f6588620f827b1c1ef04413d86721827c9ebf3bac15846cb8ab61b2a7aec04f08820f9a7a3c0e9091938d617082d3022d356671a812c9447155c282497988663d1a4b8c5bd0b6e1cdc744496f89060fc450a496b887e0232455c17501a522a627c85f50c951806295834d875219721a3c60105fe0374167433b868e0d3419d89d2914f22a419b88a7065a22aa19bc8a906620cdc4b648a9915225ac1a1897084d7220c135491182e60dfa486c90d130a25bc1968978921b24344b8833912d92436199834512d5242e07281b2910b032c44245a9921a244424e890a81c7039c071801e8b43168420185a8910709d444146b79bc601fa100c3d50d6e080201cc039007a2db2447cbf701462fd2446c0ed003d222e15281f71cd922162fe82c8910709c41368d5884d7310462a826b189122064458881111a220c24e8884911b129424f8a269103222c5108881096e288a445c88f1eba222c259888c9ebb12e425a8a50911f126c25084a3111d3d6e01e84330109310613a826f04e63102779c5dd1de53d6636887629eaf003c1324f558066033a7a9c0a5019d3d4613a85a48a1b36b427445078a0e103428640ef81de03940364f4f9b5613c27a6c43f08a5365e2158d9700fd3d2e0b386509e93120c7a3c03d07c13d1626a81930a613d0e31f84ee9d2b131474a4f4188d63a12356c6ad0e393cfe343807e9e7b0f4c38c84e89e7710fc6d14f39831e3a2215ac2b5019d3cde01283f71d613cd60538f33863e04b2798c229047d3cbe32e865705a616e430a4233803e37f411982ea9e5b1884311841c9e57002c00a822086530e5c1944f2983be0d9c1e04eb5809e3ad2793c3a71b890e36331838d076d3c962dc85bb0a4e122c170865a9e470e2c1db4f218b6e170c23d4df586ea37d278fc4fd0c9d374e6e983b69c4f130c7134f1d8c4a099278dc3a90cb53c66282850d098218bc78bc6790e5e16926fcc4151bf214bc1d486589dd71ae43614dbf9dd636fa78ac167099e1412789c41b0a093c46267812c9e1f101c786cdab09cd3c2e0b181931b7d124e1f08493093e02ea784c44303360232783ce8509863b9a782c27f01213c0e26a81b09e031bac1e942158bf608523b5c76b0d993bfe13785951df23b8a77ec025084211a41fb8e490e320f4a0d2c1a501193bee269859b08393be629b86cc9def00b42b283d88e031be43804215842a0b1277ac42108de3abc38c8ea89de70bd43094ef188460f4a777c5090a0a17d431085d29cef028c73b4eed8c560e8e1d186589dd70e840964eaf80563aba708c44303423842774c70d0df53b9e6d584069dcb0f9424285d29bf737ec0364493894e124c1f04e4988d23922771c5651d913b86241851c9dbf1a4403f4edd81e2123a387c3d30e1e12f2373c2450dcd3b6e21a86789db30c141634ecb88da3b2c4a083d29cc70a147314ea98a823aa276bc16b014e04b276ac4c90a053b4e104801e9da30b4c0d64e77830a131c08f419f833e39da767c10b1cf53b2e2368eca9d9b028c05d4ecb81f202ea764c5950b45157e0fb855e9d8f0c1408b4ec58a7e139a761c69d0d5103662f880d89d3300c474c4205840a007a760c0cf0bfa034275fc19b0886384275ec6f90e2d3aee24183e09d731bfc39040d9860e1852069c0d9001a034a75bc18f0dc13abe2108eae9d6b11040474eb388de02ea758c46d07a53abe23783d29d5b023402582ea9d57116424546ab8d56101a754c4c309d1366e0868d9a9d0b130c7424ea787c23a961e98ea38dea1ba2750c39f06513a7e28e8e9d8e4a1bea74dc0491d33092c0354e9788ba02ba74ac0a3027e047a749c0eb01de007a748c4270c6e16a2747c01300d93a3637484c50cf13a2e05d805907a53a1629e84e89cbf109c31b85a49c970fcc1e94e0b9cf601aa370c1631b7d1b4e36986e09bd7130c3844de788d20f4a6dac1ed003d36ce0aa802700fd345e2d2840509d91d660b187588edf11bc1ec476d80663a123b5c7450b5d1d9e0838e5e8ecb131c3a3476182020424175475f8882013c0494759814e03423a8c441009e02323a7c2a31c95) (ReplayFast.packedGroup 6 0x15ce2b485730abd3a367468eaea153155c2168508a14f165431b859ea14b16542cf50a38032003c06b50118052109480850a18b2a427a2d0c5650b4236a284fc63902a6365a84ec6630cbe27ca84dc19302ca0c7c7194fe389063f8a84cc1811eb53e761fe8f9c8d6f00a42128f8d02b21ada6e1c1071b853dfe0ac8f7ea12f3a8c77850958ad617dc10d509387e22f5a848c46917cd396e31b8e5aa11f00a4281850908ca04c4807508d88d233c280fc02f01df010c71280ef1d11395e0b5901e96830fb45a04e3184ce38c472b4ed5885a154476a476d82de1db279fc13b20ee3cfa70cc5531c31422e18f8d18a037059c80d4f4388de130c7a15045814a4112844c1710a0d421e0aa86371b2d42162179008a107010c6ce475f833e1d7a840c3cd03e2007a83fc4cf025d41f60b985069abf09b46af507b831e41b283cc30105d541de21a9008a0e33e0c26290709d6300ac758507581f604fc05d5073815211d2838d04d0dd141be21a8f16a0db3ddc18f8165083604aa3b5c5950ed51ab683386ad1d2941ae757871920cd41a60468013019e0c040f15067898a11bc09f84e8a0cb366c373806aa0c7183c3058532a0c311041f487510aea06640ca872b8dce366c03945678e56159a82fc483105d41761c1825306f9416e20984091fb637d428150599fb60b1c2fb8506a0af0f2c22e801ea0ab0e641df45a788460f546dd85a6a0a700ec75d505188ca3bc2827c5951db541362ca84310cf11bfe2ca84310dfd3e0e2108f82a09711b4766504984e618fc78b5047873a197281cc48320713d3e757846f02963d3c3775045814e06b270fc3b31c3d410e1da86550ce541062ca85a49a2f09cc31f81511a2d40fe10f801901ad1a063408752a07b06843a8503b80f640ea15bc10b056d40ee2638eb91ef540e607c90309d97028c0998eca9efb0dc410f4d99800636647be50378b2a19ea2d0c6f10a6e168281ac345035d19ee016856504de19ea819c2a1054a087a161c20b06060dc41615031805611b4387502f805e040c05280d0a05b091c12082eaa05705a4096502981ca0baa15bc2b71ea9384e0f78e1287430e841be4125803e029473140eb811e104420a8443003e099c04580eb0249384e13d8e12a04f194c03a5025833e369a7b1c27b1ec5408e15d88aa87db11041f64e6984e639a2727c4430342393a810c4c520413c5e2ca8f169c3f09cc31c8e1f0b49408609c84e8a03b07bc80e42238486088a055c0ab025d407e267850aa03b0c7c13d825e9ef70614263851c8d5701ec26386ab1ced38067bd863f1c013aa60a5846f1d51406e267812aa01301ec8044fff89aa3ffa2d1c56504de168a80cceef08393b5e3738072824b0e8409281ac9b9f1c2c3974d19899e3b5a351c6a31b9e051c0aa8d189b9f1a8c6e78ce69da7085c769417b82fe3ffc0bd5017884a00a40a190151b5a01fa0d2c04b03494056262814309d934e6009812e87db1834307804f07d933be69c815902aa33ba69ccd3902a633c2809c45908e940460a9846d201f01fc6f183d28d4b3abc3528e94a01b361c2e88d9a9cc3041c730500b9d5e378c6d95009898e19e2803c2a7054604b2726c44303420232328c167031e3934328500580862f52750c2651d4209827b1c03305763d8a801c44303360242800c48d0a713ffe053812e9d5b1cdc756412386f6048c1c14e7d886a39f27c4c0e50225135e0b184d69eff09e47c44ecb80563b2a3a6c7510e993d462178f7e867710ac7a8433786760cda59ec42316793fae2108fea835f0bd40d74f4988663d227c1c0251f053ca61808f289adf108c6b7476f80561dba714c39b1c513dde13d8f769def108c77b4db3885236ca7dec3671f793f461b48fd08abf16642af4885860a22126fac5f71be93ff60748de49bef183c6fb4ffb899e059c2844ff787320a227fac30107893fb612580729fc7130c28e4fb98b2a16ba7c6c46907e23de23acc02f020e1d6277ac43b07f638da771c4c91c47154c2824e1380663e326d3c16b1c252afe04b8abe9adf09bc7714d6d899e05b42854d5b82963bd2681c1651b4d33060c984d502ca04a262bc545090610bc28e4bd5805e388a59dcc5716763f8a59ec46d1ded2cee62b8cc11a06009c7fa8fed17aa0ffc59e8b3b00863a2471283a51ada3ee421580311ab6159423683d90de214dc7718d6e99833fb45ea83ff167a2cec0178ff719823fe60218e891c4a0e947dc4ff7812e315a6cec0311b393fd662b82751ad93fce18886149fe306643734e49884239227f7c43b07cd3fb604e8c569d17009434d86eb1d153fae2348e849fd3030c00f44f589ea1072716c3cb1c5939de0998e769d9b04cc7664fe7898610bc33c4fe589aa3c2a7f1c09719813f8622c84889fbf075c0364edb89863b6a7d0c43d1f413f4e21f80909c53075471441af9fa606bc7794db5814e049a029c3c900a636d275dc42f1d753f760aa81531799397607481128c87186c32141359cba04d27edc5fd01963b627ecc5d905fa184a7ebc6d10d793f562f182ae9fa717741564fd186023f3e2fb82c49f9b0c346d24fcb818a044a7e4c0c502ed3f1e30d8dee9f8b0e9c32e4fc3860617ec10882c89f830c1c1634fbf860e17c41624fbd8bfa033435f4fbb885601fa6fdc3c907963d1a6edc30d1bb503be1d2806d00de))) (q (ReplayFast.packedGroup 6 0x126c24e8a1a922f0034009806e91070414247810d0b22431444148cf88da38ec2348d0b0b2a233a441c10d122a24240c881cf1cf601bc006812d04a60c7c48b8883132a126c4c4491791c601f44cb45db9e5e0df46f980d90b0215ec22680650b82041409b848f085a041c23b85db0da6242c4848915922a290c5208a4912a2278c51b8a1707ba07fc28c8d5c922b245c24d8515129228644ee8a1f122a287248bca39129e28fc4f08a3d0a2e24560ff86611acd2426484891709362452485c3a51215233e6828cfb0dbf0fc433d46d3812e04622edc10d0c2a16f40828e6284b3233c14c889c80cb0df40828107089a04dc216840d08161024030822f00ca440c2c5825905120e941d38535091e11dc2ed86d31272025c1c686df18d124ee13682751ac524e608c8cd30dbf150c19b46d3999a025c63145db88d20cdc2a4853d08c331bc04b8cd8866f28dc50b84a1148909660868105020e04dc216840b08123afc79c8e890c3a25c475681cf03aa3734164864b0b8602bc00f825104b20e0c19b8b03165e2cc4578903516690df6226813700e608bc1be858b05123afc7448195091e22021c6c46d08d230521bec399074a07a209bc3fb009236747ca83fb026e15fc03941379eae44347ca82370c1a0fec204804907ce436c2168105021a04dc1c685551cba40346c3839f0b761724164864b06fa09f21c6c23705120e648714137885a08dc2068409036a073c0ee8d8d0afe0a2413e8385074e0e7c195837706e214d46c385bb0b9a15b42bd896108ee04dc1c689fb13fa12cc4f5438d871a24e433383b70dc61b7c3ab86d11de611844ea438d8532254a09bc477071a0a6409b83c7141e198450443c78cbe1994505413788ee3da44ec89f3026e27c21c6c3c70bb624f449d896308c20bbc369838c8bb724e42ed86671ba6184a4b0c47712ae44444b084a71299444614c8f6913ed255e500829912ad3d5e1fd80491f2a103c888839f0afe3d5c0375111a21a3edc7ca510f85ba1744245510d9f2a08dc30683fb081201241f38ebf1d1218740ca848b0ba21caa70ec0291c3a01fa867c02f09ad3aa62108ea8a06b10841f8853d20d53a760468091001608d43b090691d591366267816b0a090c8e26c832298af3aec74e8c5682f705ec71950158b2a39a62138e689eeb10f47ba4e9f88524052092c1ef024910de21b84831d3e25e2775c5551b0d3a0e33690349cbb07841858e5c91930ab4775823e918b0bcc05b82b0820711dc05382b7118e23146dc80311cf62324065810305d640b40f6821f003e17e471648c988ee029c46388c51b723b047168e82918f16dc86748c58ba216f423a48a782862c0a19bc8a7066e2324462832f118d23261a083351191442e01982bb0441259604b809d16f5039e07280e7011924be6288c11027e308a490c96512420a34497496585220a544b2461d811e0e9404644618c3a0c5a076c46101da02ba884c5ef0c290fa6027844107d10a9e15182a7031e058c09351078b7a174415082a708ea035a882c167200d440e15282a722030194030801ea1ff0b6c16c82a505460a2412f50fd880a13ba87dc13102aa04ec58a900715fd393e26a8e4ea00f133c80350e781a20c1406b502ba1ce311a191c0a7064640aa863c151218d43b6215827921754166755850a85730ae42b5821aa04b40945b2425d803a097420e40c181820f4a339c639217619cc38887349f0b0c1482c4e1da1da1a2a20ac31f1f0a097c20a8e1ca1f310c424190530caa43de37d87250a3543d60d08ffea1e7060457a50f1814e40aa86ec4c30e02414a85bc427216d431e31f84f09ef7414c6374f41804e431a57bc1551b6636b47a04af5886219542a184830a411c8e2e4864c8d4f03a4247447f945611fc510413783fe06ba08fc483030a3dec26381370e421c8c35386f921ba047a550caf715ea0baa0d2c44303492a7e5508a9f05d51aae21a86aaa1df120c81d50ed8dda0f62873c655189940e62a290389a4704ec6914b1da1ce39fc2e485b908f51d263a4814102b2339a58dcb1b163a0baa846c46d211943ae07281aca1d314a42454fb18c8e3ec22e0c6090c1a16dc2e090b49b9b16fc6e650e78826102473f8e170a1143961858112a03711c405480d09e073c0c0964e3b88da11a4684463b8c9e18ec71d431d83220c7480d50e3874a079a7f7c04907f63fba870c2e505aa044a86fc0ad025943760038eba9c7b08cc11a82ea90ff03ec236887e9223133c0b9831f122204b43238649003202b471e8264a1b701241fd8bd49e3b3c7475050d99be63f340f5502f805e40bc06b82a705d5388e26481711c45389e31d8e26a1af120c529c5430caa294a86ac41b0a1539c62a88e70a1a7029c0b180cea1a3135479a50cf8b8611d2767c02f00de3b3c03950cd8622044a865c0d90c2a17b410f50c98dda3ac2863c14700fd43162de8614a1870a8415282189e6705b479950c188ca3b526d2cda50c2a17bc2855079854241e285fc65f035d42f615182a504cd42ee31c9040a1270fdc84950b987ee0fc45ef4de3884a36cc6f1876e978b0fc45e250ad886a42b285bc63720810306377869f018142d62b68590a16737cc4d250b1880e42be6d584ee87d701241f5501d84fe4072856c6370b2a109403b853f09863b6c787872f079e4292855c5c90c95) (q (ReplayFast.packedGroup 6 0x87445848a5917e229445a88b71166197c59d48a59ee6310244cc8a50522162c44c48bf9ee63efa19ec8cd11fa0cf445948b99172230c19e88a4912b076c7e442fd85fa089c11f451781b2145c45f88f3095a236c148858d1141145e25484df112a23fc6e986610a2e334c8018d7c91f7036447188bb11ce12cc46c82910b1a2272475c8eb11be0f3c47d4dd3912a020c4604a55858a0e6c448830514aa106c730812a94ab0c147308e4711220b141cd8db51c0a3e7a093c127043b07841e1412782620b141cd8e4711223f6c1828127043a36d409a85071ad238147e74a4b94aa13842718a4a94ab29042728a54914f0b0406180c90542374c8408417083237ec747421d9cba049e162839b1c8e22444538131043a049c09580190836099a453c2c502620e6c72388911b6a041c4538f03179a027404c8fd318012f365d58b6f02822f32781c1071e063c4c0a1809d174d3c4e5b580991fa62ff2781c159028a2d9404c8fd317ed3be64a884e512bd3bbe204840d0a69229e0988fdb0a0e0ef42668f66877b17dc32642c59c8e39d44488fdb060a0ef483c81e103aa076c2db82c5058e36d408381ef04ce348c6b488a69c8f0c1482a4d23a0c6183c2898ab9013a2a02598c399046a41e2497c3050186391a0d4c1d5035108760988f850d8d07b60f6821c914f24bc69188a71661348e0ac8141160d24be17382e3156a2a7c0a28aac8e93102c20b85048d8f1b1c497874902aa348a497c6c7125d3b7e06181129d5b368412f4e9f881e4352465c8af11960cf447448dd91b2237426f88da83530e6c0d44e8f88c618b42e94e758c160e7483c48f783aa3e220d4c8f7035139860ed8fca9cbb0c14089417782fe41fc0bb46c79cba1b1c605814518291b1e09e86c69cbb054c3a44e47858e16ec05748f79e06049a477c419003a099a44bc3ff1d9d224e27284e3106503ae0f9804d01d5224618283971c8e0ef228ac09916dd144e289851511da146447b45158a2e1454477451391262244289889692d701344b543298c4a0ca272ac09718fd391e1cb81e103aa076c7294e3b81322dd270ec09916e5378645888b509be22ba6e9c0c91fd137361f88feb1d7a3aea6dfc02308d641d26d7c107219d36662a486371d3d1d362a884c90336400c7d4874d1e4e3b526c6c48321ee3d2262ac20b18a935ae313865697a315945e84d69881e3c4a6b1c751011a012c2474d5f861a36926aecf491d4636a208fc42f023d355e2948edc9a7b42bc39a456d8b72171c2b64d3b81ca14ac0d64d25887e391c6ca43e39bee007c1f180f3091d34160c08e889a0310ec1fc8e3699ff38d48754cfb87360efa666c0a3027a02ea65ec0a3005604ec4a28f78966f0fc47a444938146124c59b4cbb9ed61346221819b034a400c2aa84d1091a14ca5e8c27717a1116e22e845b025913462e484d10b8214d2299c5310a66134c2e046418c3619047ac8dee98ab0c0c7e749d385420c0c175434f869e0cf44e949d78bba3784779432f865e0d241a089d6988331040cc4c53829e051c67f46ad88421ab21e3c667078d2f462128e1c979f109c8534af788522bda59cc42120cd2cde210906a966b029c6df48c5828e43ea2f4c5e911892cce2168f748573092415c4b2f87fe420a3b7c4210edd25860788960960705d47d545b1886a16c2578c4351f6929468198f809487106c7774a3f8c4e107251ec6011f8a024251dc3f520a506660cc8d3d013e315251cc5f71ec2425251bc54b08d210842628e491e7a36643894a1d814e36fc0814199833232f404b8c5483332ce459b8a1d17a2389474483ff121206640ca8f4d0dce075c0394a1d813a315250dc53d1f3528663838fa2942b0fd486e4a0b83460c947ff49e384963e724f0c0491b392776021819520c927562ca8ef91d91258e4f089d51976278c5e78e890302010c4b1843f14160fbc229853b13ba35ac2108f3917aa34943568d009417282c4f18bce941727844ea8cbb1c4a3a241d2818113ba35ac2108b3516663ce40ca8d250d4a340486d8e6118a635a481680291f1a050c6ab86f304da3b7a4f8c3b516750cee2ca833a92c7314c04e8bcf013e34ec4848e2512c527764ea8cbb13ba34ec21685571e9a314c1ff8e7493c7027462949e19a76277604f8c5293b303c409749d5812e314a4b8c1e503ce0c2c08a4651887e19424b1c097197525862948eaa92af09d46af4953801a3a3a49ec27b1ca924e631b9016922b3a240218fde83c7041c0b781e29213113c03248cf82aa36bc6d9488381b2033a369c2710d6d10de262853d030e10da2edc36b06fb0d6c132417d8da60e3209bcf7d043904162538495095a2942032c06506fa041c226842d081e10341258d9d2106368448b804705120e641d2839f03ce0994097827b02f901961be810d089a04dc206840900ca041444186150bb6362485a45db8b9a171c2ed48838b7616e42edcf470a5e17061d38658820b0df40828137091e0194216810708ee043422680550b820e3419b86090af6160406c8df30c2a3f1448a85bd0baa24241d281cf03aa366c11285db07e2316c6308c5f0caa255a2edca1d11b227ac1a58949143227740ff82f1119117061be8105026e123c032842d020e11dc226840d0b82233c7e283370af6160406c8df31106176a19bc337127228542598a3a9273) (ReplayFast.packedGroup 6 0xa541208263156a39ec19e4263824e0da41b38365114a060c0f6809703aa0a541208061060a041c6e582171f863a241318ae116620cf61ff806e840b085c10485fb05423b4c370820504ed07b603081ed0b0636841828133024e0d941ab825e84ef18b471641ed8b0a01820c1c0610b0a0784182811708a2049c1b2830503c204cc1ab8eac82670e641e240638d4622c46138c15026630da030c0631f0e049c1b28063110a060c06585fd00c209dc0f6907884ef049c03180cb060a0ee408941ed8b8611e20d4c89d20f1060e01881ec80c7228c093836506ce060c03182bb04ee0da40d4833d0b8e1e640f083b9048241e44528295051a226c1c2822f0bca22623cccc3b0aca30c22e3c305024e0da41ab836706ca018c13b88a3057603240c181a9067a0a84061879901b206d41e2839d0732171c09c8c2b0aca30822e3c8eb0b8e22b41e788ae8b8f22cc146859d1182197c639433d957a159455441a9824e0da41b38183067a078445180c900c6030c13b8357060a0a8408b88b5035236d42e38c1f08d2239448c811d13d1171e23488e5037224620c1c0631146032409380c304ee01841b38357060a0a844618ab50b8e30dc3cc8c27114a045c07781a91802060c4878919095a246a3cccdb521e206a40cf8413082e1e622e3c36506ce0aec1ab836903c207540838db501b219042e348c39146049c15d827700c231942b28c4491470c14451811291670a344e583cf138522c64588ce3181922c60a581391815226e14a828d070a226c1cc822f20f1226e44d88c29147228c13b812706ca0d9c1b4830503c207544588241067a16741378295051a0e141dc82a111662a741118c0e91670ee41b3836908de23a44e5813f045e41e454f906d155122c609381e100c601841ab88b10c82364c49e48b1824e078413b806300c20d9406c838d11622622451c27700c2049c1b2836706d239740f088a304823192451c3b906ce0da455e8c65183241e42378295051a0e14117889b1175226645188dc84ef22640f08305022622640f080631166032446582a1060a049c06182bb116a0d5c1b381a91b6a14ec04f809704ed22d61e282e301dd09de64c8ca3194e322413b8938916722640f08061060a17340f088b3008610fc30e84629167027c4664899824e0d9444c88a500c622cc4c78999095a26aa459c12706ca22644528063116626344c484a9132122ce0938365113222941e788b1932e12cc4cd4899914a018c093836706d2226419e807d11ba01f4451c3cf11c612cc473489980c6018409383650542190404f809d114609d45f18d47116a0ee48164063860a226403148a3969609d455a48a1813a025c4b58b84913b2dbc04c896b1801226e2f289cd09c2272a2f2c4e509c6271a2e6c5cd0142027c5b745cd986e02745dd433d94960cf211ac5cd03e608d412f406380c2049c1b2836706ae0da4182806303c207541ff8115057636d42e38641052a16341c245c7848217942e38905120612a448345e592ea25cc2548976848337842f28241134d179627284e3132d171e2e3811d115e22cc25488b08b8f2eac04e8c2689bf0a541c2c3850b8e138c26f889c870b25544af84e11145098e490808b070a19ac131438592460a444b34263924a0a444b4408b99a6025c634406380c2049c1b2836706ae0da41958305022e0f140348063070a0e6c1ce8399011617941314641927622822f2c28d052a24dc4968901113624d4498892b1266179432f859d0c81098e47884511bc2098c49048f18a2e236e61b88cd812e327a450cc6504de31122e6c1f30dc209922e3cef91141098e271824189c22672102c417003d018610281e1060a3b7c03041f5899e132c0574061840a049c1b3836900c215442168d8708be4162030c205060a0184171846280c308140f088bf024e0d9c1b48061073a15442168e6b0a150186093820503c20c1403082bf02250186093836906ce08140f088bf119a3a7c1b28357060a0a841208061059203240fa839904c507d61e682a120f239ec0fa801e80c3171c1e685cd0062018452848cd840a232e0f08ec6848339b47474205824e0d9c1b485071f0e049c1b383690a0e22141b28031040a07b612081ec840b049c1b383690a0e032c150820507723c846cd4205824e0d9c1b488bf0a0d01860188061040922fe18280cb022522e612588b59ca236723ccc04d0f31190608e8640914f229c0a1813f1839229e634813b1a191e6616f82e70f31225604b8c8e9123152429e8c6e8f3308cc0474517813e026c600446383c20f1219ec8f911ca137c4784127860a36dc0934319871e0c62162c33f0c850b063cc801e824f049c10e85f714aa22547ed864f085a1414266864c824f22944488e751c8e0b1452a833d043a24bc2318127058209f2093c8a514aa22547ed821d0a0e049c162839b1c8e39d4182811311f6145c47a84a911f9118e1628305022e295444a8fdb0a0e049c1cd8e471cea118c47d851711f90b067ed82e3040e229c02482c088c7295444a8fdb0a0e049c162839b1c8e39d4182811711f612a428b88f485830b041038fdb05c60a8445a82671c62106c23148b587363d1c353845f087a14d2452c305113317c430a433d9122391c0938a55112a39d445288b9051a3f6c448812714aa225473a8e47114a232c44c833d0952)))) (q (q (ReplayFast.packedGroup 6 0x2a40198175057611c406b459f9c4a3a2414381ac8a5b18740d644ed89da14b45d144ed89da345460f8097165e32222a6c03113c514b604e8c1e89db13b468d44fd8986109c74886370a7e3c3439a44ed89da307a27ac73d00e913b6276809d174513b627690371a3913b61f78d1d16022bfc6b787330dda3bdc04b8c89203e11b467044df81c6044a26dc0290286131479e41258066049223cc4fd09e910360dd8f2287270aec019903e86f70e9481443678bc60d1415642dd8bde3fca16cc4d30a5d0b4602e80fe854b17c47e042a38be20c1c16440f381e6223211fc5e703fe3d7c11f425f880a100c29e846909cd09061208047008a1caa120c06d00de09146cd41278a86049a110c4f908e9086e2ca84390e1106a67518b36824f0fd487c41178512099a076c1d90119008608b802101da049c1378aa6824f2aec08bc02101da09d41368b2c8043049c076802104ea0b42010c12701da09a415282a3054200842c282211e5600cc55d8a611536108c87f825f04ca2b0413f8593158e3cdc37887451cfa2adc78481168043049c0768269054a0a8c1508219043600842b085810b0615e455d8a61084643fc12f826515820fa413f8593155e2b1c21883f307aa1bc429b8745179e167c03a8e7d1566197c3308ab70aa2289a093c0ed04d200c412590c281db03b40938abb03520904168c09d1509090616d82d905a20b7474480431e723afc0c0842516162d443b28aa107fe2f520d4c12715760b6c16c82d105ba027c58d412781da049c0d48241013e10ac16c82db05a217141508b1f06ce1a3c378809d14de2cbc58880291dee01fc2328131118a40bc57743678b2a0b4416c83c508560a8c1508537067643b43178b1306f609ec2d18b108483027c59141a9824e10ac07681a916ba1654120829b013a2a3a14dc43f1c4a0ffc032845284832d7403b80ed08a215542ab8b57169e443c21a8af71eba2bec5a29005142a2a3a0d4c0ed024e0b642e58659087e17440d4853b089e11442aa8557221e3d7404e8241169a2d1c53d8b3f0caa120c7128f391346211c26d8e648483443c7ae842b00ee0b6c16c82d10b8a0a8431b824106761cbc39a87391b561a446d9829b09ce13b48268465026229dc8178af2853713142618a7f1e722c22120ca8b16aa010c5ea8af715f106a60768127054206a471290bd1b2a164c6c9800b07de160c2c68e43013a19ec53841a981da049c0d4829b1212090214dcf4d07fe090604e8a8a835309fc07682d90b96196421f859503521cf473e829b07fe0fe42688240853710fc229840d1212380c120c09d14fd06a62ca87310dd6027472f833b21da18bc0d484531c6e242453d41a987de0ffc53d8a7320fa00a4828412785b2172c32c80ed087e2b045638595024e09fc0d4824105362adc73e873d0e7e1cc437c8e5f156638dc1ff83f914c228ec557429b83363c24777800b05363d32120c5950aaa155c55b8ab31cfa373c85b41a985b2172c32c8ac7024e2b04076843f0b7a0b441e28aa3076a0904227845103522ccc30a8ab7221e195450389f7094228420d4cac7076a165421f85cb0b7a06a4559864b216e18dc39788171032261476d80a104aa2adc530841d0a463a22120cac7076a172c2de824108a610b4559864b0a9909061ff80a114c1049e07690bd081e38945308ac10b2a10fc75a8d9501222abc005829b024e060416d82d905a20b740cd818f156e2a7c263824085370a841f785830b1a390c33d8aa6848310fc229853b1ea106a621584271565045e08b8a61024f02845514117813a027c53740ed848203b416d82d90512173c2be8577024e045c21d82a50ba20a8c0248a9507ce099c04f80731b263bac56841278af215bc07681a9024e0a6c04b8aba8537060c14184390b2a16bc39e8731012e35bc55341a9813206a2120c29b0481045e08b8a64853703b414d83ff0b9e16f485a85bd05a2185214dc0ed024e0a6c16c85cb0b7a0b442c08659077e19341b34385845223221b3c1f905b60b64144836705220a4c4a381830b56250a1b3c2a305420d9c1c289bb136626d44db8339217d0e1614c89291d0624ca1b3c935053226e214dc0ed006209ec861426387e24322076c57f0b0a162c076824b0483045c11aca650353025c5304117813a026454a40ed85b60b441278f9505b608ec16c828901da0b642e58659022e060c0d48ae503db165436f41a98506025c5638abb1ade159439c89d1139e1aec333829a83072b0404b8aea824f00c48194117955e025c56e40ed954e025c56c40c98a5a0ea4078865b0b921242061c39301ba1b22030c0ed060a045c030858501da3e1c09383b903aa07b40c1836506ce0da40d48263048201f4061860b1a45030e093836501da0ee41828115018603241ab82348353049c1b4836706ca060c0768f8703da0ee40ea8385035108d611a9078870b137c1204263914241e404e8a7c83532ad40d441ed81da060c093836706d23e1c28340ed83060184093836706d20c1415081ed0772041c6e580ed0a0e098c7908e7a84c7141c2fd847b0796117476940ed83da041c23b826305420c14093835706ce07b40ea83b9020e01846e58209042e22940c180ed1f862572076c60f1bf639ec00f8df71c6603b2131c061060a07b40838dcb042e3f0c09383650772060c1b383690542) (q (ReplayFast.packedGroup 6 0xc3c7c4411b81d220b408d83af143d046e51989f701d2043c46f815d040e277c2ee82fb055e0d8c4f386bd0da20e1c18a836313ce0474489811b092e2894258852901e2221c0eb81ad0356167c71a415d946627dc074810f040e277c2ee82fb055e1b1435786bd0da202e44168b3b0c9e137414c8497129a28941da83ad02ba09f4106820301e6084c32685bb042a279c12b84790a4a12c46c38886842b047487489128427185c312831713cd081e41685f706e61dda087c0e913ee28cc195810f146a081c46f83310686279c4ef86250779081e51989f701d2043c51a832b022b13fc327410f86560bec336834b068a0ccc46f89df13ce043c4438773129a1f343d8410f854220b40ee8305018a174410a87b103f2084c1038a2d129a038c7ec810f0eb6015435c8f3105fa28bc4e2839f046d03a64fb834113be045410b899301d20d7c51a834b0666237c4f380c505861dcc4a6435f9bea1d5c46f894d06621d82074c21713260d044ef8115146628ac07483731fb60eca074c217132628cc1a089df01d21d5439389f7145619c451a85d716760d7c1b889e711be138c3214217852e27da104c3871b8d04565158887096e28ca074ca2b01d212dc44340e993ee28ac33884a9143e20b41828885019603a44a68fd9145a082410b80e3022903a62548a1f019612740748a24876712a450f40e9861e03a41d98112868328cc4fb8a2b0ce23bcc4fb8a2b14660bec1a0875d0dca19c40e583b707120e1c4e289e704a60a5c4c9434186820cb44c987d193ce094c14989c4822b127408a8a2500de01247fe47cd819a1682371c5570c9d17662528a2512c216862588a1e876727dc14c894d0526271414b89930fa21b8c2d08a2b075a0ecc2c58585146619b451a825313ce17644ef875786e631522ecca2d0bb2287c27c8db9115117662ec84b1110e07740eb88df1226047415786bd0da20c52371c7cd0dc61d5c4fb8299129a162c2c28a33145a176430947cd93ee0a4c4e28299129a0a5c4c981b50f9a1f4617d858b14651f363e6825313cd1f361c383b706560cb419989df18aa28d23dccc7b012e30423d8c20b1f1d1e6618483be8eef193478f84491e591dce129828f13891d8614789e704a627123a6c4c90a111cfe7e3815d0d5e1b5a395cce700ca309a0afc15d00ca057a0c4c11d03111c2602e8622870b07fc02e83848df30bcc7ea46e189ca339a35dc0b9016a1dea359c7b10f6a12943b946238bce07fc464436586020d941df460d8202018211bc60d046e0baa2d0c671053228cc2c5894c8ad3052c0a88c10874b01ec211907080bf00ec07d805e84230af4108426388263db2054cbb3175e04c40328b8f04c602a45d58159174e10a403b82750d662dec2b4855508d20e922b4ca6d14d62ec485b85950e5e3b6c5d6819b12d6079c0f283b90ec10e965d684fd0ac215947b18ba483e308bc1bd40a981522e94216855704da07c4844862f175e16841f7862283e302a45d78465174a3bdc3788ba5175e14dc6b78bb081532ebc0548ba704e2155c212842d00ee0e947118505175a13040f843a5975e02a45d382710aae00a4212842d00ee11941d290a90c5e2ec482087330dda259477883ef1e990e9626084c9175a07c65d884351e2e18e45d940a984f629b453580a9074a3ec40f8856922150e96054842d0aae42a48448413082e11cc31085691ec5098e04f84ec828f1334796850a827706547f8406582aa098c09d814709da02745d5806507fe2c1c58288951c4a3a241d281d7032a3b5a032c3ff112a3d340328e248c473d344b242638c4610ac0a3813b09da0274013813104c61acc5bd8557085a3d343a68bad17620fbc5d9854307f22ea42368eb109061c3c37480f70e0e43cc0f246b381022592131c623085a051c09d84ed0aae04c477a83ff1e9a38dc20990a904c6025c64a42638c5e10ac19d80970e66098c64646ab87e23ac2340c3f10c67120c2a1865508fd188e04b809d028e04ec276855719260a6c5d746219cda40621f2c60f0c1a0f922f8c5432061158e317833a88cf296452d866d14190abe05c82ae875f22a43118621089e112420e42bd857a261432f8982857b199c33189ac842326c44c3866d135d083e1cb839904cd08065fc86ab1946083c64c826f0b4218bc6d486f30d22108c108802d0d7601fc149829902620d2c1008c9b055241743f085830fb508461078c990aca328a107c2bd0422083c5fc8011002e027419e8b7c84232fe435982bd17f21aac1d78561084a00a41ea86f30d22006c108859b0fa21f3403f806902621ddc7aa80b318f10ebe35d8bf90b360a643dc42bd8d762fe400e8011159e2b4c38485d519461be43708c79043e0af42fb85fd0be2326c1d983af05321f143e487c10f8e158c31984670d02184a384c3cd07962b5456887090ba51be600e80110dc2087c15d86f88e130c8437ccc9b0766329a370c24b0d651aee5fc86ab10120ffc359c09d16f91aae1e483f119391a8e2fa84748c2b130c31b8ec48bcb3cb470b4571845616ac2b845d1818a3e7a0c4c38f1bde06242d9c6b30dad0fae32a8e7d0b6610142b7851b09020faa2e7c4c3086a3c3a25fc0f9097d172e0518dbe8b8f165435545c587fe09022e1c61b063116f661d859b84ea09b469a809d012e2efc5978ca28643166c190893c8153) (ReplayFast.packedGroup 6 0x7400b8525073a1964823862b1e12045a2d0c7a50f4619ac3d0459f883200742ed45878a5637422b4c419003a0992292c5250ad2214432f884e8ad3199433588608a4b217442f8661109903b600b841101d9147e1ab826489a30a543e744b7879a0f246c440ef81de20aa206c40d10c219a4427440d8cde198c4284345868a2174338884e86e70dcc1b08264877b125c41f43b78f8619a479387ca844317d411043ad90be198c42e4371875237121b3c009068a19b4331860110bd0d7e1ae836d04c90d16336866f10990d0e3c5866d0efd0cee20c801d20aa0efc1cb826686630b546db43158a4e122217ec60b0c3e38b214dc2ef06cd095e414882b0cbe20b2101c2030fb1085e10b87c8842b085442d42178f7a19b43e3421590b219b440941fb901220a4336882a81df01743c640098012004401081fb187e2b2404d80a1181203bc5bb41fb80420024008809f013a025c5928bc3194e03be1ff80ee83a7160c22940c789f6031c23b415388a2203a04ac5fd08f5002604a846d08d2054c0048c69183a05c417e4153813a054a04ac29b0792002485c881f012a16241d9415387920a6c85c8095001200740088153103e0ecc2c780d90b0e1f043f6821f106a07fc5e5415385360024848846d05fa05c45d0409580120a6c1e583c90aae1554244809517be424482f8bec812b0f2414d85570aaa42e41e584890012004400d809503a6075c068835f105e207c3c28057076e1f0204ac01708220f24046815318c202546654153802e104404681fb02a631a20fdc017082202341e583c9091211a4417848318de025466c4153812a334a004c46505360f2c004821502a604c40b3817302e211ec2dc81fa82a7105c10a90a90012119414d83c9084a00a485c83d30de61a4410b864702a5085e1e4829b217211940048029084a0f4c3788537042a0c54239841704ae42a20a9cb3b02a6085c03f42578c5e00847168b5b06762d7a10ac00908ca00441e5801b08ee36e423a85f50bfa095c760833106860a6c00b8411068a07540468214868b106420b840b20ba349410a434385362cec0a981fa86630a6c00b84111b46085212bc29b026205bc0b181fb883200741e48425005242e41e986f30d220d0c03f400985360f246308b77217200240fd8c691f061ba437a8f7b09a2026460441fb862a0a6c5bb8025079242e46308ac9158e119420c8417081610442ab90a908e62c0c3268c730c3e3bc437486f504ae3dea004c29b16ee00941e48c61007642e4232801d00220f2c098833102ce05c46178c1d08f601ec05180fb017617e42fe86990d3e0024377868507ae017c11d81fb043e3132198c13105362ddc01283c918c200ec85c8465079611dc23a8c69018e058c2f784211f06373461786e918de131437a84d11e7a30244bc849f093a1e2a14dc3cb07920a6c1b885570aaa12241d6847708ea31846378331019a17d4241816f03be1fbc4228b3b068a20321d6c3cb07920dc42aa84890aae0a6c1d6833118c231bc1af905e875b0f2c1e483710aaa122414d8011002e0eb40ee882f00da01ac3c283b78b1e129441c43b3906620e41d7c3cb079212dc24e87851e8e20ba1b8c40b08220dc21d6c46d08d231a40b88c1c8537102c208829b06e30ffc229435f88da11a4686429b8536004400b81dd08a201b21a1c2691d410bee212908e8537105c008801b05362cec17d90a90aae0bf418a8107019e0da46e142fb80420bec14d8b3b0022006c19888a7062a0d046818cc106862bf42e2434387960f2424481551afa35cc236905e86830194675433180220f2c00d81071f310bee00883cb002e0f241ff806f00da2f542c58f47062a1e8c3cf84970f390a6e00882fb0536114448a42fb82a60cac20b8011002e006c17d8331020e085c067806b01161e4c62a90a886630c543ce82fd08da343218ac417079611dc23d85f521510bf620b840b14450bee1e480970da6332a0a9c1530282056417e809705f50bf60ac8141082e102c00b84111b4634ac71b855707de14142328029084a09c4008801708223de404e80970de61a4403f81530282056417d8da31b2a023430e8b0f17662c3414289dc85f7105c20584110036334c6438aed192e155c3a742d98f2e1fe419f881885a3371c7eb86f880930124022848c859b0b5c6f442c59dd212f2159c98d131612744c842b18b761c8a12bcfa905b2065c6f2423f82ca064c719411f8a8a047a11bc0d320e6033a103c4211ee105762108f4e8293081c0ae814d02a2052460a421784e22cea10ac0971cdd0066096801904cd07c618781f0842702dc37c420d861237c2104c1ef04f60aca103ccef02ba30340ab8c3684071f9433687e282bb0574629856918a105766778c3282370bcc2f381ff056208fc36282cd0cfa0b4208ac39b07320242087ceb90a3d039607480e5021e28d41bb8114821f046c4ef810f146627dc3e8866d1de61d4c3688208823703941b88a3313ee0a644a687b1018a03342d0888681cb043c0748a3313ee046c51a815d13be19b42eb82fb0c2619b42eb88df05f61d543ae87270dca10344898203110e075c07288bf143e139416287d0840719b417d875d0dca10342ec891282bb28cc4fb811b146a19b42eb88df021e03a417d861313ae1d74372840d1226057414c894c82bb02c4059888703ae))) (q (ReplayFast.packedGroup 6 0x212409b8451106a20941058dfb092a2102105c58108a2209409b8835095e1e2206dc58900121984101830d01b6082c10a910910650856101830d003a00441e4813701b21fb410a81e10266162c6fd90cb0af61f743e0882f106e16ac0ff83dd1ac1085609b830d0fda1e1400e8011002e0f242c590cb0f8201c40ff805d1789082e4118137103d036e004866104060c3430183cb07920f3c411857b0b16209c3df822901b21fac14e82f103fe082c410848d1bf6355c06d87830f5a17a41ca8d9e841707fc17880090cc20f3c41185df0c321154105867f09320ab43c1832b0439082e2ad86030e5a16d42b8829d053e1f6c3f587fb06ae4152101c653012600243a981bd826e202c2c08451102206ee1e78808812700241d580930ca6198c3a983ad08a204dc2c0882b10760f3c42a40c5879212e4100878c81270eac06280930376217400481fb079206f4256883b04033ff42508844837b217400481fb09721e320ddc0c5001211441a240c58b02031209bc0110796006c16e85ef221206ec18385da818b024c430857b10b621541e683cb0b1616243e4882b079e20ec2f78dc9100a0b743c682f900ba031406c87f4818b08a41968622812b17bc09b409380120f341e4866f012a024c06281bd0f4210346c585c10b02212c2dc862b1092162c40087c306660bdc11485891046175416e878700ba188c3f88137860e03341638137059106f60628095012606f42c08451096e070c18a85c10b72185c3158ff30b1608041018785094620ba101c3cf0f12126442042018f7e207c412878310421fec41382f70452178406f860708aa0a7c1c386ca838720b442b83cf107906f61e585ef0376177423a41bb879613ec10041ab8fc20f3c3ee41618f660f3c3d740c5812a024c149858b05321eea049c0090cda0eac3d183ad0126200c31585c10e4d024e1b38009075619b420c801d0626186c19981610686024c17b82ef042e1fcc06282c304c9024e0048345053e0eac1d681ab0f6a0e2c00b841101260e9c7e285271086038418b86d5059e08943094093868a07743da83ab002e10441018093037d0586199861b053e0eac004866d068a0eb40d583670f6a0e2c17c81bd01ba0584167818b844a00241e683c90aee08541158203074e3f1428782890102062c2d98316835700241e683c90c0a181c10a88430aee149c16f865c82c3002433683670f6a0ccc1c586d51b8d032e2f381aa812b00243368011003604c41a5809501620a3c1a283ad0b0e032c067878b1d82034415f81c310060e1c0b086010f6905861e5811d0e7e137423a40cb826200241478345075a161c1d580b1069619b41e481610f6a06ec14d838b01963ff43f9820b10860a741778fd51006181c07086bd0c56374436486b10b82143c0c5828104050a6e0dd80b1069604c4008801b01ae20e415f84e510060e1c08e873e851f04c4008801b051e0b7406c80d6851f04c4008801b1105082e058834b0262004400d87f3019e0bbc7ea86bd0da2170c3da81618752075c69d409584160a6c2b380090cda11dc0b080950fe505860048345075a0eac1a5866d07960f2414e82ef1faa1af40b083431ffa210c23d86070b7217041018389051e085c2bf830f042a17b411586c882c30d2c1778fd50d8a1abc33e80090cda0d1423b84dd075a0f2c0e1816108f63c9442180df013a03fa2b3c13100120d141d6866d082e102c285883909ca305404b85e718fd0a6e105829b01b204c43a78477069600242bd858b0b02305431b863509ca1fb441b87c1106a0bbc7ea855b03fe159c36145d5906616041e788488537082c098874f08ee0f2414d889309ca050c41e857b0b12161c18a8837103e33941ee882e853704c43a7809d1732004400b8dec84170a6c06c80090cda0eac1a280950baa20e405a8343041617ec4298305879e1c8a105c305075a04c41d583cd0796372476c82c906fe082c32345d587960e8e2fe847c812b04c420b840b0796025214dc34b0262002433683ab082e102c1e583c90baa1374284850b0e9e0eb43f9829d05de178c05983431ffa210c23d86070b7217e42e0885304060e2414782170afe0c3c10a822b0bda1b2435e876305361594322861b0746200a2f6c0db01c2044c0eb87b48bab0d2c09880090cde007400883c90eaa1d5c23b86bb06221d6c2c3831508a23fcc2ea85ed0b16432c2bd84e5027e20bc41a87ed103e1f0441b81ff07ba347a3adc7f1017220ca2eac6bb08a23fcc2ea85ed0b1615ec23683c9106a1fb440f87c1106e0bbc84981ff0452015446447578cda1fcc05c847710711aee35d87ed01661e123aac4770d091d4e206881b10321984407474f882e102c1e5850b0bde11ea393c29304051c8e22881fa8c87190c73942bf879a0f2c6c782bf1b91161e20b801b025a161c09443ad875a19b43338860812b025428546e58c16187c0108e2c8d7317d41e584748d0b20f405c87f686c317dc31283610c99191e14c82168c87190c42886671099190e338866910bd04de00e80110b02162c09b431587960f2418a4613811a0a222f3c0170822180404642018bde11d20dfc1bf010608022eec009082e102c00883cb00361e94285866d0f460b7406c85ef0bb7033c23d45d98bea0f2c23d45d18aaa37421afc419003a0d7a2e2c3691b61045e19880090832) (q (ReplayFast.packedGroup 6 0x174255880a80bb160440883cb0bde162423e858b101202c43de805d0235036e04980c300fa02e42c088110bbe01c440d857b1026105c205850302e6059c16e85891b1e1dfc2c588090ff20bcc3de8339070902e603880930186206c03e8315101a02e409b880b03ba036a05cc0c3012601f409b880b00e2206c18a880d082e102c00880170822006c3cb850b09ca037406c81d70fd2035c04680b881bb202c06dc4990efd030e03e8071082e102c008801b061a030c09b81df03c203b428580d101b6037c86280dc81bf102c09b84170a1601c406c883d0f4e1fdc27280b9817203ba06ec3b90656077c00d813703c20764076830d0c12005c18a80f505d6089477680df01b2037206fc1370efa1ff424c87fe81bb006c00880d1082e04a406e87a90ef61e543f6811d016a1b8206ec29f0036004406880e10d7603bc27287850f5e20bc17980dd0df20e3c06f40ef9caa3052070c29f0f3a1e443b8879f071e0bcc06e821301bf181c6cf40db83be006c00881e101a2105c0ec81290d8e376c3d340c380fa02de20584110b12114a03ec071012601f440d8eed001202dc335809300fa203c038881b0792030c06481d7101a12943bf40c3812601f400480b70cd6203c0da80b303ba1dfc0048093018612e40fd40c3801219ac0a940b38036105c09780930f561fe430d879705b20c6408e86d50dae1b04357815f09ba139440580b30efe08043f4847705ea02c47ea40b3871e0a7c0388093103603740c5834680fb002405b866b0832007400b841100fa02cc06185250f420e740e8808d11de0a24132836b0661030e03881df01be1e9a059c071082e006c05981d903be04a43d380c51b1d02ce0048eed0a4901f600480b70cd601c409880db072e01f429280c3018a394a03ec1d901c2094c0f081310022006c07f80cf03b203b40da80df0fae1e3c3fb807d01662fd43db87d70f1e0d4c17f80dd01dd03fe1cb8301040503be3c787f701661be436280990cfa03fa070c1310036105c0948419003a09841cb83590f32363c3e582910fcd036e00480b70cd601c406d8801100e037e2aa904681b7006c0988417025a002405b866b083200741e58411079215a4133839906ca036c29280c3208e07947a3853281b70cfc09880b7036a01c400883cb003607640f080cf01b6038408e85c301be1b5436b877b0d821abc2e082f51faa057c2dc86bb09ba11f2070c1e103b2411c29386b281bf0cfc30d80dd0312143c82340db867e1fdc3db878f01660e3c16840c3879207540648787094a20fa041c11d01062fdc0328c76816f01c40498419003a205442f839d016e0c041b2851f077d02de3f98093102a01c442f80b706560ce46ee88030f8e18ac2e082910fc502de049881500e2217c3f980c30bc6102c20880b701b61e2c17986f9055a02cc3d1859f1bba1f1c0ff81d310a5036e4268093102a01c442f839d036a105c205801b061607540ed83bf0f6a04a43d1850909c60314401838f023a1cac058873e818b106400e80c4816f024c40a807110be0e7420c801d0d7a1b4405b878b061607540ed83bf0f6a1e8c2e18803018b18ac1ac85c104c102de038885f079202dc06e80df0f6a032442140b78d8a19f4049881500e2217c3f980c3109a0e7406282f3036a0f2407f80b1016e02cc24f88390f46210c23b8de502e60b5c1df40c580ae01643e3858d1051030e0ec81df03c21ed43d1878b06a20bcc0598fd50d7a1b442e185d1100501c604980090ca6036c29280710cbe205406287f3018606d40ec81e103be1ed43c587a301ba0bcc05983511faa1b1433e80ff00b2114441440c38012197c30c80c3072e1fcc2f1801d0022006c1e183c506560d641ad830906161f4c3d187c704321e2c06780ef03fa02cc33f8ced181e1da40a782750c89030e004865f0fe618643018419082e007400d880307220f0c2b4836b0f4604b406187c7061204cc13340c3859a0ce42f1829d07920bc410587e3044e030c1e2839b0f6a0c6408e86d509da1b0416781b7055e03843c588391ffa210a061c29d05a60c2c3c580b31faa1af406182050d91082e1788339053a0e6425b813310b20c2c114878b01663f5435e86d10d920c64102c0df0f6a210c0d6c529035903be1768309055a07f43e340c581b6024c00480710cbe205432985250832007418080c50266099c180839706ae0f02062c3010012197c0da81d903c2077c3da878b0f460374062820b1005031630c83cb07920cfc0c4850f0a32122442140718012036c329852508a2085c41d809310320314180800901b6194c010852504ae0f3c42a85fb042a3ca423187a50bf620ec1808011002e006c3c680d1016a1afc7e18dcb06ae1f24038820501de29a210bc6530012036c0108093103203142fe82150a4a114412b82010f1a3ef43d283010832105c0088017077e0d941ab87d500da18b403e805914c638b210ac419082e0b8c1cb827684170e5c101c357077d08061e5873a818b036c42e80090ca6080c41d82010b1a031412b420181b600243298525040211443e48591096e0a443f24201840620ec06d885d0012194c29280110796006c1e485830bf2095c23d847509f6080406742038012036c329852508a2095c06d84ad10b9036e2c4858101b62154101830d10560f3c884883a81b71604004866101b6) (ReplayFast.packedGroup 6 0x4400b806b0b02204405a801d0036140403e880b0fd2087c06a8b9283770024030805d03760a4c2c586431e4e1f7c33887e283bf0a643e541d585321f0205ac0b50011072e14c87c6816b02d4030805d083200740ea864303963c9c13041d58b16017405a81bb0396018426887bc83970ddc32741bb85260a641db87ba822f09cc2de40c98c220322068c20b076637ec25483bc816b018400480b5101e0344064858b05321f0a068c05d0bd6072a05ac00900c206ec0f581c700ba004400d80b5022e03440ef85eb03aa190a0efc66900c2024c010805d01920bf410087a7107a1a140ef42018832102c1e683cb08220a8415282fd0ba6356403187a6816b01840dd81eb038e017435c877f0f2e004400d80d11016138405a8cf083bf138467841bb80c201740dd85f50bd6002432181cb03aa202c254881483ab19c4793820283970184321805d101e3c9c0e541bb80ba00246f980c980c20174372864281271824305864280c3106400e820f0192024c030805d082e006c0ea83c3077e076418081df025206ec3ce85570d8d075603081d51066080441e83bf061a002433288388403057c02e41d583aa024c1df81df8022006c73c41d58bb201720ddc5f500220f2c00d81bb09f2033c23e41d180ba05de1e58220822f1ae402e409383aa017400481df06de018404985f50bd620cc41c8665107a3c9c6ee87dd05221f02049c05d001200840ef806105fa024c08b8833107a19947e68838822f0f2c280847c812701741b7817680c3017404983691baa018408b817782e2193a08bc09300ba0da41e1406180ba024c6ea84650022006c06880610c1a0b842e24093822e119402e80930e920d7c3274093840201741b7801b01260c2c0ed8e2907820e5c0bb409380ba0dbc1e181d1040211b42088017011a024c11d801100d6083404e809917e908365bc809716c50806008801b08ca03540ed81d580ba0dbc1e1411780ba032437183c28127024c184833b01930d7c02e409380ba0f341e580930f96182c30f80c90f8600842e985eb09521f1a049c00901261f0c064c45100e21f1c25687be80e3160422880710f89024e33287c70b021f142c48071879e1efa02ec07100ba024c10087c905221f9482381170aaa032208bc20100ba01c43e482910fca024c14a87d50b82105c2058411109e114c2c4885d022e0dac2848db903a9045e04981170785082e1d9820b096212ac426420b8f0e07543c54205812e2d9a101c2930fc5072e14987de838f072c0e381c9101d072e3bf81cb0f0d01c62c680930612102c02e807110c237c41ce8fa10cb9024e049805d1031080602e807110c107f620d8df883f70fc481c40ff84f203fa077c15701dd075625483ae83a7109c30a41bb8616118a075c28501d506e61a4834e8187009c061409581f202520c5c30b11ed06262168e7082bf0e746e2405d8c5e01720a9c4211d1904de08490688267009c79f412f884e345a060c02b018104762108f3c8237441448840ff804e427a07ac027210d03be2138f4281db109c70040df88463bfa06ec40f1485036e21488ce819b04e451b40cb884e431a062c3f710fd030e13c90a08173109c72d40b7a00a407a059c4230b450256015904a80bb025402e83c30172106400e837d001202cc05b809500ba02e42928df106020f0c06283808173025400480b3016e14941ce805d082e102c008801b1f660d946f883c30b4214241858359019e04b403140b788a202cc04a805d00e2002420b83cb08220f2405b8309041a0b341e2885f04ae0e6c8008491018502de059809500ba02e406587c70f7e37c418580b68197032c06482910fb5032e065830b1be1032e0658419003a0f0c06487e305161f4c1ac826681970a4406484b90ef103266f882d50bce3fda05cc0b3012a0174038800910be095c06487e7017204ca064c07105221f2a061c4a1108d02e618584b90f1d02de25c87748167025402e8071061a02dc09b858108a237c40e1409580e2024c1e683cb103602543f480b30b0215ec070881110261dfc17980b9079e202c2f78dc90b161fe43de833904521c2205cc09301ba02ce04983cb079202cc05c8489101902e60048093102a19ac4078451094207ea059c09300122054335880f00e2206c293880d01721fe4059877f0126129440a40b9812601c4776881a8167024c038881b00122054335880f0a4e203429580b3018e0332059c31301261eac40a80c90f2d02560388093103600241e683cb01b22054335880f012a1e5c05c8dc901862034065852b0f5602cc0db877f0402033624b880a8197024c038881b00ba036440a80090cd6203c04a8587019a032c3d540cd87960f340388093103602e46e480d9102a0024335880f012a1e5c0c080c9837202ca061c3cb079a01c4049881b0172372406c8815001219ac40780950f2e0f2429380c91b0e1eac05981b70efd02e604980d9102a0024335880f0bfa17ec4058305102102560048723012602e404a880a81730f2c06684fb0745025604984ad102901f62c08589012a03b4408405d8126105c20581b500fa030c05c880f01c2036c28480d900b9036e04980c300fa160440880db012a037a076c1bb1015036e049807d018602e440780e1036a1fa406d805c81c3160440882dd01bf202c1e780dd8b12202202ec7e90efe))))) (q (q (q (ReplayFast.packedGroup 6 0xffc2ab8b331dea02fc6308c5b0caa150c14189c11f8a28aa05fc3ff0aae008471b8d9304c62ccc77a842d017e092c0188d9d1fda38bc6d08257008e011486580e902e614147908241061a0c740f3890b1b8103a658e905b02ce073c0ed821f0b5215842b5821908da00ac19b83d70a0211ec37485c90dea195c7a480e918dd02fe2ab8263166638dc2168345017e05cc28284651fc20d1c24182f31442150c63940bf868a2c740b380bf182e0bcc60c40bf805a11b41a38b3705e61bdc0cc8c2b0d3602fa1a3c2f918d50d16623902b189a120c2a1847e868705c402ec18908e20172042c09916cd01d621c86950e7a021403a81810ca63862197c3710a5d065e2a8842d087a13247d4852f032e3794246832f06830ac476a433f88ee285a155c3ed156102fe15580be86772fdc0f781b0867311dc520429189aa0a4219ac46909790a460b48290864b02645fc416389aa06aa09bc0fb197903260c780c91d6e058c19284131d39002e046800b026d0cce2b78af08283369c5b240a9828202a215cc1ef064209ec15c831a865f05cc771432d8bea24fa162c0fb1476120c16243299bee276424543238afa157a130c65515e107de0fb826085730ae42e943199eee106c79a429185760a4218bc3f11bcd05ee26a817a815f0b9c05742ef806240b4035427184e209d40cc42d988b2140a05dc0bb167107660aa86371b6603d43468405215d046e08382ef00263a6206ec27b02e6133c836831f05b23ddc08d859903b2037218ac64f0646192a186c3bb07720baa184c69d017712d405d430780623a6a182c04307fa0fb4830425184a2007a04ace771d860252180c0011b990bf623482068363369c267803302d62cd40d842f98b2a004217bc42f0e0228ea0d4c1a90d550bd62108469166e0fc475242f387e2357212fc03d00f210bc1f88b3700c23af412f42f19dba358a100c47308e20802177c10704390b3e17782cf18350bbe0328c67027e30b2176cd6b0cae18a40d542e386ba0cc216cc16521bd0b460b2812a859f342c0a18ce8858f0fb43af42279fba089a0eac54b03a9080e213820281ab109c06a405d89920172068c19b01a1054e03d8152853f109414f42158852085202fc3f500bd0b0e1ae8328858310d41f5405f8046017a10dc07904350afe21484da83bb077403942b7935225fc33189a681d303a415b83c71f2d0ade5158a290cbe289a157c025005600a45b142ad914e0d0461742a591ae235432f88d28543079467d81ea80fb0ea403e429f8052403a14ec467078e295c3318a08853717d480941b9853624340dc89db066a279214dc3ab065e2432148c0a70066287406b428f8a5a0232070c42101c108ae017822a81c31dbc38c80e0851709b41388ca8850300cc15d816f02023d4a0b0c171020e00c426780a71f222cd415b816084ef10a426281430a19040e01881070eb2058c26b81910205099e7c18ea31475047e1f8811e84af03cc247423b831e0322119c6e71d9d06f618f817e815f0b9416a8047015e06f2115c0a7003d08a6234811c844f2e540ac8b988443050c054421d857605bc7aa42199816061c60b40b98272131405c421788be12220eac46b097d02fe051813d017d06c60ea81b082af1cc438a863f1cd2055c87e421582b2389a109c31f1c9d083e13f90268417132422181aa840718fc70a4147876227c2004c009028d0806004862083ff00242f241df801211e20eac0091d2507460048e3c81e7002407941cb8012137a0e3c0092201038e00480e2838b00241f14125801204920e1c0091bf906fe0048f2c837b002411941bb80123bea0d5c0090839007e004801e82ef050c2764161a05a382a070c46f09d103560ac874a81a306040d08e9509d903260b18db4816b17f418182c88127024c05a8a090936281205ac4b30942280a049c9f313de12744f6408389f613e41c1407d801239ac51f865a80e3009c032807e80c3130c740405d801210b421e8551083a390470380dc803b00a46cb401b85e2188a00bc4232081004677b8dbb0165002603e80b50012162c070829900e1002604980b5001203240bb80110386199c06a88388023024c064801100ba01f406884ff00420f3400e83cb002e006c3058d911e4e179c17e85871f6217dc6c780d700c21eb43ed82c101061fea030c07d0bce01747938d91012605dc06880b500c206ac0b08557037d05de05a8021001201742f9858505fa0a643e386670f95034604980c9016a034441c80d50b0a072a068c093019202d4004866702ee03440e1417781260324010807d00ba187c6c88f270bce0bf47928ddf02ee375a0d5c093035505de0bb881f092e20820bbc093016a01f40308161095a15540df87dc81c3024c0ea80b481ab20a41e7885281a301742f9858500420bf40ef80b580fa1144030880900fa06f440a805d095a02d2064c45100f902d60bb880a8127074403ec00900c206ec02e802100fa190c40a82fd0bea034203ec05d0bd601f406a80610376032440a8093101e02d402e841708160f3400e8011079614143cb82dd038a07ac0108fb101b2162c2c087e9043e1ef440881ff1a5d035603081bb0192205405a805d0022005c00d832b0c9a18942c580e10f7a071c035877f00ae01f43cb8f1103d62d9c0a084ec80fb01840dd805d0b161ef4070877f00ae) (q (ReplayFast.packedGroup 6 0x4ac13c820903960c82095c4690506078426e809b00460cac08b817f029222ec457825302560a2661d86b71a8104ae141829b202a1304397809702561a4c84c8c3482f700c414181ef01023e547f781c502f609e410481cb060d05ee195811702fe052445788bb04a63edc0d1817a84f3025c61941e1813602040678099004610e403c81e109da131404b8c3b16ce054c619824b1c25078621c80790632025c61d8b67154a2a8c6198153098630e4505824b112d00e633c803883ab10847738e48835f438414482e105a6044a0b1c43d02c5061e2138ec880bb05d402e414d829a09e40aec6391b2d055e87080728183052c07c802b0a96108423483f102ae057406086ef0c6e18fc38681af03a902fe21e81ba80731ba47bc4023812e008c05f8e1c8047025c18b80bf036a0204011803918d60ffc2a68fed18ba041c1508c18817f025c05f831708d2108c2ca8039087201e418e84c30a7a3b6c78786e90c6e3e0c5bb40bf884616540da8081004600e403c8031062e137423483ff0a9a092c7f68e2f1b42041c35390cb08ee0cdc29d81e1017e173c31b809705e502fe26e847708d2025c05f818712910c861ff8fec862f06d4040830d812e057a14dc427202a18fc69e4039836a020401c40bb805602ea042c43d01090986140876c81930a9c06440dda20a037212fc42f1fc5086e210825e837f151c821415788420c5a030c42f00c1054e21390488073025c01c412782860a7a01cc0cf01e606fc01c855501322dcc5308421087a0fe41f28283087201e42b981271fca09845b2856b098a41243b58b6b0ade0c847724127813211a4210828308720abc5b180bb16ca064c26a909b0a6a2dac329815709e902ee2ca8469084210e403c84c502a604fc05181270cf21a8438980ba807310e403c80e900721084234809916da086c35583d116c615847f2826196ca13147b18b6b20922dca10dc43d0aaa0a0c21c80790dd21a4c37a8f5b07c206042408531098241345b941bf850603cc26e80310aaa10f412583ff1fda368471784532196041c484838d08ee26f44e384b3139105060df864a824f109c10d40cf812e008c61880f308d20be461d40238046025c07980cf024e11a404c8140824f03cc141889108d200b417c8c6b09860bd462e8fef1f2a12042b7826118e5033e1418439188e130c29e809916d240ac0678fef061a3e52067c0cf1b1a310a011c023024e025c079846901322da40a0c2f916e5049e1ff8097087a1554229890904c60a0c079846902820be463985491382271c09390db08ed05066268c490a9218dc4e389cd053605020e7c1cf11c50c7604c8b70861b120419942f398c23074150c4210351097624186fb0e1a286a10fc4f1080213aa024c55702e210b4017810707fe370c036901b04c6357c024888083ff435c5d04023812e008a0edc2791f7503ce079851702bd03ce0af81db01e607fa0d8c4cf0362097468c41b983722cea079c54d013630142118595036a2ffc21880f31806151424181fb20760cec5fa40f3849600c42a8843d099210b40f781bb035607f4079848d1bca16ec76a81890c9a0dd41bb8e2a843318bc86041db82be076c0ffc09b01422d820edc15f01362fec1ff8c0518120be46b79037076a153c25687350e222ccc33a86551805065e2a8874c82bf008c6008c3702be065c86d8514832f319428a83f913c201120afc0231802057c62c851518ca065c2ca8c37020e3fb436f8c44832f0ffc28a415f8046300428a802307fe3164600828302be092c6ce838d08ee011c1f889bd12923fdc0c3c29913d5057e63280458b2a31141c680108047008c02240858aa206240ff874c808b30ec0228bf9010a165414184391f2a15bc2d7873d0e6202cc0af4045808a0fc461a404598762fe402280850b2a19ec0afc54d1861011602285950cf630c41258bf9050630d40af8b331b3a3fb461c80470d4e120c4df894b1fee0a644f6415f87fe01161928b668047008c022815f16c20fd46808bfe82bf3bd41f88bfe808b008c0228d0101d30fdc1f88b6c808b3bd41f785570042364c71b8b33017e057c067824b006236747f68e2f1b42011c02281070d4e432c074810502e60cdc790830d03ce0dec6e0415f9dea049c2ca83ef0aae098c216815f02e61414232801082bf0fbc0af8171020e01cc12682a082bf049c1f882f908da304a093c3f118b903a608280f7163a059c1f88c13005630940748c4e819f0fc462140bf87e2316a03ac4231e6d008e05f8023019e2d846028075180600940b88557085a34045ff8a3b0dee1bac77884650a0a13040938c0880eb05c403a40cf804602fc04c80ce82830cbc29840cf82e234045b6807516e23d2437e869705063d6c0c08187028101d668084c902be065a011c0bf1a0201d40ed8bf517fe008c07d846d019e300c51d86f70dd63bc460240cf97ea11b468084c9019e223c0cb8c0502be3bc4098894483b7026403acd0116c22d8c14182af08da076c6808b6d007a10f45b98ef10dd601d20afc55721520dc40af81e6827b01ec263859508460bda074c0a3027a03a466641db96c62db45b88b7308da3d24157909681d33b0c3a140cf8aa613240b38f91032625c205fc3ff0aae3bd4599826301d202fc0b8802f020e370c8548fed12a63f4406740e997fe300c3198c08817f) (ReplayFast.packedGroup 6 0xf9c1ac801300a200941ab863704be0d2c2348f830a92098437886ef040e09a429b8dab098a429410f83910ac204c47068e510346088a12fc0070756130c012834f06b61654213803f08d23e0c29e86e9040e41dc827863f072220741be831908ed06de1fb8359028b153401f410394ae114451840f3885e43ba020c56b0c9228e2003c4dd000d00fe186800706b611a417c834e800f03cc1ad400188d214f4261842104f20ef41f88483060200141e9810300020ee475d8c570df606dc3868334800b120c21783f108d214f426184210dd21bbc37a87070e1a36ac75d83df04be146c25d833509ce0014003803f00820e5430c85d705fe3f9c38186cf0aba16d2081c26706b20fc4234853d0602120c21784c3084213741e98eaf005a0eec186810302de0e440a2837c820709cc1aa8daf02060604186851d005a3c04390430189860c0408e4185813e0e6a044c42b04ea06143b24019a00e133c18f8fa71c7e00640448188879f11c42398e3e8007000c659428b80060a2a1e6c00315950f2e0018acc8793000c57343c780062b8a1e0c00315c90efe0018ae8877b000c54b43bb80062fd21dcc00317f10ede0018c968767000c5c443b180062e2a1d7c003198d0eb60018ca28757000c60043a98006321a1d1c00319050e860018c80873b000c63b439b800631e21ccc00319910e5e0018cbe8723000c5fb438f800632521c5c00316f50e260018c8c870f000c6454385800632421bec00317f90dde0018bfe86eb000c63e437180062e0a1b7c00317090dae0018b8086d3000c533436780062dfa1b2c00315b50d7e0018b7c86bb000c653435b8006301a1acc00316c10d5e0018c0886ab000c54c43538006324a1a8c00319090d3e0018c048697000c60143498006335a1a3c00319bd0d160018ca48677000c6684339800632da19bc00319350cce0018cc4865f000c650432d80062e1a192c00319a90c860018c9c863b000c66543178006336a186c00317f50c1e0018cb0860b000c64c42f7800632d217ac00319550bce0018cdc85a7000c5c642b5800632ba150c00315a50a260018ace8507000c56b427980062a4a139c0031529083e014842500fe066e04f859a827704ec43889a10962265209dc13b10de12944cd413b8932125c4394105820a0aca097ca0510f612c44fc409784e6054404b86db0db21c6c39a812e808b01142e68003008a2e1409d8bd7009e3dac79d8be11756131c0018435008a2e1475a827f17c616541fc83e90ade16bc3a087251f46150c5f3413b800601145f18b85087e066c01b8f0917c204ec08c8be68337000c21883db008a2f8c5c2909302761bdc39e8ebb1eca2f84240819b2006083c394413b800601145f181ed178e108c13c8b850d121cc43758ec90d5615845cc8b6f00ee00a47dd86ff09823adc7b18bcc82331c8439e8af51e0a080a022c119008a04ea120c451144904ee74483ff16922d2c05b8d0918ca027c6a38ebf032a0c1423b846d1af2123c4b78d708233000c66780458006011409d8c01193e000c13a8ae115be0ffc1418cad006236742a68321041209040098cc301ee31fc08c83f1202232f465c8d03191d0a0e00182f903da046486d8cc282770ffc597813b162a2c5c69880b7211a0be209dcb2f1c4a3a241ff89091e9a075c010807302762d040f68b28808b027c010800307fe300455a8b2f016e011213cc27516dd08de11b81aa84c3005c6dd8ef084bb3a1c290423783fa14bc10ec4d30c4e06aa10dcb75179e2dda101c5951cf907de2b2876e82c338fc0fb85d28207058408141e3804e0554759413787ee04da0ecd0151bfe080a0e5c9410b95032e0658dff202906a626382f682ef03ec1fa825d1475035606a81da82b709fc163405f8d06017a04dc14f02ed02662108dea812f0ec431f8354807b2ecc31c8ba6804738fc0c44003812e026c0118ac318e2108c04c8c670352056c62f83f1000631b421e8555039600f20d4c0231c75056e6338c7121b63e5460d81a90a9a15e463a8c4b0a9215940ad41a9a1b615542a681d88133008c04d809916ea06a40248c1a8353008c63881e318be02645ba809b085a108c0d48c6d07fe3e82104c1070641072e2348c71020e0c8463a8c4b0c6e1524016826f039500f60118c6707e200f4219809b183600ac35586e90dde1bd434f897909023d1461682cf0925000e1f8803d0846008c55f8002840b0ffc59941e38046026c77a8e3a83c3088c13041d998ce31c46368c7518360e346258b3d0e32074a0e5c5650b4e101410340038352000a0d7c5bb215503566d680d482b702c4235833880f318dc71c406184ea0762001c4690846026c0da807909860bd410d8dcd00c210dc59b8483000618fc31e863102b6165c37b84570d5e1c120b7c107006605bc14082bb043a441c06982370026231c2fa82ef07720e840f1419782de0ad204dc0230136025c61e4189899e06aa0bdc27504e62daa082c105066d05268518264825710b40c4832d032d033e2a884c91c363ea205dc0f901fa2d8a040cc5b03a63182011c08101360c3404d8081019e078426e8099004610e403c8283040a04ac276817900c6131423b8469117606bc183814904f209ec457859b0b7a02ec6064149822e054c144412b8046078404d8081019e0264102803103de137423b846902f6))) (q (ReplayFast.packedGroup 6 0x119417c842100160da411a800106ce01dc01482751efe053c11089d506d606ec05385610502340c0f0400b886a06dc2ca846505f2002c5b480b90376054409c8b6b017f0c645b240b994c606dc210846501922d94804871303a62dda005c43f026206dc0a78221037608ec79d818f054e0134025809100160e7c46382ea8133130c21a8595085601dc0148099209e42c434886e900fe16741ec409780f613147739020810b02fc00081a514c2064c00e8085087a025c21685510992060c599823716ca0fbc1fc848d03ba108c765805d16c5025e0c980bf16ea007404285cd01ea152c04b8b65034613140ec8b6b02fe2ddc05f8b750326007404280b90e3614dc10d90b70ac209bc7b18b6882ff05e408880bb10c9025e05f8001003a1b74109809702fd068e05f801d010a2ddc0c98427000210f45b2807b01721314389904d16da0fe40d64097817e00040c9801d010a3e2c87a8b6b0626025a0c9c01d05fe02120c1c42d041610f40d082731c9d05be0648b9e823701fc3468dab1fd503d6000801d010a052c07a8b6281ff10fc0d540f5826204e47078b64819f03e40d1407d97d210fc1fc8bdb05e22fc403e90d717dd02fe00e809f0109007665d801d00023f942aa80bf019e03fc17983a308de137423b854911c6059431d8198819f00747f280bf1976033c2138351068e11bc03040cf805209d405f85951efe155426a843d032614d47f280bf19763bb4067823f01ea1ee200ec0bf197600741a9842704460e2c234838f076e000417c8061070e08241ce401d9976000404e8cbb003a00040b78275017e050c21484c5005211a47dd829f04ee2f4434683f10a9236ac277863f0236436c169411b86e20ce408d82f482df32ec00e816f07ee0ecc86d83f1075d05be65d80bf003a00040a184dd08d2000414f827104da0274183816f0765007665d8001197600741d180bf08de060c15f854905e5060e65d801d017e0e8c04e83b3005611bc1f883af0a9a0bcc183854904da09da09bc4b5026d007605f8cbb03060d441d480010b2a18dc0a182750039060e05f8cbb00020516015846b014604fc13a8277053e3eec25a868b026f1a740f140ff817e32ec0a1815506a63f941d140cf96763bb416840bf866a03fc0a28021019e03fc2aa842d087a132411b80bf068604ac2168555099205cc0ee8131085632ec014821904ea19647dd82e10d1e123429b8ef5026e0fdc2b182fa826f0b4c85d836a819f1554216843d099208dc05f8cbb07820d0c1d1812b02ce05cc236835303ba04dc1d98ef5019d051665d814481ff10f421684c90356164c2aa823719760d1c18b8183068603fc00040cf891a033c170865881ff32ec1a880ff072e05cc09543359976088c16ec0450675088e65d822285b30cec000809d0089086621e8b3307f2033a0eec2b105b1062e218815f804a0fcc75341298bd6192a05bc53d0451024e63780931b0611845ac80b71a1e2d5c0948d7507f63fe4637803104ea359c2b28de31afa3bd404f8d4e825311845978d6703da361205bc46116b22d5c7338bed07fe02da049c09d17d9022e21d843d01161a9c2238072811710ec21f843d08c2104c20481b50252077429d82190116057c2238073122e043408383a905e609d42ca842b02660edc7a581670316369414c809283bb10fc18e8447087e10f4230848308920fc45104129887e0c7421e84610906104c16e8959088a01cc48b81dd020e075c44f83a90252019400042dd887e0c7421e846109060ffc039894b094e12cc4a782dd12b504662118118861b027c00042ff813e2dca15bc09f16c906b602787511eba187407881ac84f3027c5b841ff972e07fc5cf425d887e38da0fec3f9046e37941a0848c82331bfc08c41cb813e06ee5e08085177a10d41af8bbf0376072c75a87511eba09fc0c08481178619542a1825d0405072e5dc83f1010a2ef42418bc106be10fc17881bb178619542a1847f147a28920ddc085177a2d9c1fc8bb909062f041af843f05e2072c5dd842d17860bb42288a52810b2f045b381cb17760d7c21f8bbf085a06ec59983ef0416164c2a884c90052166c33d82fb176a18bc6cb858d026207f40428e13025509ce12d8090800b00147c641cb977e2f0c1398278834f19640d381ca84f32ef42cd84c3086a10ac03b86371e2d09ce215859506be166c07a8b9104e6383c87a8f8b02620c4c70f8bb684e7166c2ca8e5f0e6a36ac6cc84ec84bf3ae428d42198a7a0862111c09d0001086621f843d0a921182103c2b7130a19a44d841f980aa04420eacf1b0cb6072e1d38090836f01145f241a388da21e20a2c1b502bd030617c82b480a3072c03a403f88461cc4375801704320f4a003c07b098a0752000c14506b2001c1d5805106ee00041a583f108d200fc1ff83570a9203041dc855504120cfa060c00707560d5c2a4834f028a0d6401f824b00a20ddc234835b03f2030406583bb1c260df20a2c007075601441bb800106960fc41ad834f007600941d2839101420ee42aa843d06b601441bb8431000e0eac1a784271fca3d141dd848108de3a9a028c05109020fe40db814506b2097c1a58357000e0eac7c186ef1b560094234834f084e152403c870f0982131407e80fb07220ee478583ba80a30fe40db843b06b6001c1d5834f084e00fc13983551fde) (q (ReplayFast.packedGroup 6 0x2d940b28558804f00640db803d004e01f413a80290856021403f868d1b56025c7f58bc8812f009c2348bd080fb008c01e8019036e009c03e809720f6072a04bc097176205145cf409788d2021404c8b9b028a2eb203ec0231c2616147b1403d803201f40db402797de00645f18027039602145f4843509862a1c5448a830192088401e8feb000a14f43898a1917b500f6014808517d20fbc01cc4c3016d009e00c8be3010a2fa421a80b9173a11bc013808517d2130c5438a831fd6001429e871317b6025c08e40238032008c022808500722dcc5318b7116d61654261843502f640540a980ed0e6a01ec0dd8dab16ca03bc0648b6280730064011804500ee09c40148039007a3eec03ec14f0442056405c80f5037500f621080850d1e1a1c29b904f202a258a01cc02904e200640118045084202145f4819902b2046a011cbef003202140db8beb17a62dd42618159005214f406a4019887e021400c80230aae097432883ef007200a42128271007a2fac5e980a900fe1a2c3768d0117ba0bc45f984831d62150c4768171173d00f600c80230ca200e42128029085a10fc042803d17d206645d780a900fe1a1c83b859301fe13340ea808517d2155c5f88d0117b6085c86b403d8ca200e4212842d087e02142ca8d0105e20bb401e8963012602a40ae403d8b2a01dc2ab842d001610d478c813102e2365c0ff8133007900e60428b7316e22dac5b2807b098e00e431c8b76804700640dd80230a76051c03e809f16e62dd45bb8b6b084605ec32a867280fb02145b88be912c62fac04980290b2a0532011c1bb003202140118279085a002c281862f037601f415b84d9013e2d8c0dd800b022203e42a2846d111101f60dd807b098e027c01ccb7316ea108c0bd906e804706ec00c84cf056e008c01c81cb16d6047c5b6403987f2098a011c08504f1006601c85570376008c216800b010a00646b682b700fa01c413c407d810a01f45f540198072155c0dd8e590072155c0dd808504f2192401c84ff0aae06ec011842d00e20adc79980ad0032298c1f68a7914d2022621281fa8073008c216843f001600e404480090a0e35a4282862f0c92062426580bb01be03a40dd8071056d03a612e80210b060c8c2e940df885a10fc0058d6903122fbc5cf8bb116ea10b421f800b1ad2062403284250a0a132c283808504ea027c3b281bb0302375c0f28d870a2502ee157808516e22fa45cd806504ea365c2ca8bea811302140b981bb04f205b40b981bb056e008c038807d97de2dd40448b9e80e306ec0e58b7316c6108c2e34039804610b4005808514c62a245468a8114d201dc2158595086a09d478c813302da29b2011c42d087e002c0428175001200e42ab907d1ad2141401080230c1e182c54683ed14f22a0486b8a908047132c324888b06e622ac0848101004500e6005908b010a06ec15b807b05fe072c5b88b77098e151c01c807120462da45ba843501bd01c6027843f010a33fc04640239cc6008c1b18160807302145b88b6d085e108c241903b0b2a2dd2011c4cb1116398c718400b8072008c0058465085a00a4212807d04ea02ec7bc829f0de6027c09886910376155c074843f04ba01c40108119151a2e7c1008583064504667bc86e9084a01dc130904d0c5e130417d40e98016008c232807d04ea02ec04f81bb0aae3de43748425005210b401c8085065a0ec42ca8261210a18bc07440bb87e200e203ec039010a2fa421783b3087e008c2128029001610b4232848307e23a9c01b80bb0376155c12e807d011901c6011800b00e23d0432881ba8073008c0e5811917b62f742ca808517b210d4011842b06e201dc00584650ca209745d483ef098e00e208cc0bb03760fe47c9800a81d33fec1c540bb813e008e005842d16ea000421f808516e2008c5b68fe1090603a45bb82ed0caa014e12090d68047008c3858b75010a2dc421a8b730b2a2984000842320ee2d941fc83e91eba15bc22c848b1f720b5c172815a8047000400580230376097402983f916d9014e0428b710002002c3288b65098e01ec5ba8001087e02145b88b7302322dda011cb75010a2dc421a800b085a2dcc2ca8001087e298453185450846014c5b681fb09062d8c81d847308e2008c5b2405388ca2dcc5ba82f916d2108c0428b710a8a10d42ca8001001602ec238805307f23d72029c033010a2dc45308a63000212046fb848b2076014c16b902481772dcc21186e90d32002c2168001087e29842328085055e2d8c05d8ecd07a62d941f784cf03120fa47ae857508b2122c19482d704b60b1a07ac23b01920c7c53a40b9836e053c0dd8221026202e411380bf9e76063c0098fac801706dc23280850842002c5f78beb16ea00a413a809f037602fc03f868d1b563a1205fc3b1151a2dd40db815502de0882005c1b700162dcc1d98a8908ee03d4042800b17d210d40db84c316e600a45438a8307661084232853d1d0a0014114871317b6025e1f78a18801711dc005859508ca0be40db808502a22dc45b484c3086a0a6c5b58097037600040db808516e2298c210846501922d9403d8f06812f02145b884350842150404b80be82a3002c2ca8465036e021401482750132365c31b8bec801706dc042847700162dc41968a8101eb053c11080c9037502e600081550419002e21a81b70986) (ReplayFast.packedGroup 6 0x69c29c40399c9a0002013c01d08d230da011d03d0001000e00e84ed040a002c59983f90046009c61d8aa3186a045c2118c3300ba000c6068131014611b414a8e8b00bd009e00e859a80472ccc1fc83ef040a002c04e8001040a002c012842d088613242a8801d187a30ec61a803f00761bdc7b28481046d005e00081a5166615442168443099207f2001c0010aa210b422184c9025608da000c0170006008c02480270046005c0008003005e00e47ca857f1f3900e62128077007214ec224809f085a000c1a283ad06ba0c84197843103da165432a8483060a097c0d884c709d900e61ff809f068a0d741908681065d009e0118205002f008c00b802680330fec00540178002027c00b80390032011c01e801d04ea019c03082f5056a0d94141800480c311a40018107005e13742b28ef717a21bc40988159015a14dc88380a71b5e1d648698e910322063446389d31c16065c59d403d800602c4182832100d211a43698bd1007a0cda023c00321b60c1423482f9068900e604f801704ea00e404e800b0a9a11a404e800b09ba000c190806907e21b4c14f83370522026a01cc0190412000a00bc09f00060f1c1e483ad003a0c9400283af21b60062001c0230006005c013c05505b9000e001801d0002011c18680030072000400e846f004e0d7201cc001000600740c240038002006401c800300c20e841a883a9215a0e8a01cc00300c20e841a880770842005c0be8f790dd2413c1d1400380c2005c23b817d00720fc41ff815508420194261853d1d0a2bdc070871b0e2609a4136828d0ac21d1438388b907fe000c17a82c105ed01961f883330a9a021201cc3ff02aa00a401c900b052a09b44a4824b0569018600b82d8808f027c1d640278852027c030839a802f0c34023807d0002019400b839b084a0cbc1a28595026613b400c8345065e10941ae846d05f20c14013873d0dd61aac2a68320804f030c101901d066d005e03e855700320ffc77a801706a20d241cc834708da120c1f8854314423f8450b401787fe155c131842d08a63bd4212802900fa1654013862f1bae005c6cb873302621bb473f90d908ca3f84778808b07421aac199408b9dea0ffc2ab83f1012e0c72013c557085a0bec854817307e2009a032c07d075a027418b8557064a002c77a83ff075e1a041794047800201f413a82710b3609b41df83a3060e0374032827504da0c1c0f7827102e60c9414b828d00323bd40188047075e095c24188bd1fee234203ec205004501c62a182c480d30a241508321000a0cba033c07d008e0ffc1228070808f02640458f95008e019c1f783f106ea11b46ce8399075e0be417a406783e6155c00e82df05ca02dc0d9806703ca07a40b9833080cf02dc2ab842d00d205cc12280a90062019c14582631b260bec13e8f1c8153011c19e40698132022c02380b9017601a411c80af0aae0b7c16a82db05ce0b9405481d0815f0b7c04c80af008e415a05dc557008e0b9471b806f1cfe3a5c0e340b985ca007416f81b30aae079c03382631b2642a4161826506da0cc205bc09901163e54172801d091e155c216804705aa059c78a8ffb0bea11ec22e845b003e00c405b81c700ce08e41298f330516442415940b78aae0b8c0f540998aae007402382df05ca05c4083876703ca08b411581b280fb022c7ca804705be0b6c17382e500aa026403e801d17aa041c3b383ef05de08b411582dd005211a40568039053e09b415a407d8132022c7ca80470642236c7c686f30d22083c056807d045502660458f95008e0b7c16d82e705ca05f404c90e107360c8446d82ef02aa0fc405b8304813305f423b808b1f2a011c1728055003a123c1ff8d9d05ba02641d08333056a05541f880b784da0a7a04cc3ff013101f6116807c815b026c0a1801d070a0f341e58005071102a621681f50a09022e11883ff01161374054807107fe011c5ea84768153022c023823107fe00042ba82e500fa00745ea848f1b3a11a4042809992de255c04c4085810a0d2204cc46912de2bdc1ba408b8116015411882dd07fe15d42bd807100020ffc02382e5003a38dc2ab848f1b3a39fc0b9828b04fa0412045c05504620b7402383ff000215d416f82e508ca37942bd807d003a012471b85570cba01cc6ce80f701160e641a48351068e0fc424184250be1022e00e808b010a025e2a1865514a628ac2508a58810b0304192407d87fe01c616f82db05ce0b941198156807b007404d90d10735009e19c837501860c72011c00100330274005c01900020ecc13a8085065a0b4c011836b00160dbc26186370a7e405c06d838b041a0c641b3856508d213f2005c42d0032008c1b583b3000209d403b842b010a0cb400583b10b2a10d40138f1902ea05b40b980710715009e00c80010aae072a011c01907660b4c01185950761008e00c8085065a00041d9842b0c7209d42d287351b5608541b7842d0e721a4403b800b004600a40ed814d026206ec2ab8f188047021400c832d086a0ec200cc00b0032008c0138a6314c22dbc01e813100fa2d8c04b8b6916e611a417c8b74812f07bc13d8e13057600cc124824301a6038c18d407d807a04c400c802716de008c0a5813f037602fc5b2403d804e2dcc00c808516e2008c5ba8595086a02145b88b6f0a7a2dcc213800b08d23c1c03d88310f36)))) (q (q (ReplayFast.packedGroup 6 0x214634405f98be3404633405398ba3404632405188460142027c053009e340408c8c2680a7316408b8c2480a3165432a843500f6131c366810f0e8a060406482028077000462d804f1a0204646318c6b1852024c2628637004a0fdc2a482fc80030f6c00080af18da10bc01d83db018210b4092855705da16342c18c75024631c42a180710906108c4ac8c1b02be02ec232800880030fcc0128021018200042168125022e155c2c6858300a231ac55c8c29084640dc62380531c961ba437780630d3e130407f805f182e0f3c004405f81f6028c66680bd12c60aa47d7405388ca11b40048c1680a3030421682ed07b6014c639813d185d0006218803b00a2099c55a8c6508461654241809702be309c000838c80a3318c63583f3206e311c7c183a50de230a429b90150206258a019cc3b000e30e40288c35015230f40288c3507e640dc61885950846001c61c842f007610b4241809702be13b4232846d181a00cc72b8d1902d6029c1b080d680a70304091805280a330ec0038c39187a10d42ca83f9022615bc0288c3101661cbc38585ad0caa30fa028cc3d07f2044c0808c3b0b2a001c61c843503de12042118c3907ee07140198c0d03f2017c03a80c50f0240c43748f6f0cf214444334007813a007461e80cb09da0fdc0038aa5004230ec0668051206e0e946068c31186a00cc1fc810101d615cc08e40cd803a000c61b40cb8256001a026c04d01c6037a057cc6718da099c62f4069813a053a031c6f5147630a4636807b209900f6085815500d500162ff8a5f000a03f201bc0c1098a033409c81811dfa010c0464027804e02840a64027807e05341fc8062804700640804017899e10b407f80c10086023406980db0222023c247848b003216ec2e4814f0226196c135827d05960f0c326857b04b602ba003c007002e010c01c4017800e01a4003801d002e00e401180dd064e00dc20f803d0902028461e8c35004e062a00bc137000f005c0038161185a319c01f8043005e070c068808d0302007461e8ac501950586003801d014230f2003c01d000e01140508c36800f00740038c3b0142001c01f80d1008600bc04681c303022af461580cb82b20fbc0664007807e007409a801d01a2001c61984ed098a11a414d40078b2a032c5568aab1846001c26284311dfa313c00c81588197152c23480ca829f00c40a7814d00dd023e0608043011d0576021802f04a2023a0adc45102b3010c017808d011e055e03781f10015015622880e4806b015401a406d80aa093a005c06d001501be037800a80d701ac005407380e6002a086c10d0015042e085800a82ab091c0054153849a002a0a8c2450015053e125800a829b0ffc0054107820e002a017c02f001500c6018800a8087010c005414787e20c0203ecb3300f9050e213904e80f3109c03c4013814e004a099c13305d902de30480b68187030c0a1406d808601b2037c04300dd01ae021806a81fb03f45a1414581fa2c9a08ec485090e0472052cc3b04de30c2009c013014a046a099c21d0265037606e8162808319540774009806605c40049089072601043264091869a3f14048407187e611b403840dd81ba0344034825b012101f6060804f022201f4216812501ee0404822814301e2122c7558f330562395a072c1011bee3cca04cc0e5213a0262064c27f012100060648000828706b4000413783060002099c1a7000104ae109800081ff03fc000412584ba0002091c2f10001047e1558000823b0ae4000411b851e000208ac1150001046679d800081d703ac00041178ca20002073c0e70001044e1f48000822318740004109824a0002082c4150001040e83d800082033d7400040fd87da000207cc19f000103de7a6800081eb3e8c00040ef8b620002076ce63000103a639b8000811f023c000404d809a0002071c2850001021e043800081c30a1c000404380860002048c09100010236046800081bf365400040dd8342000206dc18f000103560ca800081a7067400040d188860002061c4410001030621f8000809f013c00040bf90d6016c43b40bb9c4208f46258c4700a63132032c42b00c902e6134812304d5018e04e8062816f0c441bd40b1800201341178d94815f08440dc40ad853a02b433586650ce2284a056c0ad0cd219bc52e40ad941e198450840ab86fe3fd41c040078272001a054c267186d0266081866713e9025e03d81a881170b5c76840858002165402784410caa150c2d8407d8ea20002034ce4f0001019e000819d015501962148d4680c730dc61c8c3502ee3032029c65507ea120c029404b8002012c0ce808c80c3000461d85bd013a1d1c682800a8093423404f838c807f01241c6800100ca069400e803f02f2018c024847700c2044c872830f04b101960008065003a00fc0bc80630092017c0058e890a5211dc1c688e10946114446c40658002069400e803f02f2018c024806700ca017c0058e89030211dc1c688e3039212d42768c0d0d4a30da033c11321ca0c3c23b838d04b1019600e803f02f2018c024806188ee0e34431405f81fa03ec6064049813e000400e809d001638447448029211a13b4024805f0b3609dc2a48cf880bf00040c080d10d5a1a9405181370d5101762cd874719ed012600e8047808a352201fc001003a393c0de86dc807b000426a81a10886) (q (ReplayFast.packedGroup 6 0x13c0ac844b00a3095407f404f800616dc2df864a80930084060814d02b2382407b4013802e0304009802b02b9005e00b80c100820242011c02b00d5005e001804f00460124001847700a228044fd8665002e27f2028c00308ee01443348671149a005e6f9858b002d01465248667148a162c14c8950809f000c23b80410ab2012402780511492198c52340518cd219bc527404f940227fc33089fa8093000c0244041800600fa013c003015a008e01f85588037030400d4017800600ac01380728017000c06080050056002c00e8009061601cc035802f004d002e001800500560304010800b0c16005c01f800d801a11340ac401781820242005c003000a005c0278003002e261c00588b7000a030400c808d0072010409a89a90a52268c0288299124e114401184a11325014610880d90705002e0018017000a00ac0608019011a0084028803f008226a429489a300160844304815a801700ac017805310ea002c035858f094a26ba029cdf3018e26bc24b899e80a3000c0028017009f01042ac89a88083261c3388299135e162c49340178006000406080170037007418580090056053403940198056010a00bc0170b1a162c15e801b0cce0064011c003089e16142c589910162008406081410b6e17dc14989670046010c0ac808d007e018c2ac402380b221cc0f8830f011a3cac036401b802e16342c5898312f6008406083f709721284021808f10da25f4046860f03e1006633486670b16269200bc01708a2006433486670b12269200cc01910da247402b814c803300644bf86650cc2260c6f989848033198c33486672166269a00bc0170032198c3338299124637cc49240198006030400b8653123a25ec02d804300de02340178031007e00644c186651b7a075c2ac4019800603044bd805b0086023404780e70ca6008405b82a3044a25b400c897f0cc2081c094864f0ada0cac00d89808033075c866401780e6005c02b8299017d005e4348059123d00360608132800700cc0028003085a053407b40078b360292001c5510182010c003811b059a023408890eb002e048c0278003085a04cc047853b08a201cc2c5800d04aa03fc0ef84f309ee02641da82a5025e0704250887c801b010c06081110aa2023400390eb009e005c08d808b059a11440058031085a01cc2c582e90082048c0018133011e0034108826b003202d40414019803209d40058031076a09bc0678c0e80330ed404f80cf183100360ef84f909fe376412d837904d604ea003c04f085a0304047818904aa096c2288d190182012c2678043022202342168133000e053c00640178aa20064011807d0186015400b404f8006023c2a8842d018214ec027818904b6346402880190046039400b405181260144722842303f6027c60e40519aee34440448c72809f024c02180c1011a046c17480f1004601040288403009e34442ca8d12809f07ec0274051809e01442118d2d012a3442028c1fb01e633aa027cd27012a341a020c021018200460a6815880070304021808d0302154429d80030126354c6aa84230b2a10d400884ed023601ec26380f1080e008c3928ee11a8900460018d531aaa1654047842d0182062412d8d1919f211b4008814f1a6d000e02180c1022202342168133011e053c0a6804f0b26106c12a825b000634640338007001b010427f812d001a01bc00581531f110106020826b07860842020c16d0155001e2c590cd00e5000e0608043011a06042a880210a7613b408d80c305d2001c0ac8003098e0104028400398720fc4001404f885a05340608043011a06042a880210a7603fc0c484c109da046c174815900a2013c61c8cf31a96109413a874680a3354461e842300b9013e06080430caa03bc201859500c233d2003cd411a7e01446a14003809e001c02180390005013e0028d4b000a353481b80691a6500ee0a78033800a00ae0508025813a00ca00ec1150789002608a8fa4800b0004092804f0299000600481b5003a03040028c65000231ac021853d011a04640c08c2b0d5a017c60c40058012001404e80451afd0016004801d0042030404e8043011e023406a8005029a018c0128072800b00145a94025821a03b2004c1b5004a00240a74025807606d40158053001200ec23480710086023c13f81190986053401282ad00f21c6c3a28203059d01c60608043011a00ec29e84690042051c0a2814d004a11dc031807303ae073a031c15302a203a2029c03b005611a477b86ef1b563fac02982f9036a0024167805f829a0092015c469003a00ac2b2826f1dee1bc429b8e910125014e0da81190012010a015c01d0056348408c8c47013a010a015c469003a03040278043011a06040298cfd005604fc74a86ad0d4a028c18486a880a7007459580210182056462383ef04ea049a027c1b5001100ee0da803b0002027401dc14d004a00ec0a780c1008602340c08119008a108c00e8d651af634a4137876518cd00ee0228d0a804b00bc083800a80130274000c033000e0094000803b07ee0024261853d05fa013c638863718e9013e000803b00123e0c3778dab0dd21c1c29e84c308d210d402783f901e9013e0408c5c80130fdc01280c1009e131c029842300be40dc2ca90770dd23bc403a83d508ca15840318c591886304c21681250aae163400440639a02) (ReplayFast.packedGroup 4 0x1401080070c82027c007803707de0fc408f8156801f30ac1378c20801b000c005803b04d600240028179007e0014060800d00320232006c00b04d20304048800d00760014045801d07060a8c0134009809a002c134800d00760014060826b020a0c7c09580e1012202ac0b4800904ca106c0078d390119003e001800b007609ac18f8269009a041407080c1025602440068005015605a40048265010e048400f8035029a15646c94009801600ec006800501820054007808d0012004400e830b00450046005800d0076001405c82a300210026025800901720c0c4e985b70591004600680ad08a200ac037400d8076000c008800b04d200143178021018209ac0d7804f014a1904006854f08d2004c6258017043e1c6c38b871f0dda06fc7c18c47029a056401f4017800604c40a58139181e308418a8f35063e17dc20d814880270ed4026800b0042030401680a104de010c0468181002604c40a58139183230ac01780a721ce03e2009c4690842153c10f871b0e2e1c7438f86ed0d6a19dc1e984b903990046002819b0017000c000800a801b000c351400b8036002c00b80130056008406080110c160032008c0110182010c0468049015a148c028401180420304304801080a3023c227805080930304021808d0092148c04780210182))) (q (ReplayFast.packedGroup 3 0x1c6a9401f800e000c6c0401d800e33e200dc0071aa900660038c4c802f001c592401581820232009c007159100260108008801b001c04f8ac88003000c000800d006600fc008c003000e31a45648c1d0182010c046808f0042024c7548d5b0e2e0fbc3768157006231340fb8c72801b027c000c003000200940a680071aa6000c0058065001a053c007c0071a6d003600580290b3601dc0218021018215940068de3001e061c397873902861a4403f809b00722c640ac8cf2801f00840608b2102b233da006c003008d002e0038c3e801300bc021803d0211001e004800d006600bc00180c100860234047800b0076) (q (ReplayFast.packedGroup 2 0x9401980030032004c00440078066001a001c033000a008c00a802f0006002c003c0410021000e0198015005e001c0198003003d001e002809f0036007423782f9000d0056012801500660014010800d801a005a011c033029900560118014804b00cc04740238066010a010c02102ad000e0018044800f) (ReplayFast.packedGroup 1 0x128033000a0004001800d0011000e0038003000a027c0074007800a0044003800a8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22421 : (runProg 6 (evenMask 217) (s22421,get4 s22421 0) p22421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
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
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h44 h70 h85 h88 h98 h104 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,Z5724,Z909,Z909⟩,⟨(R u37 Z1875 37),(R Z6895 u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z300,Z5013,Z300,Z300⟩,⟨(R u24 Z1154 24),Z6012,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,Z7048,Z2170,Z2170⟩,Z3341⟩,⟨⟨Z592,Z5194,Z592,Z592⟩,⟨(R u91 Z1421 91),Z6236,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z7243,Z2374,Z2374⟩,Z3663⟩,⟨⟨Z724,Z5458,Z724,Z724⟩,⟨Z1551,Z6737,Z1551,Z1551⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z7842 u119 119) u128 128),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z4081⟩⟩,⟨⟨⟨Z35,Z4560,Z35,Z35⟩,⟨Z934,Z5761,Z934,Z934⟩,⟨(R u37 (R u34 Z1910 34) 37),(R Z6918 u70 70),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z5081,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6040 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2231 44),Z7077,(R u44 Z2231 44),(R u44 Z2231 44)⟩,Z3420⟩,⟨⟨Z645,Z5320,Z645,Z645⟩,⟨(R u85 Z1482 85),(R Z6344 u119 119),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2407,Z7315,Z2407,Z2407⟩,Z3752⟩,⟨⟨Z765,Z5485,Z765,Z765⟩,⟨(R u91 Z1591 91),(R Z6763 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2775 u56 56),Z4164⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4628,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,Z5796,Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R Z6948 u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3180⟩,⟨⟨Z485,Z5112,Z485,Z485⟩,⟨Z1353,(R (R Z6094 u70 70) u119 119),Z1353,Z1353⟩,⟨Z2276,(R Z7127 u128 128),Z2276,Z2276⟩,Z3566⟩,⟨⟨Z679,Z5366,Z679,Z679⟩,⟨Z1511,Z6580,Z1511,Z1511⟩,⟨Z2439,(R Z7458 u118 118),Z2439,Z2439⟩,Z3822⟩,⟨⟨(R u8 Z788 8),Z5544,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1655 u128 128),(R Z6791 u119 119),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2936 121),Z4280⟩⟩,⟨⟨⟨Z175,Z4732,Z175,Z175⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5954 u70 70),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R (R Z7008 u70 70) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3267⟩,⟨⟨(R u27 Z531 27),Z5157,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z6148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,Z7173,Z2342,Z2342⟩,Z3615⟩,⟨⟨Z697,Z5402,Z697,Z697⟩,⟨Z1533,(R Z6713 u70 70),Z1533,Z1533⟩,⟨Z2541,(R Z7537 u119 119),Z2541,Z2541⟩,Z3868⟩,⟨⟨Z822,Z5617,Z822,Z822⟩,⟨(R Z1787 u33 33),Z6869,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u57 Z2952 57),Z4400⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4516,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z918,Z5735,Z918,Z918⟩,⟨(R u101 Z1889 101),(R (R Z6900 u70 70) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z346,Z5022,Z346,Z346⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z6020 u118 118),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R Z2217 u108 108),Z7053,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3373⟩,⟨⟨Z603,Z5268,Z603,Z603⟩,⟨(R u91 Z1425 91),Z6274,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,(R Z7280 u118 118),Z2379,Z2379⟩,Z3670⟩,⟨⟨Z747,Z5464,Z747,Z747⟩,⟨(R u27 Z1558 27),(R Z6745 u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u120 (R u116 Z2690 116) 120),Z4100⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4580,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u27 Z945 27),Z5772,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1914 37),(R Z6927 u70 70),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z5090,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z6048 u70 70),Z1307,Z1307⟩,⟨(R u44 Z2235 44),Z7084,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3445⟩,⟨⟨(R Z666 u69 69),Z5327,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1496,Z6380,Z1496,Z1496⟩,⟨Z2415,(R Z7386 u119 119),Z2415,Z2415⟩,Z3763⟩,⟨⟨Z771,Z5493,Z771,Z771⟩,⟨(R u91 Z1598 91),Z6770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2779 u56 56),Z4204⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4652,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),Z5801,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z6956 u70 70) u118 118),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,Z3203⟩,⟨⟨Z499,Z5127,Z499,Z499⟩,⟨Z1357,(R (R Z6100 u70 70) u128 128),Z1357,Z1357⟩,⟨(R u101 Z2304 101),(R Z7143 u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3572⟩,⟨⟨Z683,Z5373,Z683,Z683⟩,⟨Z1515,(R Z6662 u118 118),Z1515,Z1515⟩,⟨(R u44 Z2447 44),(R Z7477 u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3833⟩,⟨⟨(R u8 Z795 8),Z5556,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6801,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2940 121),Z4308⟩⟩,⟨⟨⟨Z187,Z4937,Z187,Z187⟩,⟨Z1095,Z5964,Z1095,Z1095⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z7026 u70 70) u128 128),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z3274⟩,⟨⟨(R u91 Z548 91),Z5163,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z6160 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2351,(R Z7186 u119 119),Z2351,Z2351⟩,Z3632⟩,⟨⟨Z703,Z5429,Z703,Z703⟩,⟨Z1539,(R Z6717 u70 70),Z1539,Z1539⟩,⟨(R u116 Z2571 116),Z7700,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3879⟩,⟨⟨(R Z828 u72 72),Z5674,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1814,(R Z6875 u118 118),Z1814,Z1814⟩,(R u57 Z2956 57),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4532,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5751,Z924,Z924⟩,⟨(R u101 Z1894 101),(R Z6906 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3052⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5065,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z6028 u128 128),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2222,Z7063,Z2222,Z2222⟩,Z3380⟩,⟨⟨(R Z613 u108 108),Z5274,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1430 91),Z6294,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2386,(R (R Z7291 u118 118) u128 128),Z2386,Z2386⟩,Z3729⟩,⟨⟨Z753,Z5470,Z753,Z753⟩,⟨(R u27 Z1566 27),Z6749,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2697 116),Z4124⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4593,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),Z5786,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),(R Z6932 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3166⟩,⟨⟨Z459,Z5095,Z459,Z459⟩,⟨Z1331,(R Z6068 u70 70),Z1331,Z1331⟩,⟨(R u44 Z2239 44),(R Z7092 u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3460⟩,⟨⟨Z671,Z5334,Z671,Z671⟩,⟨Z1503,Z6512,Z1503,Z1503⟩,⟨Z2430,Z7405,Z2430,Z2430⟩,Z3811⟩,⟨⟨Z775,Z5508,Z775,Z775⟩,⟨(R u24 Z1620 24),(R Z6777 u119 119),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R Z2830 u56 56),Z4224⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),Z5820,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6986 u70 70),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z507,Z5140,Z507,Z507⟩,⟨(R u91 Z1378 91),Z6110,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z7161 u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3589⟩,⟨⟨Z687,Z5383,Z687,Z687⟩,⟨Z1519,(R Z6678 u118 118),Z1519,Z1519⟩,⟨(R u104 Z2463 104),(R (R Z7486 u118 118) u119 119),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3854⟩,⟨⟨Z806,Z5576,Z806,Z806⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z6836 u118 118),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u121 Z2944 121),Z4332⟩⟩,⟨⟨⟨Z191,Z4958,Z191,Z191⟩,⟨(R u24 Z1109 24),Z5974,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2150,(R (R (R Z7034 u70 70) u118 118) u119 119),Z2150,Z2150⟩,Z3283⟩,⟨⟨(R u91 Z557 91),Z5172,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z6192,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2355,Z7196,Z2355,Z2355⟩,Z3639⟩,⟨⟨Z710,Z5443,Z710,Z710⟩,⟨Z1543,(R Z6726 u70 70),Z1543,Z1543⟩,⟨(R Z2616 u52 52),(R Z7784 u118 118),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z4052⟩,⟨⟨(R u65 Z866 65),Z5711,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R (R Z6882 u118 118) u128 128),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,(R u121 Z2976 121),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z5755,Z930,Z930⟩,⟨(R u101 Z1899 101),(R (R Z6914 u70 70) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5073,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z6032 u70 70),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u44 Z2227 44),Z7068,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3412⟩,⟨⟨(R Z617 u108 108),Z5279,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1470,Z6332,Z1470,Z1470⟩,⟨Z2401,Z7301,Z2401,Z2401⟩,Z3746⟩,⟨⟨Z758,Z5475,Z758,Z758⟩,⟨(R u91 Z1584 91),Z6758,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 (R u85 Z2745 85) 101),Z4152⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4612,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z5790,Z985,Z985⟩,⟨(R u37 Z1974 37),(R Z6941 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3173⟩,⟨⟨Z478,Z5103,Z478,Z478⟩,⟨Z1348,(R Z6084 u70 70),Z1348,Z1348⟩,⟨(R u44 Z2243 44),Z7122,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3512⟩,⟨⟨Z675,Z5341,Z675,Z675⟩,⟨Z1507,(R Z6524 u118 118),Z1507,Z1507⟩,⟨Z2434,Z7438,Z2434,Z2434⟩,Z3817⟩,⟨⟨(R u8 Z779 8),Z5540,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1635,Z6784,Z1635,Z1635⟩,(R u121 Z2931 121),Z4256⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4700,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u85 Z1079 85),Z5851,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2093 121),(R Z7003 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z511,Z5148,Z511,Z511⟩,⟨(R u91 Z1383 91),Z6114,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R Z7166 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3602⟩,⟨⟨Z691,Z5390,Z691,Z691⟩,⟨Z1528,(R Z6688 u128 128),Z1528,Z1528⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7519 u118 118),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3861⟩,⟨⟨Z813,Z5598,Z813,Z813⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6851,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u57 Z2948 57),Z4380⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5003,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1115,Z5996,Z1115,Z1115⟩,⟨(R Z2166 u108 108),Z7038,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3317⟩,⟨⟨(R u44 Z578 44),Z5181,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1400 27),(R Z6226 u119 119),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R Z7201 u128 128),Z2367,Z2367⟩,Z3645⟩,⟨⟨(R Z719 u70 70),Z5452,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1547,Z6731,Z1547,Z1547⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z7834 u118 118),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z4068⟩,⟨⟨Z883,Z5717,Z883,Z883⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6886 u70 70),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u121 Z2980 121),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4504,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5725,Z910,Z910⟩,⟨(R u37 Z1876 37),(R Z6896 u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u8 Z308 8),Z5014,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 Z1158 24),(R Z6017 u118 118),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2175 44),(R Z7050 u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3352⟩,⟨⟨Z593,Z5213,Z593,Z593⟩,⟨(R u91 Z1422 91),Z6252,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,(R Z7247 u128 128),Z2376,Z2376⟩,Z3665⟩,⟨⟨Z726,Z5461,Z726,Z726⟩,⟨Z1552,Z6739,Z1552,Z1552⟩,⟨(R u120 (R u116 Z2685 116) 120),(R (R Z7847 u118 118) u128 128),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5765,Z935,Z935⟩,⟨(R u37 (R u34 Z1911 34) 37),(R Z6921 u70 70),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z411 1),Z5086,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6042 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2232 44),(R Z7079 u118 118),(R u44 Z2232 44),(R u44 Z2232 44)⟩,Z3437⟩,⟨⟨Z647,Z5324,Z647,Z647⟩,⟨Z1483,(R Z6346 u128 128),Z1483,Z1483⟩,⟨Z2412,Z7347,Z2412,Z2412⟩,Z3753⟩,⟨⟨Z766,Z5487,Z766,Z766⟩,⟨(R u91 Z1592 91),Z6764,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2776 u56 56),Z4180⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4640,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1019 116),Z5797,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1999 101),(R Z6950 u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3181⟩,⟨⟨Z488,Z5113,Z488,Z488⟩,⟨Z1354,(R (R Z6095 u70 70) u119 119),Z1354,Z1354⟩,⟨(R u37 Z2278 37),Z7139,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3568⟩,⟨⟨Z680,Z5368,Z680,Z680⟩,⟨Z1512,(R Z6592 u118 118),Z1512,Z1512⟩,⟨(R u44 Z2441 44),(R Z7459 u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3823⟩,⟨⟨Z789,Z5549,Z789,Z789⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6792 u128 128),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u121 Z2937 121),Z4288⟩⟩,⟨⟨⟨Z176,Z4912,Z176,Z176⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5956 u70 70),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2112,(R Z7022 u70 70),Z2112,Z2112⟩,Z3268⟩,⟨⟨(R u91 Z541 91),Z5158,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R Z6157 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z7177,Z2345,Z2345⟩,Z3616⟩,⟨⟨Z698,Z5415,Z698,Z698⟩,⟨Z1535,(R Z6714 u70 70),Z1535,Z1535⟩,⟨(R u34 Z2547 34),(R Z7554 u118 118),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3873⟩,⟨⟨(R Z824 u72 72),Z5618,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1811,(R Z6871 u118 118),Z1811,Z1811⟩,(R u57 Z2953 57),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4520,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z5736,Z920,Z920⟩,⟨(R u101 Z1890 101),(R Z6901 u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5029,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u24 Z1202 24),(R Z6022 u119 119),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2219 u108 108),Z7054,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3375⟩,⟨⟨Z605,Z5269,Z605,Z605⟩,⟨(R u91 Z1426 91),(R Z6282 u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,(R Z7281 u119 119),Z2380,Z2380⟩,Z3697⟩,⟨⟨Z749,Z5465,Z749,Z749⟩,⟨(R u27 Z1559 27),(R Z6746 u119 119),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 (R u116 Z2691 116) 120),Z4112⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4584,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z954 27),Z5773,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1915 37),(R (R Z6929 u70 70) u118 118),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z5091,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1324,(R Z6058 u70 70),Z1324,Z1324⟩,⟨(R u44 Z2236 44),Z7086,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3446⟩,⟨⟨(R Z668 u69 69),Z5328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,Z6384,Z1500,Z1500⟩,⟨Z2418,(R Z7387 u128 128),Z2418,Z2418⟩,Z3780⟩,⟨⟨Z772,Z5496,Z772,Z772⟩,⟨Z1606,Z6773,Z1606,Z1606⟩,Z2824,Z4212⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1031 116),Z5805,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 Z2048 104),(R (R Z6957 u70 70) u119 119),(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z501,Z5129,Z501,Z501⟩,⟨Z1358,Z6105,Z1358,Z1358⟩,⟨(R u101 Z2307 101),(R Z7144 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3574⟩,⟨⟨Z684,Z5374,Z684,Z684⟩,⟨Z1516,(R Z6664 u118 118),Z1516,Z1516⟩,⟨(R u44 Z2448 44),(R Z7480 u118 118),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3835⟩,⟨⟨(R u8 Z797 8),Z5557,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6805 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2941 121),Z4312⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4941,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1106 24),Z5966,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2130 44),(R (R Z7028 u70 70) u118 118),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z3276⟩,⟨⟨(R u91 Z550 91),Z5164,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z6162 u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2352,(R Z7187 u128 128),Z2352,Z2352⟩,Z3633⟩,⟨⟨Z704,Z5431,Z704,Z704⟩,⟨Z1540,(R Z6720 u70 70),Z1540,Z1540⟩,⟨(R u116 Z2582 116),Z7718,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3881⟩,⟨⟨(R Z829 u72 72),Z5708,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1815,(R Z6876 u119 119),Z1815,Z1815⟩,(R u121 Z2973 121),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5752,Z926,Z926⟩,⟨(R u101 Z1895 101),(R Z6908 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z352 u69 69),Z5066,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z6029 u70 70),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u44 Z2224 44),(R Z7065 u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3382⟩,⟨⟨(R Z614 u108 108),Z5276,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,Z6306,Z1447,Z1447⟩,⟨Z2388,(R (R Z7292 u119 119) u128 128),Z2388,Z2388⟩,Z3742⟩,⟨⟨Z754,Z5472,Z754,Z754⟩,⟨(R u27 Z1570 27),Z6750,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2700,Z4132⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z5787,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),(R Z6935 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3167⟩,⟨⟨Z471,Z5099,Z471,Z471⟩,⟨Z1344,(R Z6078 u70 70),Z1344,Z1344⟩,⟨(R u44 Z2240 44),(R Z7093 u119 119),(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z3465⟩,⟨⟨Z672,Z5337,Z672,Z672⟩,⟨Z1504,Z6514,Z1504,Z1504⟩,⟨Z2431,Z7406,Z2431,Z2431⟩,Z3813⟩,⟨⟨Z776,Z5510,Z776,Z776⟩,⟨(R u24 Z1621 24),(R Z6778 u128 128),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R Z2831 u56 56),Z4232⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),Z5822,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6987 u70 70),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,Z3211⟩,⟨⟨Z508,Z5145,Z508,Z508⟩,⟨(R u91 Z1379 91),Z6111,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R Z7162 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3591⟩,⟨⟨Z688,Z5387,Z688,Z688⟩,⟨Z1520,(R Z6680 u118 118),Z1520,Z1520⟩,⟨Z2465,(R (R Z7487 u118 118) u128 128),Z2465,Z2465⟩,Z3858⟩,⟨⟨Z807,Z5587,Z807,Z807⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6837 u119 119),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u121 Z2945 121),Z4360⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4963,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 Z1110 24),Z5986,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2162,(R (R (R Z7035 u70 70) u118 118) u128 128),Z2162,Z2162⟩,(R Z3288 u56 56)⟩,⟨⟨(R u91 Z558 91),Z5175,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z6198,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z7197,Z2356,Z2356⟩,Z3641⟩,⟨⟨Z713,Z5445,Z713,Z713⟩,⟨Z1544,(R (R Z6728 u70 70) u118 118),Z1544,Z1544⟩,⟨(R u116 Z2623 116),(R Z7786 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z4056⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5714,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u34 Z1822 34),(R (R Z6883 u119 119) u128 128),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u121 Z2977 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z5758,Z931,Z931⟩,⟨(R u101 Z1901 101),(R (R Z6915 u70 70) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z5074,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z6034 u70 70),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u44 Z2228 44),Z7071,(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z3413⟩,⟨⟨Z618,Z5300,Z618,Z618⟩,⟨(R u85 Z1475 85),(R Z6338 u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2403,(R Z7304 u118 118),Z2403,Z2403⟩,Z3747⟩,⟨⟨Z759,Z5478,Z759,Z759⟩,⟨(R u91 Z1585 91),Z6759,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 (R u85 Z2746 85) 101),Z4153⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z5793,Z989,Z989⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6943 u70 70) u118 118),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,Z3174⟩,⟨⟨Z481,Z5106,Z481,Z481⟩,⟨Z1350,(R (R Z6090 u70 70) u118 118),Z1350,Z1350⟩,⟨(R u44 Z2244 44),Z7123,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3551⟩,⟨⟨Z676,Z5349,Z676,Z676⟩,⟨Z1508,(R Z6530 u128 128),Z1508,Z1508⟩,⟨Z2435,Z7439,Z2435,Z2435⟩,Z3818⟩,⟨⟨Z780,Z5541,Z780,Z780⟩,⟨Z1644,Z6787,Z1644,Z1644⟩,(R u121 Z2933 121),Z4260⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4704,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u85 Z1083 85),Z5852,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2096 121),(R Z7004 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3260 u128 128)⟩,⟨⟨Z512,Z5150,Z512,Z512⟩,⟨(R u91 Z1384 91),Z6115,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R (R Z7170 u118 118) u119 119),Z2325,Z2325⟩,Z3603⟩,⟨⟨Z692,Z5394,Z692,Z692⟩,⟨Z1529,(R (R Z6708 u118 118) u128 128),Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R Z7521 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3862⟩,⟨⟨Z815,Z5606,Z815,Z815⟩,⟨Z1765,(R Z6853 u118 118),Z1765,Z1765⟩,(R u57 Z2949 57),Z4384⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5004,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1126 85),Z6006,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7042,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3322⟩,⟨⟨(R u44 Z580 44),Z5182,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1401 27),(R Z6230 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z7209,Z2368,Z2368⟩,Z3647⟩,⟨⟨(R Z721 u70 70),Z5454,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1548,Z6732,Z1548,Z1548⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z7835 u119 119),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z4072⟩,⟨⟨Z887,Z5718,Z887,Z887⟩,⟨(R u104 Z1851 104),(R Z6887 u70 70),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2981 121),Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4508,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z911,Z5729,Z911,Z911⟩,⟨(R u37 Z1885 37),(R (R Z6898 u70 70) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z326,Z5018,Z326,Z326⟩,⟨(R u85 Z1186 85),(R Z6018 u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2207,(R Z7051 u119 119),Z2207,Z2207⟩,Z3355⟩,⟨⟨Z596,Z5215,Z596,Z596⟩,⟨(R u91 Z1423 91),Z6270,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z7259,Z2377,Z2377⟩,Z3666⟩,⟨⟨Z728,Z5462,Z728,Z728⟩,⟨Z1553,Z6742,Z1553,Z1553⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z7848 u119 119) u128 128),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z4088⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4568,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z936,Z5767,Z936,Z936⟩,⟨(R u37 (R u34 Z1912 34) 37),(R Z6923 u70 70),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z434 65),Z5088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6044 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),(R Z7080 u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3441⟩,⟨⟨Z656,Z5325,Z656,Z656⟩,⟨(R u85 Z1487 85),(R Z6348 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2413,Z7348,Z2413,Z2413⟩,Z3754⟩,⟨⟨Z768,Z5491,Z768,Z768⟩,⟨(R u91 Z1596 91),Z6765,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2777 u56 56),Z4184⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1025 116),Z5799,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 Z2042 104),(R Z6953 u70 70),(R u104 Z2042 104),(R u104 Z2042 104)⟩,Z3183⟩,⟨⟨Z497,Z5115,Z497,Z497⟩,⟨Z1355,(R (R Z6096 u70 70) u119 119),Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z7140,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3569⟩,⟨⟨Z681,Z5370,Z681,Z681⟩,⟨Z1513,(R Z6598 u128 128),Z1513,Z1513⟩,⟨(R u44 Z2442 44),(R Z7460 u128 128),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3824⟩,⟨⟨(R u8 Z792 8),Z5550,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6797,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u121 Z2938 121),Z4292⟩⟩,⟨⟨⟨Z181,Z4914,Z181,Z181⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5958,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2117,(R (R Z7024 u70 70) u118 118),Z2117,Z2117⟩,Z3270⟩,⟨⟨(R u91 Z544 91),Z5159,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z6158 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z7179,Z2348,Z2348⟩,Z3619⟩,⟨⟨Z700,Z5424,Z700,Z700⟩,⟨Z1537,(R Z6715 u70 70),Z1537,Z1537⟩,⟨(R u34 Z2560 34),(R Z7555 u119 119),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3874⟩,⟨⟨(R Z825 u72 72),Z5661,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1812,(R Z6872 u119 119),Z1812,Z1812⟩,(R u57 Z2954 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z5737,Z921,Z921⟩,⟨(R u101 Z1891 101),(R Z6902 u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5033,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z6024 u119 119),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2220 u108 108),Z7059,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3376⟩,⟨⟨Z608,Z5270,Z608,Z608⟩,⟨(R u91 Z1427 91),(R Z6290 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,(R Z7282 u128 128),Z2381,Z2381⟩,Z3699⟩,⟨⟨Z751,Z5466,Z751,Z751⟩,⟨(R u27 Z1560 27),(R Z6747 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 (R u116 Z2692 116) 120),Z4116⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4588,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z964 91),Z5778,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6930 u70 70) u119 119),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,Z3155⟩,⟨⟨(R u65 Z450 65),Z5092,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,(R Z6060 u70 70),Z1329,Z1329⟩,⟨(R u44 Z2237 44),Z7089,(R u44 Z2237 44),(R u44 Z2237 44)⟩,Z3449⟩,⟨⟨(R Z669 u69 69),Z5331,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,(R Z6390 u118 118),Z1501,Z1501⟩,⟨Z2427,(R (R Z7396 u118 118) u128 128),Z2427,Z2427⟩,Z3792⟩,⟨⟨Z773,Z5506,Z773,Z773⟩,⟨(R u24 Z1615 24),Z6774,(R u24 Z1615 24),(R u24 Z1615 24)⟩,(R Z2827 u56 56),Z4216⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4664,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1035 116),Z5815,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z6958 u70 70) u128 128),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z504,Z5135,Z504,Z504⟩,⟨(R u27 Z1374 27),Z6107,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),Z7158,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3575⟩,⟨⟨Z685,Z5381,Z685,Z685⟩,⟨Z1517,(R Z6666 u119 119),Z1517,Z1517⟩,⟨Z2451,(R Z7481 u119 119),Z2451,Z2451⟩,Z3840⟩,⟨⟨Z800,Z5570,Z800,Z800⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6833,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2942 121),Z4320⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4955,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1107 24),Z5968,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z7029 u70 70) u119 119),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z3277⟩,⟨⟨(R u91 Z554 91),Z5165,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z6168 u128 128),Z1394,Z1394⟩,⟨Z2353,Z7188,Z2353,Z2353⟩,Z3635⟩,⟨⟨Z707,Z5432,Z707,Z707⟩,⟨Z1541,(R Z6722 u70 70),Z1541,Z1541⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7731 u118 118) u128 128),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3890⟩,⟨⟨(R u65 Z859 65),Z5709,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R Z6877 u128 128),Z1817,Z1817⟩,(R u121 Z2974 121),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4544,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z5753,Z927,Z927⟩,⟨(R u101 Z1896 101),(R Z6911 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u8 Z354 8),Z5070,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z6030 u70 70),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u44 Z2225 44),(R Z7066 u119 119),(R u44 Z2225 44),(R u44 Z2225 44)⟩,Z3384⟩,⟨⟨(R Z615 u108 108),Z5277,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1468 u21 21),Z6326,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2389,Z7293,Z2389,Z2389⟩,Z3743⟩,⟨⟨Z755,Z5473,Z755,Z755⟩,⟨(R u27 Z1572 27),Z6753,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 Z2703 37),Z4140⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4600,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R u91 Z979 91),Z5788,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R Z6937 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3170⟩,⟨⟨Z472,Z5100,Z472,Z472⟩,⟨Z1345,(R Z6080 u70 70),Z1345,Z1345⟩,⟨(R u44 Z2241 44),(R Z7094 u128 128),(R u44 Z2241 44),(R u44 Z2241 44)⟩,Z3475⟩,⟨⟨Z673,Z5338,Z673,Z673⟩,⟨Z1505,Z6516,Z1505,Z1505⟩,⟨Z2432,(R Z7408 u118 118),Z2432,Z2432⟩,Z3814⟩,⟨⟨Z777,Z5521,Z777,Z777⟩,⟨(R u24 Z1626 24),Z6779,(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u57 Z2929 57),Z4244⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R u85 Z1072 85),Z5841,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u57 Z2067 57),(R (R Z6989 u70 70) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3219⟩,⟨⟨Z509,Z5146,Z509,Z509⟩,⟨(R u91 Z1380 91),Z6112,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z7164 u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3593⟩,⟨⟨Z689,Z5388,Z689,Z689⟩,⟨Z1524,(R Z6682 u119 119),Z1524,Z1524⟩,⟨(R u104 Z2470 104),(R (R Z7488 u119 119) u128 128),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3859⟩,⟨⟨Z809,Z5589,Z809,Z809⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6838 u128 128),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2946,Z4364⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4965,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1111 24),Z5988,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7036 u70 70) u119 119) u128 128),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z3289 u56 56)⟩,⟨⟨Z560,Z5176,Z560,Z560⟩,⟨(R u27 Z1398 27),(R Z6222 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,(R Z7199 u118 118),Z2358,Z2358⟩,Z3642⟩,⟨⟨Z716,Z5447,Z716,Z716⟩,⟨Z1545,(R (R Z6729 u70 70) u119 119),Z1545,Z1545⟩,⟨(R u116 Z2630 116),(R Z7790 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z4060⟩,⟨⟨(R u65 Z872 65),Z5715,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u44 Z1827 44),(R Z6884 u70 70),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2978 121),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4553,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z5759,Z932,Z932⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6916 u70 70) u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5079,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6036 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z7073,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3415⟩,⟨⟨Z621,Z5316,Z621,Z621⟩,⟨Z1476,(R Z6340 u118 118),Z1476,Z1476⟩,⟨Z2404,(R Z7305 u119 119),Z2404,Z2404⟩,Z3749⟩,⟨⟨Z761,Z5479,Z761,Z761⟩,⟨(R u91 Z1586 91),(R Z6761 u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2771,Z4156⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1001 24),Z5794,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6944 u70 70) u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,Z3175⟩,⟨⟨Z483,Z5107,Z483,Z483⟩,⟨Z1351,(R (R Z6092 u70 70) u118 118),Z1351,Z1351⟩,⟨(R u44 Z2245 44),(R Z7125 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3563⟩,⟨⟨Z677,Z5360,Z677,Z677⟩,⟨Z1509,(R Z6532 u128 128),Z1509,Z1509⟩,⟨(R u44 Z2436 44),(R Z7441 u118 118),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3820⟩,⟨⟨Z783,Z5542,Z783,Z783⟩,⟨(R Z1653 u88 88),Z6788,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u121 Z2934 121),Z4272⟩⟩,⟨⟨⟨Z161,Z4724,Z161,Z161⟩,⟨(R u85 Z1086 85),Z5872,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u121 Z2100 121),(R (R Z7006 u70 70) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R u27 Z518 27),Z5155,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6134,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R (R Z7171 u118 118) u128 128),Z2329,Z2329⟩,Z3613⟩,⟨⟨Z694,Z5400,Z694,Z694⟩,⟨Z1530,(R (R Z6710 u119 119) u128 128),Z1530,Z1530⟩,⟨(R u57 Z2499 57),Z7534,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3864⟩,⟨⟨Z816,Z5608,Z816,Z816⟩,⟨Z1773,(R Z6854 u119 119),Z1773,Z1773⟩,(R u57 Z2950 57),Z4388⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5009,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),Z6008,(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,⟨(R Z2168 u98 98),Z7044,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3337⟩,⟨⟨(R u44 Z583 44),Z5190,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),(R Z6232 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2369,Z7210,Z2369,Z2369⟩,Z3651⟩,⟨⟨(R Z722 u70 70),Z5456,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1549,Z6733,Z1549,Z1549⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z7836 u128 128),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z4076⟩,⟨⟨Z894,Z5722,Z894,Z894⟩,⟨(R u116 Z1854 116),(R Z6890 u70 70),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2982 121),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5731,Z914,Z914⟩,⟨(R u37 (R Z1888 u33 33) 37),(R (R Z6899 u70 70) u119 119),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z343,Z5020,Z343,Z343⟩,⟨(R u85 Z1188 85),(R Z6019 u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2214,(R Z7052 u128 128),Z2214,Z2214⟩,Z3372⟩,⟨⟨Z602,Z5219,Z602,Z602⟩,⟨(R u91 Z1424 91),Z6272,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,(R Z7264 u128 128),Z2378,Z2378⟩,Z3668⟩,⟨⟨Z739,Z5463,Z739,Z739⟩,⟨(R u27 Z1554 27),Z6743,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2687 116),Z4096⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z5771,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1913 37),(R Z6926 u70 70),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z437 65),Z5089,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6046 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2234 44),(R Z7081 u128 128),(R u44 Z2234 44),(R u44 Z2234 44)⟩,Z3443⟩,⟨⟨(R Z665 u69 69),Z5326,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),Z6368,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2414,(R Z7369 u128 128),Z2414,Z2414⟩,Z3756⟩,⟨⟨Z770,Z5492,Z770,Z770⟩,⟨(R u91 Z1597 91),Z6768,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2778,Z4188⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4648,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z5800,Z1029,Z1029⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z6954 u70 70),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,Z3194⟩,⟨⟨Z498,Z5116,Z498,Z498⟩,⟨Z1356,(R (R Z6098 u70 70) u128 128),Z1356,Z1356⟩,⟨(R u37 Z2291 37),(R Z7142 u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3570⟩,⟨⟨Z682,Z5372,Z682,Z682⟩,⟨Z1514,Z6654,Z1514,Z1514⟩,⟨Z2445,(R Z7476 u118 118),Z2445,Z2445⟩,Z3830⟩,⟨⟨(R u8 Z794 8),Z5552,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R (R Z1658 u88 88) u128 128),Z6800,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R u121 Z2939 121),Z4304⟩⟩,⟨⟨⟨Z182,Z4927,Z182,Z182⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5960,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u34 Z2126 34),(R (R Z7025 u70 70) u119 119),(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3271⟩,⟨⟨(R u91 Z546 91),Z5162,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),(R Z6159 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2350,Z7182,Z2350,Z2350⟩,Z3620⟩,⟨⟨Z701,Z5428,Z701,Z701⟩,⟨Z1538,(R Z6716 u70 70),Z1538,Z1538⟩,⟨(R Z2563 u52 52),(R Z7560 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3875⟩,⟨⟨(R Z827 u72 72),Z5671,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1813,(R Z6873 u128 128),Z1813,Z1813⟩,(R u57 Z2955 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5750,Z922,Z922⟩,⟨(R u101 Z1892 101),(R Z6903 u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5039,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u24 Z1206 24),(R Z6026 u128 128),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2221 u108 108),Z7062,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3378⟩,⟨⟨Z612,Z5271,Z612,Z612⟩,⟨(R u91 Z1428 91),(R Z6292 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,(R Z7286 u128 128),Z2382,Z2382⟩,Z3726⟩,⟨⟨Z752,Z5467,Z752,Z752⟩,⟨(R u27 Z1565 27),Z6748,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2693 116),Z4120⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4592,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z5782,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),(R (R Z6931 u70 70) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3158⟩,⟨⟨Z455,Z5093,Z455,Z455⟩,⟨Z1330,(R Z6066 u70 70),Z1330,Z1330⟩,⟨(R u44 Z2238 44),Z7090,(R u44 Z2238 44),(R u44 Z2238 44)⟩,Z3456⟩,⟨⟨(R Z670 u69 69),Z5333,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,Z6500,Z1502,Z1502⟩,⟨Z2429,Z7400,Z2429,Z2429⟩,Z3810⟩,⟨⟨Z774,Z5507,Z774,Z774⟩,⟨(R u24 Z1617 24),(R Z6776 u118 118),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z2829 u56 56),Z4220⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u88 88),Z5816,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6983 u70 70),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z506,Z5139,Z506,Z506⟩,⟨(R u27 Z1377 27),Z6109,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R Z7160 u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3579⟩,⟨⟨Z686,Z5382,Z686,Z686⟩,⟨Z1518,(R Z6670 u128 128),Z1518,Z1518⟩,⟨(R u44 Z2454 44),(R Z7482 u128 128),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3841⟩,⟨⟨Z804,Z5574,Z804,Z804⟩,⟨(R u34 Z1726 34),Z6834,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u121 Z2943 121),Z4328⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4957,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1108 24),Z5970,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u34 Z2135 34),(R (R Z7030 u70 70) u128 128),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3280⟩,⟨⟨(R u91 Z555 91),Z5171,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z6174,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2354,Z7191,Z2354,Z2354⟩,Z3637⟩,⟨⟨Z709,Z5441,Z709,Z709⟩,⟨Z1542,(R Z6725 u70 70),Z1542,Z1542⟩,⟨Z2594,(R (R Z7732 u119 119) u128 128),Z2594,Z2594⟩,Z3891⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5710,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1818,(R (R Z6881 u118 118) u119 119),Z1818,Z1818⟩,(R u121 Z2975 121),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z5754,Z929,Z929⟩,⟨(R u101 Z1898 101),(R Z6912 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3105⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5072,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z6031 u70 70),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u44 Z2226 44),(R Z7067 u128 128),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3390⟩,⟨⟨(R Z616 u108 108),Z5278,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1469 u21 21),Z6328,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2392,Z7296,Z2392,Z2392⟩,Z3745⟩,⟨⟨Z757,Z5474,Z757,Z757⟩,⟨(R u91 Z1580 91),Z6755,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2706 37),Z4148⟩⟩,⟨⟨⟨Z88,Z4604,Z88,Z88⟩,⟨(R u91 Z980 91),Z5789,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),(R Z6940 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3172⟩,⟨⟨Z475,Z5101,Z475,Z475⟩,⟨Z1347,(R Z6082 u70 70),Z1347,Z1347⟩,⟨(R u44 Z2242 44),Z7119,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3495⟩,⟨⟨Z674,Z5339,Z674,Z674⟩,⟨Z1506,(R Z6522 u118 118),Z1506,Z1506⟩,⟨Z2433,(R Z7410 u128 128),Z2433,Z2433⟩,Z3816⟩,⟨⟨Z778,Z5539,Z778,Z778⟩,⟨Z1629,Z6782,Z1629,Z1629⟩,(R u121 Z2930 121),Z4252⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4692,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1077 85),Z5850,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z2086 u33 33),(R (R Z6991 u70 70) u128 128),(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z510,Z5147,Z510,Z510⟩,⟨(R u91 Z1381 91),Z6113,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z7165 u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3595⟩,⟨⟨Z690,Z5389,Z690,Z690⟩,⟨Z1527,(R Z6686 u128 128),Z1527,Z1527⟩,⟨(R u104 Z2476 104),Z7517,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3860⟩,⟨⟨Z810,Z5596,Z810,Z810⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6850,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u57 Z2947 57),Z4368⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5002,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨(R (R Z2165 u98 98) u108 108),Z7037,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R Z3290 u56 56)⟩,⟨⟨Z565,Z5177,Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z6224 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2359,(R Z7200 u119 119),Z2359,Z2359⟩,Z3644⟩,⟨⟨(R Z718 u70 70),Z5451,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1546,(R (R Z6730 u70 70) u128 128),Z1546,Z1546⟩,⟨(R Z2646 u119 119),(R (R Z7795 u118 118) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z4064⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5716,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u44 (R u34 Z1833 34) 44),(R Z6885 u70 70),(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,(R u121 Z2979 121),Z4468⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4556,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z5760,Z933,Z933⟩,⟨Z1905,(R Z6917 u70 70),Z1905,Z1905⟩,(R u121 Z3132 121)⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z5080,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6038 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z7076,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3417⟩,⟨⟨Z640,Z5317,Z640,Z640⟩,⟨(R u85 Z1481 85),(R Z6342 u119 119),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2406,Z7311,Z2406,Z2406⟩,Z3750⟩,⟨⟨Z764,Z5480,Z764,Z764⟩,⟨(R u91 Z1590 91),(R Z6762 u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2774 u56 56),Z4160⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4624,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1013 u52 52),Z5795,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6945 u70 70) u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3178⟩,⟨⟨Z484,Z5108,Z484,Z484⟩,⟨Z1352,(R (R Z6093 u70 70) u119 119),Z1352,Z1352⟩,⟨(R u44 Z2249 44),(R Z7126 u119 119),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3564⟩,⟨⟨Z678,Z5364,Z678,Z678⟩,⟨Z1510,Z6578,Z1510,Z1510⟩,⟨Z2438,Z7456,Z2438,Z2438⟩,Z3821⟩,⟨⟨(R u8 Z785 8),Z5543,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6790 u118 118),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u121 Z2935 121),Z4276⟩⟩,⟨⟨⟨Z165,Z4728,Z165,Z165⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5942 u118 118),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R (R Z7007 u70 70) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3265⟩,⟨⟨(R u27 Z522 27),Z5156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z6146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R (R Z7172 u119 119) u128 128),Z2341,Z2341⟩,Z3614⟩,⟨⟨Z695,Z5401,Z695,Z695⟩,⟨Z1531,(R (R Z6712 u119 119) u128 128),Z1531,Z1531⟩,⟨Z2537,(R Z7536 u118 118),Z2537,Z2537⟩,Z3866⟩,⟨⟨Z819,Z5616,Z819,Z819⟩,⟨(R Z1786 u33 33),(R Z6855 u128 128),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u57 Z2951 57),Z4396⟩⟩,⟨⟨⟨Z272,Z5012,Z272,Z272⟩,⟨Z1148,Z6010,Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),Z7047,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z3339⟩,⟨⟨Z586,Z5191,Z586,Z586⟩,⟨(R u27 Z1404 27),Z6234,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z7242,Z2371,Z2371⟩,Z3661⟩,⟨⟨(R Z723 u70 70),Z5457,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1550,Z6734,Z1550,Z1550⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z7840 u118 118) u119 119),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z4080⟩,⟨⟨Z898,Z5723,Z898,Z898⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6892 u70 70),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z2999,Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22421 ok22421)
