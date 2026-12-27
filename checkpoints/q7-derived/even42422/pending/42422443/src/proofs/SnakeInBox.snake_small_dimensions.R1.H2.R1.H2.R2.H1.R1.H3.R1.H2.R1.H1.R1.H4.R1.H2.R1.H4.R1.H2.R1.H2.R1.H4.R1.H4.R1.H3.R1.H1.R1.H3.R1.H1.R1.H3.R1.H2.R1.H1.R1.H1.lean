import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 122055320911886) (lf 57349)) (node (lf 29140078338083) (lf 1035920282600914984) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860085) (lf 9297969746852769595420) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 1112516660839645198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520453) (lf 3424567) (lf 8117360110635189665818) (lf 11342520453)) (node (lf 128105521160357) (lf 1116994971498381370) (lf 128105521160357) (lf 128105521160357)) (node (lf 9371810785588751483038) (lf 9298185920734395400222) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826572574823) (lf 5682236760618164142088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108257235077) (lf 3309935) (lf 1062946276330831914) (lf 117108257235077)) (node (lf 131403519221927) (lf 1144052856904466556) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1035922479812231212) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 9445399575458545303564) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946329101) (lf 774704907143184412) (lf 13288276038) (lf 1946329101)) (node (lf 9002839869819446395028) (lf 954846691403137048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 1026926275673751616) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 8191345237617185357836) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1138823) (lf 3211535) (lf 9445723835731228196878) (lf 1138823)) (node (lf 99517413531813) (lf 954870334929666092) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714816837451367415836) (lf 9371900838335818137628) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 128108608659625) (lf 12013928496) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 94568470126730) (lf 3211591) (lf 129752707727386) (lf 94568470126730)) (node (lf 90068884532267569981440010) (lf 1116999922857476160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1153027620231151792) (lf 7084360464600666636328) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1144045712696983726) (lf 81372987424776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 3506553) (lf 120952453791786) (lf 10671546515)) (node (lf 3288719401) (lf 7084261376612771282968) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 9150620984139798331438) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023639) (lf 90169349013516) (lf 2023639) (lf 2023639))) (node (node (lf 103914386137229) (lf 1035935127148740636) (lf 130856648556636) (lf 103914386137229)) (node (lf 1564823) (lf 1143997876692451352) (lf 1564823) (lf 1564823)) (node (lf 2105567) (lf 1117009263874408532) (lf 2105567) (lf 2105567)) (node (lf 9445872510601273245884) (lf 81373390077966) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 9932455956) (lf 2483134469)) (node (lf 3154452519) (lf 878307492130979886) (lf 3154452519) (lf 3154452519)) (node (lf 139101174472877) (lf 7084306415907579953182) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255266859) (lf 2023512) (lf 8255266859) (lf 8255266859))) (node (node (lf 3288440841) (lf 3342681) (lf 1062939679261016100) (lf 3288440841)) (node (lf 59927477755949) (lf 117660831318102) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 8486466136592473571368) (lf 127008023044231) (lf 127008023044231)) (node (lf 958563) (lf 1044909887320309768) (lf 958563) (lf 958563))) (node (node (lf 101165338640532) (lf 878287699444989976) (lf 11811881008) (lf 101165338640532)) (node (lf 106114751783085) (lf 7895981166252251250712) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 9150620987438333214772) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315186360) (lf 8117360102938608271372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596047) (lf 810734803673841694) (lf 8707863110767084290118) (lf 6375596047)) (node (lf 8120639513) (lf 7084306414808068325404) (lf 8120639513) (lf 8120639513)) (node (lf 13134604257418583777378) (lf 9298276031209849946212) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140204578824415) (lf 6936714440123032567822) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 990873288056700948) (lf 10134560903)) (node (lf 57727112224777) (lf 1026919680415924276) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523358271) (lf 7084387480700872769566) (lf 8523358271) (lf 8523358271)) (node (lf 110016824881924623630630988) (lf 135805256138840) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801187861) (lf 3391845) (lf 129753378816036) (lf 46732801187861)) (node (lf 846773498580074636) (lf 126456924340326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 7084387488397454164012) (lf 1925339) (lf 1925339)) (node (lf 1859763) (lf 129751499767816) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 963877532842246168) (lf 8707908134668730171440) (lf 6862900449933387776138)) (node (lf 1482805) (lf 7896044216647034552344) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 9298194943326812946490) (lf 16846119067) (lf 16846119067)) (node (lf 70926889607277) (lf 122055186694156) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4362330137) (lf 1134993976845107230) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558541550665770) (lf 9150359765465805717532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008066820260004) (lf 1112497969007476748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889525313) (lf 792711605648752654) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 140747018862606) (lf 155655)) (node (lf 55528894341157) (lf 1116985075893731368) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977645) (lf 9150422815860589019164) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500755045) (lf 135799618863124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 122891) (lf 3440955) (lf 103364428267546) (lf 122891)) (node (lf 128104984289417) (lf 1144016569262653498) (lf 128104984289417) (lf 128104984289417)) (node (lf 8657575997) (lf 7084324435803647606824) (lf 8657575997) (lf 8657575997)) (node (lf 69826438291503) (lf 6936615357632695353352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 3457393) (lf 1062952873400696874) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 6641530511643681980440) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1135001672419770412) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 6936669403027247153164) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241361933) (lf 810733704162213916) (lf 129755660517446) (lf 6241361933)) (node (lf 516135) (lf 963853890657894424) (lf 516135) (lf 516135)) (node (lf 12913288357382309134366) (lf 9150620994035402981440) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141304224653533) (lf 8560289126291302236172) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3195157) (lf 8781713106670514438158) (lf 1204363)) (node (lf 125905424130181) (lf 1035935128222482476) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557187741) (lf 9298185919634883772444) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016101) (lf 1112518862144634928) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044522893318) (lf 3162443) (lf 999883785980543002) (lf 81605370723245044522893318)) (node (lf 26941055131661) (lf 1144021520621748288) (lf 26941055131661) (lf 26941055131661)) (node (lf 581699) (lf 8412553059507934543912) (lf 581699) (lf 581699)) (node (lf 70926084202601) (lf 693629112224530440) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642887) (lf 3375485) (lf 140746079010858) (lf 14429642887)) (node (lf 7583703087) (lf 9297870665461944008728) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 837768494254080052) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 9445471633052583362572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 846763051944411276) (lf 1116978478823964700) (lf 130856782774366) (lf 846763051944411276)) (node (lf 2023575) (lf 6198817663272125448220) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 9372081013107238862932) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726655) (lf 8707529813608332689422) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 8117360107336654782484) (lf 11074084997)) (node (lf 11745435815) (lf 1035935128356700206) (lf 11745435815) (lf 11745435815)) (node (lf 139100905971869) (lf 6862972508620426952734) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943843) (lf 16577708126) (lf 16040943843) (lf 16040943843))) (node (node (lf 1812111379) (lf 3277149) (lf 8781442902787499622436) (lf 1812111379)) (node (lf 59926403915789) (lf 1035953271707844708) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637995657) (lf 9150611973642008690728) (lf 15637995657) (lf 15637995657)) (node (lf 2056437) (lf 8781442887394336833544) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 774702708119928856) (lf 129754184122416) (lf 1269787)) (node (lf 864788446912544936) (lf 9150359763266782461976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 9298276004821570879540) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 8781442889593360089100) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076303) (lf 864777999202385950) (lf 1062971565098647640) (lf 122606218076303)) (node (lf 16711622837) (lf 756690506821730332) (lf 16711622837) (lf 16711622837)) (node (lf 13134604257418583777316) (lf 1144050653250650224) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 9445881521099733975230) (lf 8117306060842591354894) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 8707863083279293595668) (lf 11208351879)) (node (lf 89464347790445215167578120) (lf 1116999922052169780) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 110016824868412175078228012) (lf 1153057310131617900) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840616371454885892) (lf 3408231) (lf 8117459195324550135844) (lf 83418980840616371454885892)) (node (lf 1062952877763625100) (lf 1144040762276560998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315628109) (lf 8486367059599694495788) (lf 7315628109) (lf 7315628109)) (node (lf 8389599349) (lf 6051171644292049518604) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539877081226) (lf 83572212760600) (lf 12617187388) (lf 8043618172539877081226)) (node (lf 93091568025198314593337364) (lf 9297996766251510611992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839352759550854397980) (lf 9372080998813587701818) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 70926889492541) (lf 140746884644876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 532509) (lf 774711504212951080) (lf 532509) (lf 532509)) (node (lf 855787295844221082) (lf 7822203199355556839452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029808365639) (lf 1112510063635562508) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002361) (lf 8707655914397899292686) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 990869989521817614) (lf 548883)) (node (lf 88255274414894044026257412) (lf 783720902490964012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311917) (lf 864776897878818844) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500754985) (lf 135800021516314) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171595) (lf 3326269) (lf 8560136011600552755226) (lf 1171595)) (node (lf 8560118005452542083208) (lf 963875882702389312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197744829) (lf 7084333443002902364200) (lf 141300197744829) (lf 141300197744829)) (node (lf 110621361574202983892762670) (lf 8117206978352254140424) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 14898937898) (lf 7822230220957885309060)) (node (lf 1071953480082833550) (lf 7895909108658213191704) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51133264076821) (lf 8412526041208705155118) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298276040562678857908) (lf 8191048000041778364428) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569877) (lf 864776899690758172) (lf 14898937944) (lf 51131384569877)) (node (lf 1564857) (lf 8486529178191163850776) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1144019866925006912) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527037) (lf 8707908114877520871436) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3326229) (lf 693635712381304852) (lf 1597587)) (node (lf 125906229436549) (lf 1116999921515298860) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100906021045) (lf 1116978477548830748) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117020816129425576) (lf 135802303217724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95668115988618) (lf 3293515) (lf 8781695098869074690074) (lf 95668115988618)) (node (lf 59926403964965) (lf 116561319690324) (lf 59926403964965) (lf 59926403964965)) (node (lf 1859779) (lf 7822284270745919422504) (lf 1859779) (lf 1859779)) (node (lf 62129722695729) (lf 8191047997842755108872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972893717) (lf 3359103) (lf 1062971565098647594) (lf 5972893717)) (node (lf 62126769446957) (lf 8486258962213521129496) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 8412580087702768582708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 76971719868428) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282651824268) (lf 1144000076588236828) (lf 140753058660456) (lf 990895282651824268)) (node (lf 3825639465) (lf 7822131141761518780444) (lf 3825639465) (lf 3825639465)) (node (lf 15369789603) (lf 9150621006130030886998) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 84671925010446) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 738671712145571973) (lf 3326245) (lf 108861583835156) (lf 738671712145571973)) (node (lf 15503515811) (lf 1116999921649516590) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401697948) (lf 9297942726354516951070) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68726792478821) (lf 15839158380) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403094675) (lf 3211615) (lf 8117414159328276348964) (lf 10403094675)) (node (lf 130304007577765) (lf 1117018065000661092) (lf 130304007577765) (lf 130304007577765)) (node (lf 876621) (lf 1116985074618597416) (lf 876621) (lf 876621)) (node (lf 2056439) (lf 8560136001704948105224) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 878300893584719896) (lf 8707755012281399296048) (lf 85232590957989897477251082)) (node (lf 105564995944616) (lf 7822230218754297856024) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967087323) (lf 9150449853951027707962) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 846753701665669132) (lf 16980598971) (lf 16980598971))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 8781713149551467921500) (lf 855771350710796430)) (node (lf 12416524441) (lf 6420241642551826022428) (lf 12416524441) (lf 12416524441)) (node (lf 134706081112293) (lf 1112492471180820488) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841401) (lf 846754799298101262) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 6936714446720102334490) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 878307492936286266) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575583) (lf 864777997390446622) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 630578717441228808) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 3244397) (lf 8191345250811324891172) (lf 117108257235091)) (node (lf 61026184060971) (lf 138551552344176) (lf 61026184060971) (lf 61026184060971)) (node (lf 7449731143) (lf 9371810775139363586092) (lf 7449731143) (lf 7449731143)) (node (lf 8389566565) (lf 639588118806249484) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878299) (lf 1134990678310223896) (lf 129754989428796) (lf 4093878299)) (node (lf 101716973625493) (lf 8412580072309605793816) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853205) (lf 9150539929242110165056) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2885984291) (lf 878300894658461736) (lf 2885984291) (lf 2885984291)) (node (lf 1126004372998078618) (lf 783712104586002460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608643239) (lf 1112516660705427468) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304358969537) (lf 7305757407988951777294) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1152999578523074574) (lf 1138821)) (node (lf 125905424130211) (lf 837764098019508268) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810909) (lf 8412670146501176623132) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 16577232932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136196747268) (lf 3440961) (lf 10335485978) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 1035935129564659776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 141300197695665) (lf 783718701655769128) (lf 141300197695665) (lf 141300197695665)) (node (lf 139654017663206) (lf 5682263782215928414216) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268893331) (lf 3408249) (lf 17180917802) (lf 10268893331)) (node (lf 1450033) (lf 9150287705672744402968) (lf 1450033) (lf 1450033)) (node (lf 134705007206549) (lf 8486367060699206123566) (lf 134705007206549) (lf 134705007206549)) (node (lf 974935) (lf 9445426597056309575692) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 963856091493089308) (lf 17180917848) (lf 121506572230805)) (node (lf 1564851) (lf 1035911484695953432) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 8412679184486756958292) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 9445804899425009385484) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3244315) (lf 9445426601454356086804) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1144021519279570988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557138605) (lf 9372062967922403770396) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255283307) (lf 1112519962461585468) (lf 8255283307) (lf 8255283307))) (node (node (lf 3288457229) (lf 3178841) (lf 846766893926006820) (lf 3288457229)) (node (lf 33538393350181) (lf 1026938372113596502) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027736546106338197510) (lf 864783494948585512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111225898279995991999184944) (lf 90169080578056) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84122774184073) (lf 3473791) (lf 1153051255569743914) (lf 84122774184073)) (node (lf 7583703081) (lf 6420241640352802766872) (lf 7583703081) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 9298113875234985246772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 1152998479011069964) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 774706006654812190) (lf 990900775847395398) (lf 4228112411)) (node (lf 4362543129) (lf 9150296715071022415900) (lf 4362543129) (lf 4362543129)) (node (lf 8634112179769926238370) (lf 9150621013826612281444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985919) (lf 8559982882616152113166) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 127553281785876) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1144021519413788718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 8486313008707584557086) (lf 1564735) (lf 1564735)) (node (lf 62129722662957) (lf 17181335680) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1220629) (lf 3318163) (lf 11006574628) (lf 1220629)) (node (lf 103915460010125) (lf 1135032463510175844) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 783720900679024684) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 9127526408) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 878307490654584856) (lf 1062946276331159600) (lf 120407194837147)) (node (lf 1482931) (lf 9150395792063801491480) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 1026922977138868282) (lf 14967070931) (lf 14967070931)) (node (lf 16846250171) (lf 9445579719443640451084) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581552427150) (lf 86870747643934) (lf 8781713156148537688168) (lf 999903581552427150)) (node (lf 1531963) (lf 7822194192156302082076) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611234) (lf 9395658764) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 1044913185855193102) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740061028098481635332) (lf 3473717) (lf 1071941381091835930) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 1026927929907249210) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325179) (lf 8412670147600688250910) (lf 17114325179) (lf 17114325179)) (node (lf 138554371817644) (lf 630578720528236552) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 86321931657349) (lf 3211631) (lf 846773490995822634) (lf 86321931657349)) (node (lf 91277957943850287122169894) (lf 1135043458626453624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731087) (lf 963864885774172204) (lf 7449731087) (lf 7449731087)) (node (lf 7852564533) (lf 81373255860236) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069845) (lf 711654512359882780) (lf 1044938474623008828) (lf 51129237069845)) (node (lf 134702322458773) (lf 9371810764144247308312) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803997) (lf 963875880890449984) (lf 14832803997) (lf 14832803997)) (node (lf 141304224768237) (lf 1044912086343942156) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15235080355) (lf 954870334661230632) (lf 15235080355) (lf 15235080355)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143297191) (lf 9529876494) (lf 131407143297191) (lf 131407143297191)) (node (lf 17249050817) (lf 9445579720543152078862) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 127552879132686) (lf 155653)) (node (lf 29140078370853) (lf 1035935127954047016) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064438813) (lf 7084387479601361141788) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870067985174806694) (lf 12013699092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11342651529) (lf 3522871) (lf 8191147086930162090010) (lf 11342651529)) (node (lf 128104447385737) (lf 1116999922454822970) (lf 128104447385737) (lf 128104447385737)) (node (lf 1581121) (lf 1134993975838375966) (lf 1581121) (lf 1581121)) (node (lf 62129856897071) (lf 6051171642093026263048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3342703) (lf 12616957994) (lf 117110136316053)) (node (lf 105015240155279) (lf 5829873772398985314328) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 9298194935630231552044) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 6051225687487578062860) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093878293) (lf 878296495806578716) (lf 120959567364166) (lf 4093878293)) (node (lf 9002857884217955877012) (lf 9150539907251877609496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382577635406) (lf 9150611986836148224064) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 139105067049149) (lf 8560280119092047478796) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204359) (lf 3293455) (lf 8707863079980758712334) (lf 1204359)) (node (lf 95119098552453) (lf 963877534184423468) (lf 95119098552453) (lf 95119098552453)) (node (lf 95509714830349899516968988) (lf 8486529180390187106332) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16712016103) (lf 16577331248) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171471) (lf 3227975) (lf 130852219371546) (lf 1171471)) (node (lf 1417261) (lf 1135012668542779456) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 810740299420041256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856946281) (lf 7305577260705321746440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 3539321) (lf 122052099637290) (lf 14429642899)) (node (lf 62125695688745) (lf 7822131139562495524888) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283796) (lf 9371981913024715604014) (lf 134155184283796) (lf 134155184283796)) (node (lf 2039929) (lf 738667310608580620) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 85771236016156) (lf 140752253354076) (lf 121506572181645)) (node (lf 2023615) (lf 9298275989428408090648) (lf 2023615) (lf 2023615)) (node (lf 2105565) (lf 1135023662652325972) (lf 2105565) (lf 2105565)) (node (lf 2089087) (lf 666610816082149390) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3277089) (lf 81369766379540) (lf 2483200005)) (node (lf 6912548903) (lf 954870335063883822) (lf 6912548903) (lf 6912548903)) (node (lf 139101174472861) (lf 756691606333358110) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 14765416540) (lf 16040960235) (lf 16040960235))) (node (node (lf 401421) (lf 3178845) (lf 96768029491236) (lf 401421)) (node (lf 59926672416781) (lf 1117010368419266646) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575395639430) (lf 963862686750916648) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811091) (lf 1062924286098227208) (lf 811091) (lf 811091))) (node (node (lf 828746454143238280) (lf 711652313336627224) (lf 120958090969136) (lf 828746454143238280)) (node (lf 106114751783081) (lf 8412490000317058220056) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549287205854937112) (lf 1116991671688364084) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2056315) (lf 8191147079233580695564) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 878300893987373086) (lf 9445795924111591833670) (lf 52228882915343)) (node (lf 12953526453) (lf 7822176177757792567324) (lf 12953526453) (lf 12953526453)) (node (lf 107598678076773038304280612) (lf 1117019159479058534) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204578824383) (lf 90169483231246) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208302727) (lf 3260715) (lf 1062930883168370708) (lf 11208302727)) (node (lf 57727649128457) (lf 1026927929504596020) (lf 57727649128457) (lf 57727649128457)) (node (lf 4228341807) (lf 8412553054010376405022) (lf 4228341807) (lf 4228341807)) (node (lf 110016824881924623630630956) (lf 1112518865097424988) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 83417800140907063963435012) (lf 3457381) (lf 130852890460196) (lf 83417800140907063963435012)) (node (lf 1062952877965025444) (lf 1117019160754192486) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 8486340038001930223660) (lf 1794187) (lf 1794187)) (node (lf 1728691) (lf 130851011411976) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 1026904287253135384) (lf 8781695110963702595632) (lf 8043492070650799079562)) (node (lf 31339638464533) (lf 8412553050711841521688) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1116994970223247418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 127552744914956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 532511) (lf 1135014319085289502) (lf 532511) (lf 532511)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008067021611172) (lf 98415686647820) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926621089857) (lf 8117360104038119899150) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 8117459183229922230286) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731273498665) (lf 1153019920830693396) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 221195) (lf 3178813) (lf 7305757414586021543962) (lf 221195)) (node (lf 6789194545579406164104) (lf 1144021520219095098) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8657575985) (lf 8486276985408123666472) (lf 8657575985) (lf 8657575985)) (node (lf 110620845065368920025317422) (lf 78074452492296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 13288128554) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 6862891440528599253016) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076883) (lf 1144008871808729132) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443547861) (lf 84671790792716) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241624093) (lf 878300893853155356) (lf 130855172161606) (lf 6241624093)) (node (lf 319511) (lf 9150548914451132366872) (lf 319511) (lf 319511)) (node (lf 14967070935) (lf 9298194946625347829824) (lf 14967070935) (lf 14967070935)) (node (lf 141304224653501) (lf 8707863078881247084556) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3227925) (lf 9445795893325266255886) (lf 1335435)) (node (lf 99517413499013) (lf 94567329038380) (lf 99517413499013) (lf 99517413499013)) (node (lf 139101174472891) (lf 9371972895929856196636) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835899561) (lf 1112519961656279088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911367) (lf 3195211) (lf 8560280126788628873242) (lf 96217938911367)) (node (lf 59926672416811) (lf 1026937272601968724) (lf 59926672416811) (lf 59926672416811)) (node (lf 811075) (lf 8486340035802906968104) (lf 811075) (lf 811075)) (node (lf 62129856913457) (lf 6936669400828223897608) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 999920069864292394) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 7084306412609045069848) (lf 3288703017) (lf 3288703017)) (node (lf 52232775721031) (lf 9297996781644673400884) (lf 52232775721031) (lf 52232775721031)) (node (lf 113643749955258445950943288) (lf 792710503452721164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990878240020267148) (lf 1116999920441557020) (lf 140752387571806) (lf 990878240020267148)) (node (lf 9076653869361316282518) (lf 6420178592157042720796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 106993846205060452603936802) (lf 9150611998930776129622) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 69827243663455) (lf 9445399576558056931342) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 103364025614356) (lf 10000375941)) (node (lf 11342766215) (lf 95666840666158) (lf 11342766215) (lf 11342766215)) (node (lf 139100905906333) (lf 7084333437505344225310) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846282987) (lf 15570722920) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 3293533) (lf 103365099356196) (lf 1812127763)) (node (lf 59927477723149) (lf 125353654616164) (lf 59927477723149) (lf 59927477723149)) (node (lf 1908873) (lf 9298185926231953539112) (lf 1908873) (lf 1908873)) (node (lf 2007267) (lf 103363220307976) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 878296495538143256) (lf 130853695766576) (lf 32437673631771)) (node (lf 97318457409704) (lf 9297933715856727310360) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376104027) (lf 9372062981116543303732) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 9445525676248111906828) (lf 17114833147) (lf 17114833147))) (node (node (lf 122608365592731) (lf 878307491057238046) (lf 1071986461069115480) (lf 122608365592731)) (node (lf 12953526441) (lf 9150341751067296202780) (lf 12953526441) (lf 12953526441)) (node (lf 130307766132963) (lf 1144052852273938544) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 8707601871202370748430) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3440943) (lf 9445777882225291624468) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 1135014320561684532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 110016824881924623227781164) (lf 5460866824533992112136) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 83418980840616371656237060) (lf 3424615) (lf 990882084149723172) (lf 83418980840616371656237060)) (node (lf 8707709976289488437388) (lf 136348770959472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241755149) (lf 864785693971841068) (lf 6241755149) (lf 6241755149)) (node (lf 8121131109) (lf 639588115719241740) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 107212585173016) (lf 120958896275516) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 9371783742546483036184) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492372788973043740) (lf 7896161332227578953792) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889361469) (lf 891789697939456012) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 532505) (lf 878296496611885096) (lf 532505) (lf 532505)) (node (lf 1126004373065261234) (lf 7895990175650529263644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029808136231) (lf 999876089398845452) (lf 61029808136231) (lf 61029808136231)) (node (lf 17249067261) (lf 8781442890692871716878) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 999877188910776334) (lf 548899)) (node (lf 88255274414894044227608580) (lf 878297596391964716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723839311901) (lf 9150449837458353291292) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642341) (lf 1112518860668239898) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1269899) (lf 3350935) (lf 8707709964190497603610) (lf 1269899)) (node (lf 8560118009301034123400) (lf 963877535526600768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 7822203205952626606120) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411994799) (lf 8190993954647226564616) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 3424627) (lf 15570108458) (lf 1237015)) (node (lf 1071961176731410574) (lf 8412417942723020161048) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262711230546) (lf 9150395804158429397038) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 991351) (lf 8559982881516640485388) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 15570108504) (lf 51131384569869)) (node (lf 1515687) (lf 1026904285441196056) (lf 1515687) (lf 1515687)) (node (lf 14967038111) (lf 9298276011418640646208) (lf 14967038111) (lf 14967038111)) (node (lf 139104664395965) (lf 9445777877827245113356) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597603) (lf 3490073) (lf 8117261028144852451348) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1135001673426501676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399599773) (lf 1134992876326748188) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 990895284127760444) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3342667) (lf 8781713113267584204826) (lf 783713206178758790)) (node (lf 33538124898317) (lf 1117009268907638868) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 70926084186161) (lf 8559982879317617229832) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 48929945329673) (lf 3383707) (lf 1071978764487606314) (lf 48929945329673)) (node (lf 7583703085) (lf 756688307798474776) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568553951382) (lf 864790092018352180) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 990868890009813004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 1144021518205829148) (lf 130857722298476) (lf 1302559)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 1117010363386036310) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 693632413846421518) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3375401) (lf 9932832788) (lf 1105927)) (node (lf 11745419399) (lf 1135002772938129454) (lf 11745419399) (lf 11745419399)) (node (lf 9298023808194401632412) (lf 9371729702649489375262) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68726792478765) (lf 16577822828) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3244383) (lf 8707709969688055742500) (lf 14161191059)) (node (lf 103915728511117) (lf 1135032458745249803) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 1134999473396514856) (lf 876623) (lf 876623)) (node (lf 2023651) (lf 8781496930589865377800) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957988797898440714) (lf 837753102903230488) (lf 8781541988576371720240) (lf 85232590957988797898440714)) (node (lf 434227) (lf 8412526029114077249560) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 9298023806540972556346) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 8117414146134136815628) (lf 17114816747) (lf 17114816747))) (node (node (lf 999886538786652302) (lf 1026907585788018718) (lf 8781695136252470034526) (lf 999886538786652302)) (node (lf 16711622825) (lf 6641602571436743295004) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 12013600776) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841393) (lf 9529802766) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1122313) (lf 3375413) (lf 90170288537626) (lf 1122313)) (node (lf 128104447402149) (lf 954870335869190202) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114341567) (lf 9150449838557864919070) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 6493884492663606050824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3260781) (lf 8707854084876131860516) (lf 99516339626131)) (node (lf 61026184060943) (lf 139647305891952) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 7896161321232462676012) (lf 5302181903) (lf 5302181903)) (node (lf 8389566549) (lf 8117206980551277395980) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1135014318682636312) (lf 130854501072956) (lf 6241361947)) (node (lf 103915996881045) (lf 864774698855563288) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353243) (lf 9298113881832055013440) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 9445624755439914237964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6644129827) (lf 837761898996252712) (lf 6644129827) (lf 6644129827)) (node (lf 1548349) (lf 9150368772665060474908) (lf 1548349) (lf 1548349)) (node (lf 131407277777063) (lf 1062947927746248716) (lf 131407277777063) (lf 131407277777063)) (node (lf 17249067201) (lf 846754801177296910) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8191345238716696985614) (lf 1204357)) (node (lf 99517413499043) (lf 878304193461829676) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570745373) (lf 954848890426392604) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044900) (lf 1466410) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 774704907278172292) (lf 3522881) (lf 120956614574106) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 105562445316160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 869299194305118384) (lf 9150368779262130241576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407344877742) (lf 6051198663690790535176) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671562903) (lf 3424633) (lf 108857557303338) (lf 10671562903)) (node (lf 26941189365801) (lf 9297861658262689251352) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184283858) (lf 864786793483468846) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 738667307521572876) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 963877533110681628) (lf 122060555403356) (lf 103914386186381)) (node (lf 1466535) (lf 9150620972045170425880) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 1026937270790029396) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872513900345000124) (lf 6051198666989325418510) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3277083) (lf 90169885884436) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 878300895061114926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138589) (lf 9372080982320913285148) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315742763) (lf 13289021510) (lf 7315742763) (lf 7315742763))) (node (node (lf 122889) (lf 3211609) (lf 11006197796) (lf 122889)) (node (lf 26941055082509) (lf 1026938375871692886) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 9150449844055423057960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323209264) (lf 8707601867903835865096) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 101715094446217) (lf 3539327) (lf 103365904662576) (lf 101715094446217)) (node (lf 7583834161) (lf 6641602569237720039448) (lf 7583834161) (lf 7583834161)) (node (lf 66526426882133) (lf 1026919678603984948) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 96766418878476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596059) (lf 878296495940796446) (lf 8191345269503022563398) (lf 6375596059)) (node (lf 8120705081) (lf 6346436651858344083484) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 9298194966416557129828) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 9445426598155821203470) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3522857) (lf 129752305074196) (lf 4764852231)) (node (lf 1384489) (lf 878304193998700596) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 9150395795362336374814) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930605) (lf 17181892736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004497941) (lf 3342687) (lf 120957285662756) (lf 29139004497941)) (node (lf 130304812884133) (lf 1144039659006836836) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291233317385855844362) (lf 6862999537914772619308) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 2056403) (lf 120955406614536) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 954846689523949592) (lf 1071953475720118320) (lf 102815008776339)) (node (lf 1532083) (lf 9297969744653746339864) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 9298185936127558189114) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 108861046964236) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140077751713934) (lf 107212987826206) (lf 9445804952201567518828) (lf 8191210140077751713934)) (node (lf 33539064422427) (lf 8412490002516081475612) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074085041039229092) (lf 12013633548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743041) (lf 1062927584633110542) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 92919001325703) (lf 3522869) (lf 6936768489915630878746) (lf 92919001325703)) (node (lf 97318121808009) (lf 1035935129162006586) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819226783) (lf 9150539910550412492830) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 8117197971152999383048) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 3244399) (lf 11811553322) (lf 99516339658901)) (node (lf 91277957943850287122169870) (lf 1144050654123114616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 9150548925446248644652) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 666609716570521612) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 8560280145480326545468) (lf 33537051025421)) (node (lf 6936804533563976614036) (lf 7896161310237346398232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353181) (lf 9150548936441364922432) (lf 16980353181) (lf 16980353181)) (node (lf 141304224768221) (lf 1062926485121859596) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1017911383462019235) (lf 963877533915988008) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266394310) (lf 12013649934) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17249018049) (lf 108861181181966) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 129751902421006) (lf 286725)) (node (lf 55528357437477) (lf 92368305782824) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 8412553052910864777244) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 16577101844) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 3359035) (lf 8707655920994969059354) (lf 756688309476966532)) (node (lf 101716705222793) (lf 1135009370007896122) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362575921) (lf 9298275992726942973982) (lf 4362575921) (lf 4362575921)) (node (lf 69826572574767) (lf 639585916695986184) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 3375473) (lf 103359999082538) (lf 117110136348821)) (node (lf 131404458762415) (lf 6198808653873847435288) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 9371981911925203976236) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 693631311247785996) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241361941) (lf 783712106397941788) (lf 122059079008326) (lf 6241361941)) (node (lf 516153) (lf 9298113859841822457880) (lf 516153) (lf 516153)) (node (lf 12913148743045081579550) (lf 9298185939426093072448) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304224719085) (lf 8781641047976964751372) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335431) (lf 3457297) (lf 8707908115977032499214) (lf 1335431)) (node (lf 125905692598437) (lf 1026915282369413164) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187765) (lf 1026906484464451612) (lf 106115557187765) (lf 106115557187765)) (node (lf 136904835915945) (lf 135801497911344) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080497671) (lf 3260743) (lf 140747824168986) (lf 2080497671)) (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620096901296) (lf 9297969753449839362088) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 70926084202605) (lf 8191020976244990836744) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671546503) (lf 3187075) (lf 127550328864810) (lf 10671546503)) (node (lf 4362477615) (lf 8412426949922274918424) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1144009971320356910) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 8117306059743079727116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730837) (lf 85769423708188) (lf 127558247841886) (lf 121508719730837)) (node (lf 1368215) (lf 9372062965723380514840) (lf 1368215) (lf 1368215)) (node (lf 17181688028) (lf 1144030862041284692) (lf 17181688028) (lf 17181688028)) (node (lf 70927023825007) (lf 8191020979543525720078) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 9463472261) (lf 3326241) (lf 96766955749396) (lf 9463472261)) (node (lf 6912598055) (lf 1026916381881040942) (lf 6912598055) (lf 6912598055)) (node (lf 103915996946589) (lf 9297915704756752678942) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906726115) (lf 16577691740) (lf 15906726115) (lf 15906726115))) (node (node (lf 401417) (lf 3195229) (lf 8117360116132747804708) (lf 401417)) (node (lf 33538124849165) (lf 1135024766928781398) (lf 33538124849165) (lf 33538124849165)) (node (lf 1908935) (lf 8486529186987256873000) (lf 1908935) (lf 1908935)) (node (lf 111830139851395718072385586) (lf 96766150443016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 878288798956634136) (lf 122057602613296) (lf 101165338640520)) (node (lf 106114751766697) (lf 8486276976612030644248) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248486510616) (lf 1135006070466281524) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8523849851) (lf 8560081960708442816524) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 837756401438113822) (lf 1044956066809086040) (lf 87421577519247)) (node (lf 12416622761) (lf 8412471988117571960860) (lf 12416622761) (lf 12416622761)) (node (lf 13134568226422340206628) (lf 1144040757645934694) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 1153002877057957908) (lf 13355786375)) (node (lf 89462576903014139050622984) (lf 1035935128759353396) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4228341791) (lf 837756399626174494) (lf 4228341791) (lf 4228341791)) (node (lf 110016382146554406048989228) (lf 1153051258992459884) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83418980732527781374738436) (lf 3539301) (lf 140748495257636) (lf 83418980732527781374738436)) (node (lf 1062946280693858444) (lf 1117019164512288870) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 9297996777246626889772) (lf 1925259) (lf 1925259)) (node (lf 9224480056518695862450) (lf 140746616209416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539944263818) (lf 1026927927625547800) (lf 8781713125362212110384) (lf 8043618172539944263818)) (node (lf 33538661720085) (lf 837753101091291160) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 1135009369001164858) (lf 1810525) (lf 1810525)) (node (lf 68727731888189) (lf 129751768203276) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 237593) (lf 1144001176099864606) (lf 237593) (lf 237593)) (node (lf 94905178124557991190806554) (lf 9371720694350722990108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892455) (lf 135799081992204) (lf 1892455) (lf 1892455)) (node (lf 14167680482238421467248) (lf 8191147080333092323342) (lf 14167680482238421467248) (lf 14167680482238421467248))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8560181040999756775438) (lf 155659)) (node (lf 88255274414894044227608610) (lf 1135014319756378152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723839311925) (lf 7822284264148849655836) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 12013748250) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 352267) (lf 3277117) (lf 846761398247063578) (lf 352267)) (node (lf 8560118009301034123428) (lf 954868683447631936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268288241712) (lf 774711502401011752) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332567638062) (lf 7305550239107557474312) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 3539313) (lf 720938) (lf 7822230218758660702340)) (node (lf 855780697969049742) (lf 7084252369413516525592) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48933972369429) (lf 9372062976718496792620) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547829) (lf 693631314334793740) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537050976269) (lf 837755301926486044) (lf 140750776959046) (lf 33537050976269)) (node (lf 93696104730989123072213014) (lf 9298122867041077215256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17114587355) (lf 1116998268758130752) (lf 17114587355) (lf 17114587355)) (node (lf 141304224522429) (lf 8781650055176219508748) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3277077) (lf 6493947549655459119124) (lf 1597579)) (node (lf 125906229502117) (lf 107213927350316) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 1035913683719208988) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638241449) (lf 12617932860) (lf 15638241449) (lf 15638241449))) (node (node (lf 86871016292486) (lf 3244363) (lf 8560289133987883630618) (lf 86871016292486)) (node (lf 33538124898341) (lf 1026937276360065108) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630403) (lf 837761897184313384) (lf 1630403) (lf 1630403)) (node (lf 70926084202545) (lf 84671522357256) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 3416479) (lf 1044956066809085994) (lf 1253401)) (node (lf 62125695672361) (lf 7822176175558769311768) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 7822284277342989189172) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 846753699786473484) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282651873428) (lf 1134992877333479452) (lf 129757942218856) (lf 990895282651873428)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 15504023779) (lf 9371972927815693402198) (lf 15504023779) (lf 15504023779)) (node (lf 69826438225983) (lf 6493947546356924235790) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 846758099712180244) (lf 11074117765)) (node (lf 15503532199) (lf 107214061568046) (lf 15503532199) (lf 15503532199)) (node (lf 7084401006900703232156) (lf 8486285987109820284958) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1126030764565946594) (lf 16577790056) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5570256915) (lf 3342685) (lf 7305757420083579682852) (lf 5570256915)) (node (lf 103915728511141) (lf 125357412712548) (lf 103915728511141) (lf 103915728511141)) (node (lf 15570878600) (lf 1035920280788975656) (lf 15570878600) (lf 15570878600)) (node (lf 2007251) (lf 7305757404690416893960) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 783709907374686232) (lf 140749300564016) (lf 85231410240267290920763402)) (node (lf 105564995961004) (lf 9371720692151699734552) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869851) (lf 9372080995515052818484) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 103363488743436) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218043535) (lf 954849991749959710) (lf 8707863122861712195676) (lf 122606218043535)) (node (lf 12953526425) (lf 9297915703657241051164) (lf 12953526425) (lf 12953526425)) (node (lf 128108474425509) (lf 9372081032898448162936) (lf 128108474425509) (lf 128108474425509)) (node (lf 9408965512754617893054) (lf 9445471634152094990350) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 8781713109969049321492) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 1144021519816441908) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953575611) (lf 8412580075608140677150) (lf 12953575611) (lf 12953575611)) (node (lf 139104127639781) (lf 5682227753418909384712) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86321931657363) (lf 3178857) (lf 999889283538681892) (lf 86321931657363)) (node (lf 1433647) (lf 136352529055856) (lf 1433647) (lf 1433647)) (node (lf 7315496973) (lf 9150449846254446313516) (lf 7315496973) (lf 7315496973)) (node (lf 8121131093) (lf 6493893502061884063756) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378261) (lf 1116976279800709144) (lf 122058407919676) (lf 1946378261)) (node (lf 103916265447589) (lf 7822284261949826400280) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492372788972978204) (lf 8412670166292385923136) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329235005) (lf 8117459182130410602508) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1297071879068287000) (lf 783718703467708456) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9224227824150620029082) (lf 8412499009715336232988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 999876091076919308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002305) (lf 9445525677347623534606) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1044913185855569934) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 810742500255236140) (lf 95119098552483) (lf 95119098552483)) (node (lf 33538661785629) (lf 9298023790048298139676) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454227497) (lf 12013830180) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3375425) (lf 8781496940485470027802) (lf 1155085)) (node (lf 8560118009301034107016) (lf 1026926277485690944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 7895990182247599030312) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203773485231) (lf 8559928836122088685576) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 3252619) (lf 15838576682) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 8486204919017992585240) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623764) (lf 8412553062806469427246) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040503) (lf 8707556834106585333772) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 954848892238331932) (lf 15838576728) (lf 86322065875085)) (node (lf 1515671) (lf 9150611964845915668504) (lf 1515671) (lf 1515671)) (node (lf 17114587295) (lf 9372062987713613070400) (lf 17114587295) (lf 17114587295)) (node (lf 139104127525053) (lf 8781713105571002810380) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 8191048004439824875540) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100906021037) (lf 1144000075715706908) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449976939) (lf 1112510066856788028) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739465) (lf 3391829) (lf 9445795899922336022554) (lf 1006739465)) (node (lf 59927477723179) (lf 1135023667417153620) (lf 59927477723179) (lf 59927477723179)) (node (lf 12027736550504854511682) (lf 8412580081105698816040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926084153393) (lf 738665108498317320) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5972893705) (lf 3408255) (lf 1062977062656868394) (lf 5972893705)) (node (lf 4362477609) (lf 9297915701458217795608) (lf 4362477609) (lf 4362477609)) (node (lf 1108003719927611542) (lf 9298023803242437673012) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 1044912086343565324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080595991) (lf 756691608145297438) (lf 140753327095916) (lf 2080595991)) (node (lf 8120639541) (lf 8412426952121298173980) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 1144031961552912470) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 8117261024846317568014) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1543577607) (lf 3408169) (lf 120956211920916) (lf 1543577607)) (node (lf 15503581351) (lf 1135014320159031342) (lf 15503581351) (lf 15503581351)) (node (lf 9298010295745849426076) (lf 7084360459103108497438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 68727060930661) (lf 15973376110) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3277151) (lf 8781496945983028166692) (lf 14161240211)) (node (lf 130304812916909) (lf 1135032459752079460) (lf 130304812916909) (lf 130304812916909)) (node (lf 745539) (lf 1144006672785473576) (lf 745539) (lf 745539)) (node (lf 2023635) (lf 9445579717244617195528) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 878304192119652376) (lf 990888681219489840) (lf 87421711769747)) (node (lf 483379) (lf 8486313005409049673752) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 9298113878533520130106) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 8560136003903971360780) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581552459926) (lf 1026927928028200990) (lf 8781713150650979549278) (lf 999903581552459926)) (node (lf 16711622809) (lf 6862963500321660567580) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644005) (lf 16577003528) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841345) (lf 78071231496206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2751537157) (lf 3391797) (lf 846761396367867930) (lf 2751537157)) (node (lf 97318121824393) (lf 963877535123947578) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819325103) (lf 9298023791147809767454) (lf 12819325103) (lf 12819325103)) (node (lf 138554371817700) (lf 6936606350433440595976) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117108525670547) (lf 3309933) (lf 8707863092075386617892) (lf 117108525670547)) (node (lf 25841409253391) (lf 139651063988336) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449862223) (lf 9150539918246993887276) (lf 7449862223) (lf 7449862223)) (node (lf 8389566517) (lf 8707502790911056789516) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 1143997877564981272) (lf 140750105870396) (lf 15944730714125)) (node (lf 134702859460773) (lf 9150449835259330035736) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853149) (lf 9371900858127027437632) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 990868890010189836) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11208532131) (lf 878304193193394216) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 9297942725255005323292) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407143526599) (lf 1112519959240359948) (lf 131407143526599) (lf 131407143526599)) (node (lf 17249050873) (lf 8117414147233648443406) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 8560280120191559106574) (lf 1335429)) (node (lf 125905692565667) (lf 864785695783780396) (lf 125905692565667) (lf 125905692565667)) (node (lf 95507501207548606221221916) (lf 9150539909450900865052) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835916005) (lf 2023466) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 85771370446980) (lf 3547567) (lf 122056126218266) (lf 85771370446980)) (node (lf 90068884532267570048622602) (lf 107215269527616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9445602264933595545776) (lf 9297942731852075089960) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654017663150) (lf 6493920521460625080328) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10268893319) (lf 3449251) (lf 990900775847247914) (lf 10268893319)) (node (lf 3288719405) (lf 6346391613663047041048) (lf 3288719405) (lf 3288719405)) (node (lf 120960574963860) (lf 9150449847353957941294) (lf 120960574963860) (lf 120960574963860)) (node (lf 2089207) (lf 6493992581253686394892) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 1026906486276390940) (lf 127558113624156) (lf 121506572230797)) (node (lf 1466519) (lf 1116976278525575192) (lf 1466519) (lf 1466519)) (node (lf 1827037) (lf 9150611997831264501844) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 666610812995141646) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3293467) (lf 738671708655091732) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 878304193596047406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472885) (lf 6420223629252828135454) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449960491) (lf 16577511494) (lf 7449960491) (lf 7449960491))) (node (node (lf 401423) (lf 3227993) (lf 90165859401764) (lf 401423)) (node (lf 59926672416805) (lf 1035945575126450262) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 9298023796645367906344) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132188991536) (lf 9127149576) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 828746454143238280) (lf 3309953) (lf 8707709976285125509168) (lf 828746454143238280)) (node (lf 91882494649641645491191848) (lf 7084324427007554584600) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 48934106603545) (lf 9298185932829023305780) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284664) (lf 7305703363693911605260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596055) (lf 783713205909569566) (lf 8707854103567829532742) (lf 6375596055)) (node (lf 3825541145) (lf 6420223628153316507676) (lf 3825541145) (lf 3825541145)) (node (lf 59930430972003) (lf 1117018059967430756) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358887615) (lf 738668407033200654) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 130851816718356) (lf 4765048839)) (node (lf 26940786647049) (lf 878307492533633076) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592303) (lf 9297969747952281223198) (lf 4362592303) (lf 4362592303)) (node (lf 68726792429645) (lf 135802974306374) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46731190542357) (lf 3309923) (lf 122056797306916) (lf 46731190542357)) (node (lf 130303739076749) (lf 1144039662764933220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 7084360466799689891884) (lf 1794243) (lf 1794243)) (node (lf 2056371) (lf 122054918258696) (lf 2056371) (lf 2056371))) (node (node (lf 120407194820755) (lf 954870333587488792) (lf 8191345257408394657840) (lf 120407194820755)) (node (lf 1466531) (lf 9371756720948718764056) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 9371972912422530613306) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 9395961868) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 253981) (lf 1116979578335592478) (lf 253981) (lf 253981)) (node (lf 67624059232299) (lf 8486276978811053899804) (lf 67624059232299) (lf 67624059232299)) (node (lf 1062977070778040484) (lf 9396215820) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889590897) (lf 96766553096206) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10268778631) (lf 3359031) (lf 96767358402586) (lf 10268778631)) (node (lf 128104984289445) (lf 102263910432826) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325167) (lf 9298113863140357341214) (lf 17114325167) (lf 17114325167)) (node (lf 138554371768492) (lf 8707493781512778776584) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 117108525703317) (lf 3260783) (lf 96762929217578) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 1144050657881211000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 9371909854331165917228) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 8117234002149041668108) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 756690508633669660) (lf 8781695117560772362300) (lf 51129237069837)) (node (lf 9002857885867424759972) (lf 8412670144302153367576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135028616763703452) (lf 9298122889031309770816) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768189) (lf 1071933684510818316) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1351717) (lf 1026913083346157608) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 7822230220953321111580) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 9530433550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124410560) (lf 9530179598) (lf 1157564759124410560) (lf 1157564759124410560)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 130851414065166) (lf 548869)) (node (lf 55528894308389) (lf 107213658914856) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860061) (lf 837755300114546716) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243941) (lf 98416223518740) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 106507) (lf 3391803) (lf 8781442897289941483546) (lf 106507)) (node (lf 128105521225897) (lf 1135014320964337722) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862567473) (lf 6420241649148895789096) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826438324327) (lf 6493893499862860808200) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 1044938474622779434) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 6346382606463792283672) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 1116987273641852972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 6493947545257412608012) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093878285) (lf 878297595318222876) (lf 127556637229126) (lf 4093878285)) (node (lf 466983) (lf 9371900836136794882072) (lf 466983) (lf 466983)) (node (lf 12913288357382577569822) (lf 1035933474928508992) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304224719037) (lf 9445723834631716569100) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597575) (lf 3178773) (lf 8781695092272004923406) (lf 1597575)) (node (lf 125906229469349) (lf 1026927928967725100) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187757) (lf 9150611967044938924060) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638257833) (lf 1112516663121346608) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154370575) (lf 3293511) (lf 8560181047596826542106) (lf 3154370575)) (node (lf 33538393350187) (lf 1144019867797536832) (lf 33538393350187) (lf 33538393350187)) (node (lf 1597507) (lf 7084387486198430908456) (lf 1597507) (lf 1597507)) (node (lf 62129856946225) (lf 8559955857719852957704) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429708439) (lf 3219847) (lf 129749620555818) (lf 14429708439)) (node (lf 62126769446959) (lf 9150296712871999160344) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721043) (lf 7084387492795500675124) (lf 52232775721043) (lf 52232775721043)) (node (lf 70926621024345) (lf 8707601870102859120652) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730829) (lf 107212853608476) (lf 129757271130206) (lf 121508719730829)) (node (lf 2023591) (lf 9372080980121890029592) (lf 2023591) (lf 2023591)) (node (lf 1859683) (lf 9298276022413756923988) (lf 1859683) (lf 1859683)) (node (lf 70927023726687) (lf 8559955861018387841038) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 792714904183635988) (lf 10000343173)) (node (lf 11342766243) (lf 1026927929101942830) (lf 11342766243) (lf 11342766243)) (node (lf 139100905971885) (lf 6641611579735509680158) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846266603) (lf 14899634270) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225005487863463944) (lf 3244381) (lf 8707655926492527198244) (lf 1225005487863463944)) (node (lf 59927477723173) (lf 1144031966183538774) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630345) (lf 1026913081534218280) (lf 1630345) (lf 1630345)) (node (lf 2023669) (lf 792708307113869320) (lf 2023669) (lf 2023669))) (node (node (lf 101165338624136) (lf 878294296514854936) (lf 127555160834096) (lf 101165338624136)) (node (lf 864788446912544936) (lf 774702706307989528) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248486494232) (lf 1144013269855240244) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 8389615675) (lf 8707655913298387664908) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 878304192522305566) (lf 1044957166320730200) (lf 105014032031887)) (node (lf 12416622745) (lf 8486258964412544385052) (lf 12416622745) (lf 12416622745)) (node (lf 13134604255219359170596) (lf 1135043453861691504) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 9445881521099734106302) (lf 738668410120208398) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3326251) (lf 8560280123490093989908) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 107214464221236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 110016824881924623630434348) (lf 1153051255569834092) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 83418980840616371656237074) (lf 3359079) (lf 891802892078989348) (lf 83418980840616371656237074)) (node (lf 1062952877965025420) (lf 1135033563021803622) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 128657491771530) (lf 7896071249239915102252) (lf 128657491771530) (lf 128657491771530)) (node (lf 2007157) (lf 9445795890026731372552) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 1035935126880305176) (lf 108864268189756) (lf 8043618171440365453450)) (node (lf 93091568025198314593337380) (lf 9150422813661565763608) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718556701) (lf 9298276008120105762874) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 130851279847436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362313753) (lf 1144021518340046878) (lf 4362313753) (lf 4362313753)) (node (lf 138001394393243) (lf 6862972507520915324956) (lf 138001394393243) (lf 138001394393243)) (node (lf 61029942616135) (lf 990890333708189708) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421467200) (lf 8560081961807954444302) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 8707754993589701623822) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1144021519011135528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221912093) (lf 7896071240443822080028) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454243881) (lf 16577151002) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155211) (lf 3309885) (lf 8117414153830718210074) (lf 1155211)) (node (lf 8560081976655523119240) (lf 954870336271843392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691421873) (lf 6862972514117985091624) (lf 106115691421873) (lf 106115691421873)) (node (lf 110621361578709332299202606) (lf 639585919782993928) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 14764703786) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 7822122132363240767512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672078421) (lf 9372080991117006307372) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443416757) (lf 8117261023746805940236) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 14764703832) (lf 51129237020685)) (node (lf 1515699) (lf 9371909843336049639448) (lf 1515699) (lf 1515699)) (node (lf 14967070879) (lf 1135012667536048192) (lf 14967070879) (lf 14967070879)) (node (lf 139104664527069) (lf 9445732841830971326476) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3293461) (lf 84672327663636) (lf 1335443)) (node (lf 125905692565637) (lf 1116987274916986924) (lf 125905692565637) (lf 125905692565637)) (node (lf 103916399665309) (lf 9150620974244193681436) (lf 103916399665309) (lf 103916399665309)) (node (lf 16712016041) (lf 16577429564) (lf 16712016041) (lf 16712016041))) (node (node (lf 95667109314694) (lf 3260747) (lf 8707863086577828479002) (lf 95667109314694)) (node (lf 24741897609229) (lf 1035944475614822484) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 8117261021547782684680) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 3539325) (lf 1044957166320730154) (lf 1677893641)) (node (lf 4362477613) (lf 8412471985918548705304) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 7896071253637961613364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 9395585036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282651873420) (lf 1135014318951071772) (lf 130857453863016) (lf 990895282651873420)) (node (lf 4362543157) (lf 6862900449926877265948) (lf 4362543157) (lf 4362543157)) (node (lf 15772459235) (lf 1035945569556414550) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634747998) (lf 6936669404126758780942) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 8117414150532183326740) (lf 11074183301)) (node (lf 11745419427) (lf 1116988374428614702) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808194401697964) (lf 783713204097630238) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 15838576691) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3162463) (lf 846766895805202468) (lf 10134659219)) (node (lf 97318390243469) (lf 1117018061242564708) (lf 97318390243469) (lf 97318390243469)) (node (lf 745549) (lf 9150620980841263448104) (lf 745549) (lf 745549)) (node (lf 2007219) (lf 8117414143935113560072) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 878297595049787416) (lf 8117459201921619902512) (lf 85232590831888008332066826)) (node (lf 105564995961000) (lf 7084360455804573614104) (lf 105564995961000) (lf 105564995961000)) (node (lf 6376087579) (lf 864793390553235514) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 7305757406889440149516) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592719) (lf 954870333990141982) (lf 8781695135152958406748) (lf 122608365592719)) (node (lf 16711688377) (lf 9371702679952213475356) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681061) (lf 846775145363636232) (lf 130307497681061) (lf 130307497681061)) (node (lf 2105473) (lf 792711602964348942) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 9445795896623801139220) (lf 13356032135)) (node (lf 97318121824421) (lf 864793392365174842) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575599) (lf 8486367051903113101342) (lf 12953575599) (lf 12953575599)) (node (lf 130307900350637) (lf 6051162634893771505672) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516071190675) (lf 3178861) (lf 1062939679261392932) (lf 99516071190675)) (node (lf 26941189349391) (lf 138547794247792) (lf 26941189349391) (lf 26941189349391)) (node (lf 6375989319) (lf 9298023798844391161900) (lf 6375989319) (lf 6375989319)) (node (lf 8121131061) (lf 78074720927756) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946378253) (lf 1116999920173121560) (lf 127555966140476) (lf 1946378253)) (node (lf 103916265447573) (lf 7896071238244798824472) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492372788570325020) (lf 954868681635692608) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 68726792364093) (lf 8560181039900245147660) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 878297596123529256) (lf 1335331) (lf 1335331)) (node (lf 1126003273486450842) (lf 8486285986010308657180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 131407277777123) (lf 1112511163147206668) (lf 131407277777123) (lf 131407277777123)) (node (lf 17249067257) (lf 103363622961166) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1062927584633487374) (lf 1106053)) (node (lf 99517145063587) (lf 878300894926897196) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570810925) (lf 7896161312436369653788) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500738601) (lf 11006828580) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3020136461) (lf 3408193) (lf 108861986488346) (lf 3020136461)) (node (lf 32438747504683) (lf 1026927930309902400) (lf 32438747504683) (lf 32438747504683)) (node (lf 141300197728433) (lf 8412499016312405999656) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203773452463) (lf 9445372551661757775880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838725143) (lf 3375481) (lf 15972810794) (lf 5838725143)) (node (lf 1071961176664227982) (lf 702645112269930520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 7896071250339426730030) (lf 121510330785941) (lf 121510330785941)) (node (lf 974951) (lf 8781343810401557757964) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 954870333855924252) (lf 15972810840) (lf 103914386186389)) (node (lf 2023609) (lf 9298185917435860516888) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 9372081002112122585152) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 9445795892225754628108) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3195163) (lf 8781343814799604269076) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1144008872681259052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021021) (lf 9298275991627431346204) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742819) (lf 1112516663926652988) (lf 7315742819) (lf 7315742819))) (node (node (lf 122893) (lf 3359063) (lf 792723697592254500) (lf 122893)) (node (lf 59926403964941) (lf 1144030866671910996) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027664488512300269574) (lf 8486367057400671240232) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 6936714436824497684488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 1071984262045827114) (lf 84628054252196339615170568)) (node (lf 62126769446953) (lf 9371702677753190219800) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553853078) (lf 954862084565925940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 1062926485121482764) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595983) (lf 878294296917508126) (lf 140753461313646) (lf 2080595983)) (node (lf 4362543145) (lf 711654510547943452) (lf 4362543145) (lf 4362543145)) (node (lf 15772442787) (lf 1035953266137808996) (lf 15772442787) (lf 15772442787)) (node (lf 141304358985967) (lf 8191048001141289992206) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 122055723565076) (lf 2617319431)) (node (lf 15503515783) (lf 1144009972192886830) (lf 15503515783) (lf 15503515783)) (node (lf 9298023808193998979228) (lf 8412526032412612132894) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129722662989) (lf 16577839214) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7748434236364146507923) (lf 3293535) (lf 108862657576996) (lf 7748434236364146507923)) (node (lf 130304007577741) (lf 1135032458745249859) (lf 130304007577741) (lf 130304007577741)) (node (lf 876611) (lf 7084333445201925619756) (lf 876611) (lf 876611)) (node (lf 2023603) (lf 108860778528776) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 864774700667502616) (lf 1044931877553242160) (lf 102815008792731)) (node (lf 417811) (lf 810731503327019032) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 8486529196882861523002) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8781496932788888633356) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552459918) (lf 1035935127282958366) (lf 9445795937305731367006) (lf 999903581552459918)) (node (lf 9150449853405299277976) (lf 7084324429206577840156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 1112492471449255948) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 990869989521440782) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2751668233) (lf 3424565) (lf 10335109146) (lf 2751668233)) (node (lf 128104984289447) (lf 1026922978950807610) (lf 128104984289447) (lf 128104984289447)) (node (lf 12819325087) (lf 9371810767442782191646) (lf 12819325087) (lf 12819325087)) (node (lf 130307833233580) (lf 76974940848136) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283283) (lf 3342701) (lf 9445795905419894161444) (lf 117110136283283)) (node (lf 61026049810447) (lf 1135043454868357240) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989263) (lf 9371900847131911159852) (lf 6375989263) (lf 6375989263)) (node (lf 7852564565) (lf 6936642381429482881036) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025429) (lf 1144021517937393688) (lf 891816086218522684) (lf 33537051025429)) (node (lf 134702859460757) (lf 9298023787849274884120) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353237) (lf 8412679173491640680512) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792886373586534460) (lf 999876089399148556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15235063971) (lf 878307491728326696) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026797) (lf 9371729701549977747484) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143526567) (lf 1153057303689166860) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751809) (lf 8560136005003482988558) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 8707854072781503954958) (lf 1597573)) (node (lf 125906229436579) (lf 878307491996762156) (lf 125906229436579) (lf 125906229436579)) (node (lf 95509714830349899919622172) (lf 9298113862040845713436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15638257893) (lf 16576610346) (lf 15638257893) (lf 15638257893))) (node (node (lf 94567463469188) (lf 3162439) (lf 127553684439066) (lf 94567463469188)) (node (lf 90068884532266470469812234) (lf 1116998270033264704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1153027620231151800) (lf 9371729708147047514152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139654017630382) (lf 6936642379230459625480) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14429659287) (lf 3473785) (lf 1044943972181000234) (lf 14429659287)) (node (lf 62125695688749) (lf 6641539518842936737816) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154714497172) (lf 963865985285799982) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023655) (lf 6936714439023520940044) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 1026927927893983260) (lf 129757136912476) (lf 121508719730843)) (node (lf 1564839) (lf 1134990677303492632) (lf 1564839) (lf 1564839)) (node (lf 17248805085) (lf 9298185950421209350228) (lf 17248805085) (lf 17248805085)) (node (lf 9335178535360133824700) (lf 6493920524759159963662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3326235) (lf 8117306064141126238228) (lf 1409392645)) (node (lf 1368103) (lf 864786795295408174) (lf 1368103) (lf 1368103)) (node (lf 106115557073053) (lf 6862945487022662680606) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181459499) (lf 1466456) (lf 7181459499) (lf 7181459499))) (node (node (lf 106505) (lf 3277145) (lf 990882084149346340) (lf 106505)) (node (lf 33538393350157) (lf 117657073221718) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503777927) (lf 9298113868637915480104) (lf 15503777927) (lf 15503777927)) (node (lf 1007733) (lf 990866690986557448) (lf 1007733) (lf 1007733))) (node (node (lf 84122707067016) (lf 702645114081869848) (lf 108863462883376) (lf 84122707067016)) (node (lf 97318524526761) (lf 7822194189957278826520) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882073) (lf 9371972909123995729972) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 792710506137124876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228112399) (lf 878297595452440606) (lf 9445723866517553774662) (lf 4228112399)) (node (lf 8120639529) (lf 6862945485923151052828) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 1135032458745348196) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358756543) (lf 6493992582353198022670) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 140747421515796) (lf 9597689991)) (node (lf 57727649128485) (lf 954870335466537012) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592287) (lf 9371756724247253647390) (lf 4362592287) (lf 4362592287)) (node (lf 68726792429613) (lf 1112519963132674118) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801155093) (lf 3375461) (lf 127554355527716) (lf 46732801155093)) (node (lf 130304812884109) (lf 126453166243942) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 9297969755648862617644) (lf 1925315) (lf 1925315)) (node (lf 1859795) (lf 127552476479496) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 963853888912556043) (lf 8707863098672456384560) (lf 120409073901723)) (node (lf 1466515) (lf 7822257240352062128152) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1035930176393625658) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701))) (node (node (lf 253977) (lf 1116999920575774750) (lf 253977) (lf 253977)) (node (lf 34638576050203) (lf 774704905331245084) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099005867797004452) (lf 16577036300) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590849) (lf 7305703364793423233038) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10268778629) (lf 3408183) (lf 792718202718519322) (lf 10268778629)) (node (lf 101716168319113) (lf 107214866874426) (lf 101716168319113) (lf 101716168319113)) (node (lf 17114325151) (lf 8412679154799943008286) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 5460875831733246869512) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 3285391) (lf 990888681219162154) (lf 99516071190661)) (node (lf 97318524477583) (lf 1144052853146370172) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 1026915280557473836) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 8559955859918876213260) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569883) (lf 878294296783290396) (lf 9445777904215524180028) (lf 51131384569883)) (node (lf 9002857885867424759956) (lf 8486457120597125791768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 8486529200181396406336) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 1152998479011446796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 55528088969251) (lf 1026927928699289640) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 810733702350274588) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076843046387410583718) (lf 16577052686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227907) (lf 120955809267726) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p40176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27644dc86790cb63d1c05b8fe8a5c3024c04792e11e0e062484043e386aa052c1f152dd86aa0f8a96cc0930122074c2d0929d11361d7c7a5891b10662a6a579c09301220e541c881d09237024c04892d89137226c7a587e10faa246c94e8af29237226c7a587e103c6276244dc1e325ba024c04780910f9e16840e992e31136279448d892f091a0fcc20981af12f124be04980910b42074c1db83af07760ee44da89c113ba250c381862f0bc5246e3a28715012602442d081d325c61f3c44a893312621ec433f8311137a1a144ec489ba5c61f3c047887b0fde27144ec89dd0e8e0fec38983bb0dd2123444c889b123a227448d892f0e561dc430c86130c9e196c4da89d313724b9611282e4a5c7116c23089c510f62792970c16f02e63d0296fc93312614b762ce92dd2106168c96f5083812602449709083036e3f92970c093012206ec0e08faca5bf3d2c3f089d8a5bb024c048859d03a54b6e2a781c3029d3fb61d084a29e9702447f6808f016e3d2a96cc47109460e540e852d7829e47f440a45238c5e148a96ac4fd0a694b4e23d830d074a0742968c1e303d6250a43bc91d10ed4b3e06f8368910b24cc44242f585ea21f24bac249061a0e44146496d92da1f644ba52cda59a26440f18978a59b07740f489c8a597024c218925aa59309342ff52bb88de4aea963c3a102794b1677c816f205d4b0e2e586e4a583037c82c52bfa5120da293ac71b07a649d295ec44b035d4aee124834306194ae638d862b0e754ade38d9274a56b11c425152b38db61e6a45bc47d0d3514be38986ed0a5e1cbc95288b6a4070e349018852a5631c241c052998fba28aa43dc4792531202e405887a86d30d4c1b452af8e3a1d2c3e248818482220245ac92d11694ab64c887e313454aae049809103a6046c2ca81d1136211c43ec89909013024c047843b035104de4048136a4e715ec93952a986b210f41e1870906fd49ce049808f24e54a9e4e487e313b14a964998916a5474a8c3ef87dd15354a8e57787e315454a461df871325214a86947826a90b3242c42c529f89460e4c186529d8126024494dc59503a54a66049929786b61d5c1f8529591324a4e48e891a92431c143cd4881814e2202404c80912410e0e1ac8382a4ff024c1ad927ea52309ac397928f90b2242c48f528d86b20f0c1bf528b877e1c4c1a986ef04061cbc1b3928990ea24620ebc11b08e207420e9c1d30742075a943c7090f354a16405889aa50742ac0b78f82a50316b42ec527f88da0fa293ec71b0dfe49ec1c9873a921f1c6c38183c90e752036406890f0d8949ee2d685fea4f3225c43ac92d10e949de3ab87c890fb203443e838c90af247442b48e79266239a93ac6fd0e7524264858908a4e7110c0d752718dba0eaa937c70d070149b63a5879705aa1e6a419c8330fc21f4c553483395461f6c57f4809901220ca935c35b0e3a1d5c3724a15942a08141018a60942b28941038a14a4d30d641be438186b20e02933d1490ece450a85bc08f216e4996931910105923caa931c2af05623d1a57dcaf715f61f5454f50f9859643e21f0c35507c142de0478f1da18e3c7415b90b6a4c3239c49988529d8713b415b863b0ccd3aee3a587c69d6b0c4c7378e7d056239c2737c31305920abc7614313811e39bc75a82b71d750c46188839f0625497e0fa8258905b23fc416525d89fa147a3d0c55702c50dee1ac837a8f3b1e84364879ca4b70d6c3a883eea4b30eec1da8ca0a4af1c6c37f92308bb71c143cf86d90bb549561ad83e8a4a71c6c929522b8e0e1e7a658c38d240622522f1c71b2455177638f82510b6a17f2252ccbb196614ec65841478bba1b2c2f1413f828e0e5409f44a1894a0e44250525387a61c0439f525187a205141d28290a49f0e441cf8290a49b36346e387d51b91492e38585d8a4931fcc23987c8a48f0f441495245809a4882921c0fd2483023c025809ca47f0f340a2523d8932124c1d5409f811e0b74026809ea4770e7c24e52398096068c04e5237879e1d02440c2fd071a21ac48e8880a46b1c6c291c3d30e81147628e86cd0a4548ce36486db0a3521b606280bf1dd90a56485886c851f0a3c1c98294a4630f4c39f522f8206147a916c3d50e8148ae1ea873ea4532e945c7853b170d489e04880aea44b09542d685fca4471bfc39c5221811e027a14dc08d0535487e492885ca43b0f0c24f521b859e027a464c81b10cb23fc4644805900a219290cc0330056485e32184e6a42b15cc33a484f91b2213a909c5590dc948460c9856ca41f11ec1d5520d8c8619da42fc92710bd2086410885ea417157427352098c7a0bc414d52078dfa1cf244fc92d12212126492889e902321244938810a40b0e344399203926621f2900c85d124a20528fcc47f0e9647e28ffc2d10ced47f649288349043249c41051fb91ea236440e484b922a212a297c4fb0a5d47e638e85950fd61f2207cc0ed01f200d28fbc71f049a0eaa8fac4790eae0fb28f9c6f70cb247a210cc219045200d28f8c3cd028147be38e869723db095430142f98d06091417c4ccfa3da370c30a8ccea3db181c3058cd0a3d709342fe51e98c0e16a42e151e7875e0d4c104840906cd479608f8532a3c70a1c13b83aa80db01b426151e1875e0fd424651df8b5217b2111c215044600d2394c7130e5147761d783b916b1) (ReplayFast.packedGroup 6 0x7ea056c09101590276047809c9e971c848f245318e4214c229cc7210a7114ce39085328a6f1c8429b46d78dae3d2a92bc62b24ad4cf6346858711fb23f446ac8ff11a94b5e043817501924b5c04c4dc98f4e3722997c555265d4cee29584db096e22ac49388a0a6730bfc1d5490191b2240299bc0870c760adc54653358f4e1a32930c3070d35227e03080630755186e2f3861a90ff498413348139126204a1c6c76f0ad908f61c686c5113e21fa11ac23d003a08d2057c09100d20c24057533389fe158a998c1c507554cbe2a986e4a65b2a9c334532b900a20f2441c38d113a220a41bc927106d4ca61e5849aa60302442ae81c926013c269938f0902e63d4a993c16f0312423a990c2c32641205e4938816a64b12bc2735323a2d61d9c8ba532185563cb283fc09320fd47d61ad91f4a6034c040b1531f8eaa0fa298ec76f0ccd4c6e02f804701094c663de830b0d394c5e7bb87271f114c561e692f902790fb61ad847707d94c4e0c3817103163c3a916c71b24594c461ad83eca0431da43b7902087d70d6c1f5530f8dca4bac25884e6a61b097c19e4835906a039449288268a6b1c8429a48eb923a23aa985c4fd0dc94c2613f813b0109244648886c4a60f012c0ca80d1021d4c1608d847b03a14c0e0128236a603008c0564c0f8a7e303a97fcc7503be2dda91cc08f24714bc641a92f103d94bf68fe888aa5f7009c2734829924e20a297cc3a109354bde08d923ea5eb0924187482b922a20aa979c03f1eb54bc64928840a5df017c913484591262112976d2eb09cd4b5639092d4a5d7192c32486e48163024405852e984720dc41d552e78192038a971c03109cd4b8636586d90f3d4b663dd869ca5a71d441f552d189621b9295ec3db083d4aae1e6849a90bb2174492888aa54f23cc20f888d91fe223240fc893103d4a963db869c908723fc42148c5924e2312951c6cf0f3d4a7e47988650ad9420e0479082a53b062c2b65277812603443d052078122420e02f80aca0ff03442ae81629fc71c8438e859a9e970e6c37085fc907723fc41d4f2b8efa1e1c3724aff8b7e436257dc667154f295c4654aa386be0d7401a4a9fa3f6199a47ac8d911ea199a54dc24323bd2a36276803f013247ec3324a5791b223d2529c3d10289293e09185328f931c7423c927687d31c743e4437d86b610b41bf837d07d2013c10d80d1006928fe3a287150fa61a143d84a3786b203ec1e3837e93cb024c4b6c35b12d9278654287df1501271657d89c515461f4455349c58fb21f7c57f49bda5462a7c57b87e115d525c6049809103a522ce45984da92db11dc1f4473d8e361cf24abc9571379253604892ba8a471c6c29147418e361d02498c931131a10144c04931880e106c50c491b92f2029c4c2486d861a095434c4833929a20cc436896d126227842d0891a92db253441987f91236128494f8441085626f4795895793720a5c4e2494d92ae07744a64957a10620cc4ab85a1253d255e419886d24e6294c79585a1094210fc2148a33052e2a124a6c83310da26b479587f909424a7c220842b130a260414b898c926321b4049809103a62a32497d2a5126120ce4ab886d106624bc0f58970925f20cc4ab892f012602440e98af3129a25b42d08f4a92db1f3c4e681eb12d9273638d9206906724bc049809103a6253443685a11e9627344198aee939b024c048892f03a6167497085a11e96046c0e884770746255c4e0894d011e276479589cd0fb24aac52b8a89035e0a5c2258a36939b024c0478a4f150226a414b81af089628ba4abc92f1382024c04881d310da023c5518a3f139a255c08d81d108ee29bc795859d052e4b8450e92bd1321273649789c1147e21b455180930122074c0478f2b03ca16744c881af089610dc50e829714dd2706049809125a524be4a6886d09c624bc7a589c11546272455390830b361c840ef895713b22a7c3eb8a9a93833d2c43681e313ca27843ec89dd0e362764968492f925e27242d09082925f4b443e7886d0126023c2d085a321064b8449789e125c625e43fa81ab035e277406c80fd01f60fcc4e689c1091a1bb4548d27906d1253694e8fe3253a21b44a687eb0b422a3684189e0929b253494e886d151a078c4f04a8d9e964a7438e89d9151a4a9c4ee4a8d83c6253694e871d10da024c0478aa313921fac841859113b22534548859d153e14ec9708a8d132203f40d54fe3a5a2255c0ef89c893b30f5490349b58b5a492a44dc093012211c409381d090db21b44da908313b23d2c44d875f09ca024c047802b003216749708991035e06ac0ef895701f64a8c54d8a9f10661c6c916852310f618a411c844f1ce719d4172494d812602447f081b720fd21b64ec886d094611cc25089b52106024c04781dd0b3a25340db80b71e0d25367a5875f01223f8c3b38fe9129a26c43e989a2929b139421f867890db276494f89b5011e00640108091079a0f2c0ef8085129a029c4368e86936b4b644ec889b13924a7c4de84a11e961d7c2718f2b136a128c1d083a308e611b44f289c50fa20a5c4ee89b9087e25e40f292e1128615f439e8519028126d60478019004202441e683cb128626d404280771ce602dc743529f812211bc94f4f2b811e02447e780b71e55276696c889b0ebe1394049808f012216842d1908325c227244bc81af087e)) (q (ReplayFast.packedGroup 6 0x19f433b874d2735510e1649108a8834d942a593f2a87f1b7c326543d85da02c2403c0c90a9a201a428c85111ed50ee9528635115950e60f8820ea6d703249b552ed895a4bb2a1bc55d03b150d6321869ca86723e4345507f839241faa0dc70d283550c606783aaa85f4fac19f811b26354b4e96988a8a85b0fac3ac84e6a8574e2c2c254298ea24c42a05c08b0c7622cc41f886728154e36278938ca84f4ce4a12c1cd0159508e011810ca84320dc42f940ba816053aa0fc63b100122b645188aca83b012c0ca809ca83708b493454198c7622aaa0bd08308f64bbaa0ac1cf2105504e31d829aa8231c2c372540f835a0272a06c0452811502e007829aa813067404e54078ece15baa02c3b50e55500e06493c8a8031d5c23c87c6a7ff11dc0b353fd8392420a9fdc8d90ee14fe616b9220a7ef120c0f64cb1996212329fac2f710414fce43284daa7e3228c41c53eb80be4ce449e93eaa7df07140e3893d27db0eac9f5c13b26354fa60938536a69715349e491fd26954f9e27a8800a7ab017c9ea93d8a7cb05bc2a781bb0b0a234446988371146053c00484b6a67302b499c9226a7c7141c37253e1878e0dfa418c83111994f7e23a83eaa7bb0c2418583aaa7b7145c9ce53d980be486a9ebc1cd039e0eaa9eac0ad244e04ec09c933988f64ce2281c5030a694f4e0cc93d181a2059a9e7c4e702ce1d641f553cd843e00d29e5c39103a94f260dd854f029d4f1e31e829aa78b019c03483aaa54b13c49525331838e4cc243fc24310fe24529e1c4790eae0faa9e0c02504714ee628893b8a77f04e41d553bd85460a6a9ddc0c901c94ee609880e4a76f1e3c28c857ca76b190c905c09324154ece1e38144a763011404e53af900a200a9d6c2dd009a026a9d5c2d701414ea64158838a70f1c0c9c353a78a564e7a9d2c21700694e8e083870f02114e862f284c2a73f13c42f384b4a73b191c9cdc6450dc94e6608381090e1e49a29cbc70d07054e5611982370bae0dfa9c9c8a3118d4e4629584b6a68718f40f89342a71f4cbc372864709cd4e1604886430ba64e129c6c63d11554e2e45588d0a7131b7c299538787921cf2088c02f046d042e088801b02154e162dc9380a707157c37248e991d2233c2e153818cea4c963c7877f265e4c94372537f88ea224a8ffc64323fd4df6402882ea6f71a2c47c88fb10be228c4719379801612e29bbc7850dc91e263c48674a6eb1d2c3e6537388f21d5c3e652c38ba24b0a9b8c5ad0bf913f627e8532a6df0114910536d9076136a9b5c54f26d322cc41f814ea6cf15340a953658a9615a29b1c5d30ced4d862c2935f91aa22929aec7070f35203e424880ea6b70134167809aa6b303240bc814e87db1d6c1f653578242049401a53558192053a9a9c3eb11261b6c364851f0af92086054882105354d4638585e0a69f07c414d48078c7607c440388b2a69b22c4463420184020a6a9a5c8c30ad14d2644f80848403219c45940e981d20804403534785d20d429a2c7cd0ff916e60fb85b8a6870bdc14d5341910e225a99fc62f0ff94b6e0fa8034a5af063c01f8098a5a7240434552c9a3fa15340a7801110014ae60648152a54b179c25c526389721a2c917c901114d486e024827b010948260688162a3c30c1c91345cda3c60d3a2dcc5cd0bde16e28efc30701612a6e03580b2951b0a8c1a8493d84ea0a141d5493380d602b2496c087151924ae01f92d6924f0b04990452f8a7614ba492c64b2549247604592da922b1c5c54d4913854a498a488c70f245d242e047921a8533023414c429f811a0a7a47fc71723bd17b638b85ec85430234150429d811a0a72471c08d24110f961aa83e48e5b1c4c396472b8e261caa397c7130e5d1ece38a87b28f6b1c543da47af8e2a1eba3d8c7150f6112ee25484ba829b022c0a641538116054a0a8c08b02a112d625484b4897312a425c414f8116053a1b3c35306cd0dae1a9836a8153022405444b7895212da44ec45b23c10266043809891270d6c969486f913a21ba42dc89d10b51b1648e86c4900f224c403489191262242433c89310cd21464498850907f224c41f4831912620c2455c9271155238648588e2904b242c41248dd925a244246cc92d1255233e49688e0910f24b44434869926621a22d5c8d90b5522fe46c893c911f236444748bd91fe22fa3ffc9150ffd22c648a88bc914724544514801924a2002457c925119d1b1648986c48b5723742d544db915e136a456c8ad09b522ae45584da915322c426d48019152136a00ac8010029201e40380149007200c00a47ff8ffe00524ecc71b13b128fe2348a3ea4fb1c7c9644a4f8a06293a75dc71d1d7549ee1e992b88c3b187493e52598e3e49ea924c71d24911e8604987a0a46f0efc92c52238e36488a918c71b246d489638d9230a3db1c7c9124165812605920b0c09302c1059e049816682d3024c0b444c3895a130a059c091016501b6256806c8f8b1c743e251dd877647721f8c35b07e10fbe1ad83ee8f9b1c743e647c78e3a1f1a0b1c09302c5141e25785068143023c050409b811e026a39fc71b0e7d1cee38d873a8e731c6c39c47cb8e3a1f2a06bc35f01ad0dfe1ac837e8bff1c7c2ff51eb8e3e47b2301c71f0c0517ee38f85faa3cf1be48f351e58e3e47aa2fec71f0bf9180638f86008b7312c42dc41fb86ba) (q (ReplayFast.packedGroup 6 0x3ec23d847f03a616747f9816f132226c405b9587135a1f542d090189fe7139404780911e623bc47ba8173130a0bdc34e8f7c9373255c07d810309c6023c048957f1fe63cc477881b712f205c40b98f511eea0dcc2be8f230f2a111c7bd82b113713fceabf895701f60f1c048958502de560c4bc91290b3a168480890192b0e26b43b58ff306ee0dcc39e8fc713520abc3ef9588ab0f255c07d8091259626341ed8ff306e6111cac38fc6ab13260421c8990ab0f0abc4c0557f8122024c7d9808f2af302dc786495792ae55e41e38141023655fcac18361025a55e44ab83c702820e8408d957f2b0e561427280911f4600fc0648175259a038c4bc92a9105a44a440d95750b42405c24f82d50cf1561e048958301863f82ac2c0911faa560e0b79581836e25e2abfc093012255fa4abd57901260244abe89572aff02dc7d9557d8126023c0d4557b816e3f524abc445085e10ec22483c70126023c0a0813f035655ec08d8956a25306dc0dd901292af02442d184cb121e26f480c9129036e255aabdc091028204fc1d083a52af555e61e38093011e024477d8f311de23c34abc8141027e0e841d2811b02da06dc4bc843b085e11144ab957b861a020c1a85579811e024c7868f311df60f1c1bf8f510d920f6c0bb83ef03522632abbc7950cf155d615b957389da0262ab8c4ad095e53e2ab7c3a5061d55b6291922d010955ae21f84a0aad3069cab048e383e2238a02bc7930dc9015602a805685030db41408232aac30134ab05567809a0b649105565809a0272ab1c54d07b654e4007951c8d43137c350556185b2026aa9ec4872a79520e31e9482aabf0f440a283a5051555761e3837aaab718f40f882af0d16240c14d55598a224652aabc05b254905360a681e1083955562888542aaa7137c01a5551860e51daaa7c2c5013155363818a36aa9744547b282b322e14c0e00b9302aa3713c4a8d55498d16240e4338902aa8f081c87055458b5a17eaaa1c0b7200955061579114901f203c03c553f8a9a06dc0a8553d8ed6107a26bc4d50022135ca9c83db107a54ee402829eaa730f6c0bf8152aa6f0f141bd553586e608ca83fc19720fd54ce13881f5046554c60678139021954be2eb85cf0dc94cf6056922703660bb499e552d876a0daa132c3bd00ee0992441c35508ca220aa95c4410f394b8e049856107ce4b8aa94c237046a07dca93c3750dc922a6045863b056a0f6c26d88a9107620140a9800f2929549616f80a0aa4701642959361096d54862a68173029d547e0c5854b09d20e32a8ed1fd243e054414c81b32879546e02c84b8aa3311bc1875517824e14caa8ac0d50a0d544e3c5867caa23125413c8350aa1f0ed4396550d839205a202bc05710f9542e1339509a51e1cbaa83c47329f55416103945984ce51641b554ff88e207541ca849ea9d753aca7f80dd01b634b2a7fd4ff1619540e25684e6aa0304bc584c365161153fe5a780e116d953f60c1905aa9f70f3424f54f9823e14d2a7bc3a107220512a7ac8cf12314b8e9718166a783005c9e054f3a47204fa963c3cd258e127aa78d28906d553be0178238a9db4f040425423808e508c04254a389e6528aa75cb0d17f6037c60654e9867e489aa73c7950f261762a72c5770e0e1e5aa71c59508fe1f2aa70cfc3200a16fc8014101834e026a078c10101e200d2a6fc1f509ba138c02480630069103e20784150806349a66dccdb19ba2f4c1fa8bd699bb336c1fc83ff19b933961658ce499c30b44a364cdb97aa336c2058ce0a9bb0acc15f90f9220152dea5b8f3c99df0b2415b90b899cb0acc16290c099bf53746778cdf07ea3392a6ed4dd19c2100466e54dd87f6103466d50f9856e43e2a67d04502ee41f20edc11b03b519ae08194ce8233047408c80348cc7198c268866aa9b716fc7b154d986ca3e82a6bc25f04ba3a9aa6ac5cb265d534e0918034a9a317d426154cf8e1e0e02a66c121006902a602d84f301512d2e5a58b470caa2d0aa65c4e10ce950163779404a9934a4c48354c78c2230b2a62c8851251530e27094c18e3e1c7434c54bf809e041aa5ec5bf1c2952ee30f9258a863013c085810906b250c2a5cc5ef265d52de7a1852b1e7d52d60e49206a8330234a0c54b380b612e2a58c04527f152be0b3945702c552b60d394ab85a60282a54c63d09da1a9415b868d0132529e40f8902953f13b454f8098a94b14aca51c05b096d4d662a69358a94314449b2549f907e2332a4ec8150131526e277852b27c952661c98142a92f04ec1b78106a92b18ec14f549380be4782912c62f2449524612a85fca91f00d4551824f0755483e36e86d104aa483aa46c74d0e9e139aa45c3d50289522623487b0a90f182447f5485802e009411d548385e20a72a40c6fd244951fe3a587eb0f2d51f6377872ea8f71d2496e54798876127aa3bc06b244d51d63a287b0a8e71b1c36a851ea8e3112451b546f8e1228daa36c6430cf151ae3a583e8a8d3152c2b654678aa2139aa1dc4a9287551963dd869ea8c711fc3e654618a0e4e6aa2fc80128bb23bc333490b809a242aa2dc6430ce9516642c8878a7ff4ffc904545384ce514c2e1545788ee224aa2ac4e10ced514e4678854a8a3019c91e544f8e564a54246544d8096068c04d544b832a4822a24c55702cd511e0be854d0ad1511638d8630a737) (ReplayFast.packedGroup 6 0x243244dc7f513b2226a4a9c3f514c21c24ac28acf07ea0fe4530899d0b3e0e0ca37810512c61504555431383ae1394049808f06260d1416a8a950cea07a4ac9899c8627075c272867683af075c1898a95129a078c0f589d312c6046c529827b051207ac4b1880981064942189c809011e00ac00c8a451512289411d8953216e125c565831315020a249188acf15720b241588f390d5e3cd255cc08f15720abc7bd8f970e4e3e4255cd139224e1c9c89a4a81950202fc7374a819502023c0488e7d01763bd2540c08f01220b241588eeb017639c2189c08f01222a047748f271e5202ec35783130512437a544c345129b25344194a4581224aec522808f24fe29dc544834505cd2a26530808f00560064512823b052e0ff485c94431e59202604883c515122a5495d9011148a29dc55c9579101228944e9829708e2127c3fc8acb15aa196c20291089573404453b8091257629140478439087a10ec5128ad5133a025c14b8f370cb62b2a544c3c503c607ac0f489d312c626744e4c11b12e303ec0a0426581f606a20ebc1d704ca2a544b881e313a525c6049809112e229dc23b81d102362a224b8c08f03ae00ac00c8265152a272411c82e907e629844b8857f15e627f41db83350126024422d8a8902362bbc0e88141028a291423f80d900e6090456d8ab9113a1f3c3ec87d5159e276456a4ab99132225443b885725be0da413595950dde18143e78741159d2a260eb826511362a524e4caf31136046c0a080fb03d2267244dc1eb12c509964fe8093011e00ac00c8091139207f411c843920220b9c53b831906820d54522824108c620244e9889b08e2074455c811302361c644b183bd24060992404c1df03ba20244b149c9811e0b94174848f087e26744e48a1583ba274a4e4c0930122074408d81e512c5075e4fe809300560064048823713922a2450a81d713a528565128093011e024450a8a811dd206dc7814a15942a0774404c99d01f62022577c09301224c12544ca2512a60064015823706a242da540c091016e3f2c15b8fbc94fb15344954a6f8dde543a517c27b046d287637e873894331a143ed8749291127ce23e87ca93cb1f544f0c7450f6527265128963011e00ac00c802113fa08dc04280771d69271623a83f0929b2b2c194833b067225324c8c4750d39255e9c392350471254e18e832f065625365228a95129a27f24a4c6fd24d9250e049843524b521ee44a92df0f61201e02188068b3f024c047809106c255fc7988ef11e1a2bbc2cf816b12860f6c43d82ef053a222c242841c90f7023cabf8f3101263c344a183db0b3e2bbc79f89491efe4e1c4a9895710f64b2c4e24957943229bc54089e10fb21c24544857b24d9254e047957f1e62024c786894307b60fcc5778957003200848088a1912a655e44f980851cf10a7690f91fd053a0a6426c800f02a525264a183f3011e024c2cf85a3035d250e4ab8aef0b3e023cabf8f51088a252421d81eb1439167e577808f012655fc78680911de23cc44ab859f130224fc4a18f51087207ac4c8494387e60f6c4c689e52b01167e2cf8aef2afe255c047894313923d44223894903ce28724e4c59f011e024cabf8f0d12ae0064014817702fe3becac18f749287167c04780932afe3c344ab8019005210f49548f51021205fc2bb8f748b3f023cabf8a7d1efe28bc04780932afe3c340488ef112ae05cc0db8f750b3e25c44e481e7128528be047957f01263c347bf81711ea22bbc4ab90110ff610e45198949145e28641e086e90e8e05cc396877311b2246253ecaef011e024cabf8f0d1e621f3c9c389bd20223fcc21c8f5107b629f454087dd15093fce5199299145d39e603b8e7895df55fc04795871fe63bec0498f0d15de3dfc9c3958f255211240b692acab1f2bbc9c3957f011e3dfcac78f7b2b0e3fcc77d80931e1a26f421d816d2b352bbeacc9587011e55fc798958f1ef60aac79f84971fe60a8cace8aef0cbe5644565559dab0e023cabf958f1ef6566479882ab1e7e125c7f982a30cb61964ac88ad4ab37268c32d89acab33561c047957f1e62563c7bd82ab1e7e125c0498f0d1fe63bec15184490f1a3dd40bc89a30cb22674ac8d59106a1563eac382a309ca19e43c593872afe023c7bf95871fe63bec15180931e1a139433c92a908921e5495681791ee9561e7f982a3011e024cabf8f0d1e6213947a882ad056a0f6c7918f7b26c63de433c86770e124b2cac895872b3a29f27f9c08f2afe3cc4acd8f7b2b320a8c27286792b3e3d447f98449087a563c7bf559f89ca0a8c047957f1e62566c7bd867925961c2433b80931e1a0ab41ed8f2314fa4d8c1138f792b0e56764f986191501566e15a82b11e460dcc7a855998546023c049957f1e1a3cc4272817302e23dd47a883731e460ac4abb8f7aab2f0e9418b55958e921eca854c1c12151564e2bd81aeab230f1438682270701563e4c889a30fc64e1c4d4558d8e06561aac5c471093d56261e4837eab0f0f2439f558587921c0c93455838aee0422abfc0b701223ff2956d2ad135155ee1f48698aaf3139404783c504420ba4934870d0e1219d2808c42524fd3fce27289b98f1619e24abc093011e02444ab95791f65255e4dc811b12ae03ec049809103a6074423d847f0b3a3fcc80880912af540464dc80930122046c0e8847112ae)))) (q (q (ReplayFast.packedGroup 6 0x590e30b8c24ac830954300563f87860eaaa54c7a72951430615d82a9218158f6a618fe2ac7751dc12a8f96ac7348cc9155637826605e4072563581a6146ab19c1b312650dc61b8810aac630bc431e81f10401507e046941eac5f1dbc0bf856cac5b0f6c5ea562b879e18c2b14c46f09394b9e0b8812f06ca4b9ab13c05915552bbe31a8aeeac4b17bc34c56238c6a13c4400545f85821dbca2f562188e61f2aab1c17f2ac5587e3ac83eeac3b06ec2a78586ac3717e4261561982e2585e1ed95a0ac2b03440ea53e7811a4f9aafec04d2bf94a9e24392a68ccf18d433347358e6a18c29e8c19527a123a62d488e90bd9584e3cf87fcac230ce454e560f8a963fe2b06c1c912654e2e045938aa97f04eca5f538b8a9e4e2c2c2560b888a08e2ab7c3a12add4dae045936aac1311c421f849aac0f15341005605881a2b3ab01c1ef28255806947872aabff0d641ae8238abfb0b64afa55fb92ca07ac54b55f984420f14222837aa5134a249fb55f7834e0b8aafac1a1013557ce41b9520abe30d641ae86cf0dc2176411c55ef873e0752138c27f04e20eaaaf2c5190dc94c260cb8166839b073498495e4abdb14ac2c255eb82360eaaa5fc371297d57a609c80cf0255056e090815aabcf18ec158934eabcb548c0ea55e388ea0c3a0e6c04900be0734af153098092017c9849330abc74c241d555e186162a6aac9c1c92b2605a29aac16d26a915a62a68568abbf18eca1c95dd90a219a2a2fc6350d4e517a953c2c10d661da495386669123224447b55db86e6113a2b4c1730ad157669f9951eabaf39e4aeac8c32a3d574e2ab857ca4bf17cc92f4835825e3b540b680c91069520e153817107b6520c99595a08b0b06ec2a78584aba3547c3b78afa915305c445455cf8916346aae6c0d1032e52faa15c54b28553e5e4998f9728ed572e238849a82b711dc0ad81d4ab93066c0ea55c7832a2b2a9e9c55727a55716048805f00922a8aae1c05f00d61332ae0c303016211c41a65033830205bc0c49032a79b08c49e6411180360442adfc35906ba08eaaded1eb098a17f2addd59d02ce03549ce5581836256040d755b991920262a12c067284956de2a6817d0ad956d62708678ab6701a499c55b1860602c2ad7c71f0e4256b603584c2831b05ec0c68e98ab570b543ca867cab535334a3b830305fe24cc256805f0122011ca91931b154604ec9f595790e3e130aa66c081050a0a24a3b830305fe24cc256949300be0244551957909861c7c2ee94ccab4f0b54abb53c783e24f1a9f3c54b0c7a4f9aad2c05925490db613c836cab47017ca1355a18a9e06ec0a8559f86b20d6c22a559d86be0d6c0b3559b8242046ca5f5599815a071499c5595839202b2ac9c0230159564613f8084ab1f03440cb804f06e6043a9c1c5612705561e3938546ab07007c019823286db0db411a558181a205a2abfc70d24d155f636486d90bbd55e63908127075554fe227815708ad54e63c5946aa88b1c7ca22553586960d341e58290a66b13d499a4dc58bce1aa43d38dc4a99b017c048893d01025332a99c7050bbd54c624a8350aa5b212c108552382724c6aa87c11b028153761b98234a7cb13bc9f252c981164b2266ec4ef2a45103e2078cdca71b02349c6534b82e64d2a567c3b5159d52ce2a69538a94b05cca9f49438fba250a26bc01309ad525e27994a4a8fb0fcca6e50f9858643e2a3cc047292d33be1658ceea6c70f0ca3c45ab85a24d8a255c4ab0b5549de2db9276a8f711c4a7d48ff8c0e23faa38c0472a61226e1da889aa8df0124a9949e588c22792a21c4f32965500e2339594a7ef1bbca9653bb876a51f29c8c46728f54b5e27592d6922b182c48a49d3887a274a982c7f513b119ae1e3866aa5b71c24a3845b98c9216e2527c721149d49ee37f927aa5a318f414f52cb82360762956c46f06294a663ca90b8a4ff152c2c252778eb21932939c70d0bb10d5e1ab835526cd22de45b8698945f012451752038b5a18848f2517f809e54d200ac82d0029449e0cc9276a173155c0cf857ca16f0b7c91050118c861a6a7fcc52b09de16127f9d20725de3e5e23d830e9eb3174c11b4f3987aa1cf279ac5e71b6d3ca642588609e1b03bc01a4f098ae6139a781d1e306a13bd62738ef1895e4b42775d3f7069d3ba60ce8557011e027400d801f0f42071c9e74ed582da500a75ac16d277539f638087389cf312a42a584ef100139c634d869f08fe192c2ca83e89cdf1e8c34c43ed82be0fb2579c04b01352bbe2a593e695b718d4351866495ab10d49bf4acf91364a24a024acb81a2058255cc4ad00de4b6a555c4ef27212a5634a84e695131d1c3b94a818de21d1c32a877094ef1be41b44a618126023c522d3131e112896387810327c1285607d957c91ff091434188fe93fb1bac30b899d877e1caa4a9c67f0f6121b6272809110da0c424a6c7012449250e37486190e550c4e37a836883af25340eb84e5062619da44dc6ef06cd0c4e0eb84e50cea075c16882d5062627f44a18a7711362a543fb8acf12a6274c53083ff24e626724e9c3c312c71c2493447f78fee0f3c4e649539596186456592730ff226744a987d715b647e450a4953811e02448bf8ff91eb2132c05a8ed49137250c53b81d715960b4416a831313fa0c6432783b708b6254c44d8acf0fc6186435e848d250a) (q (ReplayFast.packedGroup 6 0x163c81981ab13422f745e38c2d09ce19bc30a8c2286c7416c88a859d233e32c496b405d8e4a017415196f1055e445488691110a565b3c9f296d120ed01762f384f10632017488690532a9232c496b86a9231e168c8cc405d8bce13c4444863d278e5524430886310be1aa441588a3108623e49cf92a5274e1a44296800900ba415c0c083629113410488881812cd51eae88a91a7232a4f1cb5a93a68e4b444c82c9193055e4f1c0c08863100a235440e92d701324674267859d1ff24692286c585107e236a0f9c1310c7a179c27893a70a56228445388a5106e217c48088bd1daa0a8434586910a8a150c9c886130f561c94286888903e61b12b6ac54f294d5ae696488c2acd74e9ca5388a1099e5ae2900c6a90d1532c631e881d102a201442492008e2b02141c9950e86c71c5409896fd01c60d4c1b181ed08c232c225dc009097550ce17696f71e5e217c31e9432aa9318f4aa493c6a99b185410554a78a563fe49af939ea4030a6c00592a497ff2ffc79acf352de63c8279ac2c92df12ffeb75864f0996051c02f8bff050a5334977920705da4ce4a53811b1e6a48025ffc4c709964bbc17694a72dd6193c0a3920117fe3cd2a54cf6320b2461c88991b1234a13c40c094a89e6b524c97782ff0c02481c0d982ed2cd63cd4a5a859d14f959ae2df86a32e024d1e0988b929e6b3d8c82c96d50302168c6128f34a4033d748c9920120a52ffe903950f07aa046c26592ef05da529ca4982ff0c0206cc181864f028e2ffc9a381d4a94f5bac31a90df1e4240ec86b86a309da060427885e70132529c34553478b3a5c0c53ecf6320b2467484f84ed14f92ffe2659347240e524c97782ff0c025baca5a8bff21be3c8481d90dd21ae13b40c0852b013259ac9cf4bffaa1e0f541e381b30c9e051c5ff96d52e0716fc3518cc71b6e18446de56d58c6a3d8c8c391a5233a021c27696d49e6b18d4b808f3509da0264496881d0b7e20149a7911297ff168c0cf8c2517fe5c040c08f359ec63d6ca6d8f34ae03416482885bf1e69309635186a523612ffe6128bc9040e2ffab6ac4a909e25b529a3d2072a1e0f343279346adff285c1038a26a40316fc0c09200adfb010c0c1836501c55bee08f8536adf30ac479756f785da4f1c79756f59122599a968c1f125a15bce15b90baade35bc416282b321755bc686582af22055bbe1b28210addb0b54a9856ebadd63be40218f20add7010401f903aabeb0b4cafa56e9856250e2b73d2ef240e4dbc181942eadcb14ac0dd85850a9e05c4b58c8d111a620dc45196b1029d5b8e2958cc0adc34edc0d64db18f4e36d2660ccc11b5e18646d855338962137c33c95330ced5b7e024967eadbb179c39386a91b855b463ca95ab21721c2cb6856db8d524cd2b6cc83711a2161ab6bc6d303f55b56295942a905b20b442656cbad96481ab69c1711ea95b4633c867d0c8a177a9ccc11b27315b3e2d284972d8e5a743c592572afa4d12b66c2b321794ede2ce81d499df481c97783030b3a585426593b72d9a046c09d81d5033233bab66c04726360a1419f93992d9215e408656cba7b209ec168811b23e20d4277ac77f0f1e19c477a52b38d9a4acaa91c73707ae0e0c3648709268912d629584b4a7db548c9f653b785aa06949db56c9aafe258c33e56c785aa5a0ab62c11b03a95b0e2c98532a4030b2431a86a312591e0e90093c680af1e0c02b56c182d2058c214843306a149c6368927099df017c2ab8ceead7f1e64b5ec6cb0c9933be0b3959d07d61b4499c4ce599de33920c6c18d1d5605d474f56bb8e16146c36f85dead73205c04c509382de061c84956b7a86e059a869c445021933966729109055e434ab2ac3c52561044611a81112ca909be13c826f07555ad64518860ad670e941c98140ad63002455556afa91e094c1d556a587265a92b56c78b0b495aaea8184ccad5319f433b920d06a20d2c32287f72d4f47ac31856a587220c5ab51c6fd0f35054e0a9800f053d5a862bb8674a7370b5433e879127355a7e2218350ad3b0b54a89569b89c215f2b4cc46d069d56d63018630a76f1e54ad595a72b6a19149db85dead2f09543185461a8aa5182b4ac7790dc91b5636a851aad270f540a05691acfe0d2c1a8846f247a53eab47d3870e7a1bfc11c568d875659f41a7968b88e61a72b44c2e9069559f6180967cac8b0d7cb22568783020262b42c19724115a0e24b8350ad030ea41cb8140acff0d641ae8232acfb0c141d5566d80ce11c4b36567b83120262b3cd1e3069559de1309438acdb5114b365675896216cc2735673939a1cf4380857ca5d3013caff802500ce4ba2b38c495069d59be033923d069d515e89393d328ae592ab36c2392c7f0d64b1f566b90922052b34c2cd22fd1ece96f87b2a4bf01a492f56678ed2122421156138d8e1b4438e9612accb158c273549da7ce064ca4e46678ed2199ab31c54f04010db6166836caa170efca8556618c4e0d3ab2fc7670ccd59762a0872eacb718d43528660acb318d43518660acaf1c7434f56558862059ab29c35906b61132333c6a50ccd537616694dc853b0f6c0bd829d293959462f28690ac9f094ca47564d831257363b3856c89570dccae641f383e612aab25c1992ba54bae270850725d559261ed829cac2b033cb0a4a9f8ece2a7ab23c4b103ee00d2b22c3590219) (ReplayFast.packedGroup 6 0x38f427886d30d8e0e5c02e827b27b24bbc903890b09960bb4a878ddf1c9a1764a6e82b70bce1a8c7178cb10d16061c47c957510be0014a0941cd839a0a841b1805d12165b2c7b242a1839a01741b182a1098e242c7ad436380ba4bbc4858ddb0f550a862788635039a017426582a125de481c48584cf05da06cc7b18ef91eba529c2f386a31ec21a2ca5a88f91e1620dc9aa42a189e212a431a805d04f601249ec92ef240e242c176950f1ec63cbc7ae83cd078e179c351808d0d164b4c47c88fb10be228c9d392a51ec2002ca5a941305423c2c15182b507b2153411982351e9a113c7af81f729cd07361b1809500ba09ec02493d925de481c26384cb05da0bfc181811b1c76442c8c381cd07564144b6583c725e606048c495750d460adc99b881d0b762014b01823886c70db4276892b00ba09ec02493d919de181453e92ef240e0bb43d5950f2d960f341b147ab80ba09ec3d5436d9256017413d804906da18144968a7dacfe0b44af8492d80ba4f64903811b25de0bb402f827b27aa4ce4b6583cd125a0d8e8d38a8d06c524b62f384f10c6a1a8c34588f911f6205c42f88a3254a002c54684d1053641021b6c09500ba09ec977920709960bb417f83030366392c8d29113039a4f5ca5a863d20b25b2c84f803f030246b415b8a7d053a168c8b78c2506da16ec496492b925613b4677857f0966017413d93d92df64bbc9038bff05fe0c0c71f8ce9232933be02e827b25de481c26582ff0606392c8d68ce9839a5b2a495c57f0966017413d93d92df624ac977920705da0bfc1818bff1c7e44340e690532d9600fc0c091952aea0adc6584bff8966524c30292ef05fe180402e93d9240e046c2f3827b0092017c048852b157a2a8c99c83d5198124ae49584cb232524ae2bf84f1095212cc04a808700ba09ec29584cb1c96444c97792070c7a0bb417f830303660734a1590592d96467401f91ad0b4652a2268c03f2d0d0176a49805d1cae0174ad78e3d25de387426582ed1c321c6c36986c70e3e39342ef84d11bbe52c49b78e53067e5c0a268c5e709e20abcaad93c70d52218472d88a30b4239249d38e4080bb524c02e8e5509a2017446dd493098e462a286c50d1da922260c792d711925282268c4a900ba524c268905d008e22248d484ef11b63d9c91c94b12bea46848d9911722e613a42a5863b011a576246dd493111246a446d90a32936465a268d49300ba438c2688f672926445c0f894b123660ac402192ef26de132c17682d3235e579c8b985bf10c20d94a9644d1a9260174871949325de445c157920703660bb449584cf09a213ac9a791a110c6167446a8bff232d24ae0c0949325de445c157920703660bb40218099103a205440288af269e136449590a3232e52d45ffcff92351017602e8bff1847131c71d4bff8122017c70a86e10736524c25984a909e2180c5ff804715464bbc70d82ed011a18f40f88c231bb648e4a58809d2442390c7288195054613a4b038e0c9847385437086cf06b20abc2658e4b0bbe179c5148a6515920cfc1038a0297ff380c70a839b0dc2524c25986030d9e0e7402f92ef17fe376ca58804526de39442f084cb067e392c04296932e052ffe9778e1b240e06cc17682af278e218c40288d5103a4b5c72185a31cb238fc392859d1c8d1c9627887a70a56162202ec05d2dce1c925a2c54d09d222a2392c05d0e4a2224ad4918500ba1c94ad48f5b0e4a2d1427a805d2b52435c84b804102de06ec2a792ef05da0bfc181910b27da18f415781f1269e508412d886110c62014468884b107620742c3820f2c2e55d43d385bb22ce4624b4e918c968b017446dd2ef240e0bfc9f74889a84a568c1c893ea90870104aa747ab85fe0c0c9f6472580ba1c94977920709960bfc18181b327d63d8c9f794251eba3c2cb6a8f608e4b0174ad4949325de481c26582ed05fe0c0c0d993eb285e18049f793ed027250941a1872509da13ac42187ab234e33bc8cd4843a326427ca4d91a48e4b1c943d590dd2222427402082af02de32c404c47ab8bce1eac42182af21b25b548394843a21a5b5483b47ab968a07ac6744725810e13c4254911321be427c8d2863d03e20abcb31405d8996017ca49805d2962011439292ef240e4dbc26382ff067e435c870814721be180404285e70d463334a8783d51b6e185c6e1472580ba0114a5884cb00be524c977920726de4ec426382ed05fe0c0c19f81b305460b4c0a38601010a543c08d83d52dc24ff4a0687252e061eac8c44725a30e444c8d69193234a467425484f1011a18f429584e9285507ce2ee81fb2712130a02ec4cb17fe4bbc176830300ba3cbc6ec8ddd1df23c847b18f6503e2131c7ae8f5b0e4a0ab47a681f311123d82392c4c71eb6179c2788f5d25de5bdca1988610d52228c7b493a70b423d8202ed6eb240e06cc977830305da2ffc265949300ba437c81d90e12176131c86c90d70e4a0a8cb78884311135094ad1893d2dd9210e86c90dd2d9e14acb6893e520e51c960c08cb125ae026486d84cf0b3a529c86e405da5de0bb4265805d0e4a131c88590510c7a0abc9e3880510be207447c92d72306168c2ce918d2db64612392c4c7230d017697782ff2926132c25986012dd6481c0d9830305da2ffc048872500ba5094a5a95a3127a210c15195312de1210e2f383630b3a))) (q (ReplayFast.packedGroup 6 0x68457956dfa4aa0fac0688561279d23de1cf83910515054e0a988f6a89715b4a16c1531199072e2ae944b27a2072cb6f942cae471a7434c972184aa17faaeac54b22125752b84c153116553169c994a0a75f2e04596861917054dd60cd9174a6e304c475a480780b6201a579c2df15e50c261849330a57f23ac48340cba9921aea02ac7170486099c135887d007a4d3c0f8805501964eba94ac7470ee2531496e4777878a258a3bac7750d7e1dda932c359078a0eaa78ec47d26e9292e30f937094570884ac2441594560ff420b8415181528ae5158bf9083634aa515c40508063002508c417080a349a4f6c6ef257e50124f4c48d252a5012196d2651e390c7e4f4832d13da0c7c502432d865a0c6c52549e9945627a41918a10a49b0fdc20884091a553c7e92f924d1b963642672d17119ca3c7c1588f2cad970e4cb35c3a5028951f6a3e95e984ba098c86f547d9da2097c75b504f8312060482750f9a8fa43e292fc7a32e1124ae274892a911313ac444427384e6497a41ac03b106954461669510ab7b0954ade538d89524e32471c2a511c54ffe06893feabb71becb6555a588ce59aa6bac4972bb5018603095e892870efc4a14503824e35d2091c1230a054cf627a933ca79f024c9e74201811a0802a94d5ff2a5122b631e88ad2b495c7e3a984e6ae3b538c4f980b0ac4745b42d09174901f00f4407513d8f6e1a62884c4a92c4541ee83d800f1f5d43e687c9109055244f2a54c5cb295159e68f08067060e5704b3c5451a3c202bca28571b85ba19da107c2bd041d36a634c88b7263d369624591749b4748cc9ae481180f22044b3b4d758b2613f26b7cd6f1b4635d43f08da89b471f4c3ed8d729adf368c6b787d51b49430616190c0ae335c648d691b50d6a4522b8cd719228e1abc8a657198d661ac48d84cc3866a330ab8bc193108536863938da0a45f555c91786a30bce18d4278868aae2b1b7c28d5713a0fa45140e18fdcac17582c11b54dba9b63c820edc47b03b55c46b43830eaa9f1b54aa78270ae1f3d7c2888ef8ae1b372c926970b9b965c2ab84d70d249a372cb84570d8fae1f6c3e98d92ae171f846e64dcb8fc61f646e557098fae1f446c74dcb8fbe372ab83c39d0dc614cab82c343079658a2676c7d70fb633b2684cceb1a121f5468557039eb6016c77757018d260954a1053098ac24c229afcaab26be3fe2b7cc2df02015bde0cd9300ade7068492055e3ab2a0724ac980692bc602c2b77c7010e7d5bae16f96e78f1651b2b70c045216d56de27595b6adbf066cab0563184a216d42ff54a3854a58c29b0c4f70a564d84a5156db8c325012b6cc11f097a051428185ff00fa01fc1288034adab0f3c37f96d18ff61cf2b67c0d9027d58163ef9604ad970ecc06f836a857f5b2c15f82bb21955b2e89d82c521851b5636386d4ad5344ec7a680b91fdd336e288916a881f336c20796a917f20fdc5fd56a988120ff46015693823604740565499874a5262b43d22708f602b2b37d66f1f060604833566f830a062477f566b8e920f82b31c58d09cd5566aac905a99331c0439e4c91815e0c1cb379226907f20fc19d8329192120fe64c83251971054e41f886702a5597e36786e306b20d7c28d810eacb7190ca3355db86b60d6416a95daac2f0c5c1a3560785b6113ab01d293280957d60ac81aea86f066ca1b55d9859e5762af9c1f100865bbaa1bc399073a0d6c1af8161286e5672aedc78b089d576613d96de9c0f04bc09a8e06968b135c5a25011860e4042ac9c55d2b2556a637d95a3875e56861fa8a9195222272aa7c6cf0dc6146a60acc150802300aa6ac19f29a954b61c7839d0289539e16f809aa9ab155cace549d85665272a54c5d1271d526e1c9839f093d4e2e0dd938b0b0a0044af988d0a61303441f39308a927547c3b782c726591eae0c587aaa87f0b34aed543b8a6650ce36d943ea85f13f42be54218b6617f29f7c70d0dc94fae0c28f5ea7b31744a6a53d580823ae29cfc2ad269d4e260b7909aa6f3012cafa5277806649dc273536d84fa174cb5453538a9e4db4ad05337833a50242ab801b02c6059c23b9352998307c40648cc0a5e748f41a84e53839202c26eec8052825082e03b820a9bb306ec76a854f2db122460c18365058e1da44484cef914a23542c14bff855a2ffa0a6c36501920f6c968886110c620ac41d888d029a5bf2674c55d0392058a660c0152df932c615793c6984b03449844bff87b64b42546c05909e250ea53ec4a90a9622b4b13492d89d2597a495c7672cb523ee169819b0141203e02c8261101e4a92448d6671122198a403c4e9011a201a46dc3bf04cd20660c887ab8ede15ba268c7690a562e321b6d3e7118651a21b1c54b19b9073635287a7174104b6b72911080bb1c241c1400fa926073472b800f039a236a007c00f039a0174a498e5523664bbc3d596ca801f073402e93d9025a524c72a911725de242c17687ab232e3d9c82e84ed007e0adc0c084d1103a205440c8805109220aca09800b001e2aac07291a90a2216748d042a18c6a13c434588f911f6217c4519379282507360e68e1d011a18f41508e53039a52c46ef95af1c7a13c4254871b0e3e1c8402e827b25de132c1768e411c9a179c660852b1c9252d42d0859d1c1e396c722854d0d5213ac96942a18c9e073470e863d2b5e) (q (ReplayFast.packedGroup 6 0x1d361b6872303b648e49bc804b27f21e742d0941d2442242c04787f90fd6584c3da879f0db61b7436c874f0e9a4bb4b9147b58e461e743fc96130fd619fc2ed87cf24b60c64373870918ae0cfc13a869f099a0934a3b829103a61ed41d68c7118da184c0654c57a46e315c6c08d331972316630b972898af032c30c86131969032e065872a988f1864306861319891ed638486e70e461e74b09867f0bb61f3c92d83190d3e0d3c126827524a20a441d68c470f6a184c0ef8b70988f1cac48f89090d761ed60ef8b7286db1c8c0ed923926f2012c9fc879d0b421f3ca0e922112160c640478605098a1fe43f5865706da19fc623879f0f6a598434f47b5867e1ed2623c743291a2aa454e846b2e611ed633f86050e461b3437386c90e0a1c242b185310c6248dc349872b09ce245c5548a9325be11ac2c087b486db023c485804b27f24de491c9221283a1e742d081db0e46195c0d984c5188e02c41b6833f05fe1b2c38295b4988f023c485804b27f24de491c9221283a1e742d081db0e46195c3f587f9098a18143e78319099630fc62b86c90db2311cb9b89d498af48ac3cf86cd0d96158c298864d09ce2a4c29d8a8e988f1d0ca468aa9153a29042359732987f3ff44e3c0bb1db1195e3ce84c524b61fe43f596130cae1b3436786c90d961c142b189c70c9a275427380271396489c0e949c78c0a1f3c18c867f187e074c6388c6118ee221e23387492e61195e3ce87eb0ff21e7c3a686570d3a523418381d31395195e3cf87430db21e743f587f9098a18143e7831906da074c6388c6118ee119cb9997310d02312c8f58c6e86db1e7c36c84c5291a5cdc01389c683b748e49bc804b27f21e742d0888703c6076c91c937900964fe43ce84c509061c8cb09941d24b6488448580d9011e1fac1b681d30cae1e7cb9b86d9291a009c91391e113a9195e30283bb0f9e1b3436786e70d921b2c38287090ac61cac48f89090cae193461fc3071922189c34f4657898a181439183190cae139c35d80270cfe271e4ea922686db48e49bc804b27f21e74262860507761f3ca0e925b0632036404787eb06da1e7c36686e70d961c242b1872b122e247c96f8909138e139c326867f0d76350c63249c7938e0a144e149d5867e5a9a1b6c3bb090648e49bc804b27f21e743e7941d24b64884485831901b2023c3a7874d18ce311c1b686eb0e56247c48489d512c61ddc1c98391069e139c18b89db0cfe1aea4eac3bb0dd61cac48c8875123e24243a183190cae1aec33f89d5050a4fdc635820708c25ccc61f4c478db21b2402593f9121617824eac7430db2317c230973328e2311c8f58c5886db2754a4641db83c6221c91c937900964fe43ce87cf283a496c04e816b24420a8c485831901b2023c2ed81db0f3e168462d81d306da1bac3768c57020a31e262dc00f18910db61dd8319011e0db262bcc63050a315a1b6c74d0e9e139c4ed836d13a9076e025890b26f24fe491c86c90e121b2c37386cd0bb6078c443879d0f9e507492d831901b2023c2d087eb0ac631ec62d81db1a760a146ac41db83b618643068d1118c6355c65481d323ca344eae191e09a2311843e78319050a1d2462b8a631a26074a0edc3bb0f9e0c64395891f12121aec33f86850d0207ac0ed8d152922355a0edc4610f9e0c6414287491a22315c5318b531a26076a63dc6cd0d9248e4a0e937900964fe43ce85a10ac61c2436586e7110e0eec3e7925b013a05ac91082a3063203640478c7b0c9a195c1b6c61306da34a6a64872a8caf34a41428a6709cd0db635e86bb0cae45bc84f9113234a467426b836c9a5329fc2734c7ba4724de402593f90f3a1fac48587090dce1f3ca0e925b0632036433f8d3f122e247c96f890903d6351c86f86bb1a8634a41038c7a9a8f184c30b8c7b1a87116c1428d470e921ec269fc3bb0e5627f430981eb18f60a14651880916ad31ee656880916c9316e69f82851ab931263a7874d2d55221e91c937900964fe4a0e80d9110e1e7c62d9379009648e49fc87f50f3930fe61f833f1891319e05680272919316e91c937900964fe43ce85a10f9e507492d809d0632036404781e303d6319c6a181d3164e490c07d8c7b2b52316a6a1d48d004e277c4b796872d89319e541948c910f496c3ce86fd110e078c0f58c6716ce168408d81d303aa003ca7b48878e121bf436586c90d9a350c3ce808f110e0fd43f58a6908b6352c2d087490ac6344c0e981e318b5344e3e7831909ce193433f91e12e621814ae1488788b61c2437e86cb0dce1f3c18c9171152216843f5916d1a96344c49a893b110e4a149c8848d075a47740dd8c5b03a6046c6a0c00f0289344e22d874914321ec4689867f0d461a048b78d41098a47aa548c3af1521350e3ce87cf24b60c64b9c87050dfa1c246de8d6324f2350ab9cc79d011e1e7c3fa8aed29195cde3cf96398db2178293cc3af24f15686312927ca4f322741fa927914ed51c63409730a5475cc4240c67f23d50a161dd86ef2b4109d600781d3090209d4b1c947084eb0a1413a893d24e24a8a260ca4f006a13040948536ae6b1d24b99c6852e631ec435d972f921224e2b96c6bb120e23ac94985ed0d821caab4cd25508ea5a62b95c2510b6a07eab94c20721bd5c9e103824328b15c961ea87410e7a132c3658145074a04740fd80f895e7) (ReplayFast.packedGroup 6 0x195a096cba3170a14ec5c640c78f9e169203ac1e303d62ca202ac90b26f201d4ac2827500965074910833f2d320bb40ed82a32472036402a87cf0b4a023c91c81db04ea242c9bc80752b0a0364025941d24420a8c04e82ed067e5a6402a80c70f9e132c314812d04221f6c6698d6515e236fc1fa9725040e3adc5cf8135219d04b6ac285950b1a04b454a81e313c50846580972503d62e9a096c47d0f8e1b243a992330e7a598c1ea80310219031e3e78d4514d61f6c0638d4c80ab0c6430284cb0c52188c09683dd00aa32bc93c8cca80ab0ebc121805508b608421eecd6124f236ea02ac3af04860154108cd5b0df2541202ac243075e0d4c1fa889d1522226444a86c10d7e1be44758857110a0f845698ad70bda4b7431e8054825b078c0f58c5d16b6046ca45407584ea4de4025941d24420cfcb4c834103b6027491c93f912160c6406c808f00ea359c09682111a9203ec0f58ba284230fd454886e70df21bec6e08da72e2a1782096caf90f9e497c6e680c788fa1694b3187530d2a1f1a03ac04b24420cfc13a9379283a5a640ed809d0632036404785db00ea359457888871a8a0a143e78dcb13e611f43e387532cc501d606c831904ea1f8c025941d013a488415181db067e4de4b4c874d050a116c2ed83bb0e260bb426286052472242c0f181eb0a2a1bb4441872b122e247c491882512124a1435e848d0c6a0f741088075194a03ec59a40758002001404a8075018e13e4410812c87bb13142dd89d50b4e0d5409683db07ba426c84c850b1019084631a812d07b641cc0f88210825b4464885910d20ee1684278812c84230844423884b243e23c414d866909d2443a3a6c7e30776181406c8caf0e9a34ac37794051106247c48c885910ea4fdc1038d5b0c3e3584121868104d635a403b847d16d2078c6348b45823616540ea474d81f607ac5b445db84ea4de4025941d24420cfcb4c860503b6027418c867f0bb6359444186ef0dda34ac0828d548bb719fc13a860503b6012c04e923906320364047874d11062bc42ed82851a8a221e07d81eb173d176e3e78dcb0bb61692441c3bb0fc6032a3a6c1db0dde1bb40f585158096027428a8d3901f62e1228ac04b013a490c0828b5a84eb4de4025941d24420cfcb4c8341098a18140ed809d24724fe44858319011e363c6a98cbd04ea364c1df84cb0a2a19fc3a680cb0dde1bb469a81051ae51d3655287cf0fae16946cb85db8d2a598a28accbd1b26181406c85db1b1618c4121874d0bc21b34373870b0e1a35cc69a865716ee53e46be853b09f64eec48c88b50a291d361df8713154a1b7c36585b10a3635cc32b8b7701f653e4a7b80f91a6a35f4129853b062e4eec055892318ea045c44146578dda01dc2a092908bb7181406c91eb0c3e1b7c2d386cb1b0a146c6b985db1a6a03ec5bb80770a823b622edc6eb077e081c1b5887911c2171a13ac1db009648841a0833f197a4de4485831901b2561469a83b10c0a18a43118d851b161be4b9341db80965074910923926f24fe4485808f0f3a16840ed82750e9a028c0e985db0cae1e743fc87f51689176e3ce92e10bb6221c3fc80a303a60d3ca408b459a3a029c63948878f9e496c18c8341067e311c78e8b45110e56146258c491b02182c65c4c4b8146074c62548879b1a36546a88c49110d311e3e7867f0fea1fac6c68d951aa232ec6c1874908ce1854b984b458146074ca488d87196e35fc637861518991d3602593f926f248e4970827503b61e742d09221283a242c047874d06820cfc32b85db188e2d14a4887f51b11311e3ce85db188e0c646248c57168b0c1c5a24c578f3a1f3c92d8f1d0fea36546a888878d02221a624c60f0c0e32d2623c79d0fea363232bc79d098a18141a092e10f9e496c18c87f50fd6195c6c68d951aa211ac3a494712e6212046c4474d84ea076c91c937900964fe43ce85a10f9e507492d922112160c64047874d0c0a311c3fc87f50fd6195c6c48d8d1b2a3544235874928e1311e91c937900964fe43ce86270ff20d3a3a6c90b00964fe491c93790f3a176ca0e85a10e9a2d16a7087f90fea360a3a6c00f0162489c09287f903aa493c1a7436d8c1e332213ac1db24724de402593f90f3a168491082a3283a242c047809506da176c3a682750f3e1b3437386cb0e12158c32695030bf62d146248c5329c2311c3da83451b0218346bf4c47a01a311c278902698a74bec9134c498f9e0c641a0833f0f6a48dc395891f104a031c03984cc968b176c05181d318a6028c0e985db18ae02241518c4923b245f48e991cf226e13dc5a24c5386820cfc3da8c4ba1be31346208c6d040e3152624c79d0546315c6268c490fda314c625868318dd315e3da834518a618343098d7e98a731c40538d1a989313e40448c49225e44b48838c53226909d691c804b27f24de43ce87f904e9314e88f84e92ba931266268089189247648be8b45239d312617b8c48989b07040db90ac9893314c6268681189d2d165a284e9215a42c4aea90a6988f40747fb8fd91f722d1481247b5988e1ed4663860919991ed630b86111b6d09d63a6890b2472012c9fc937906da076c3ce85a1283a496c910808f18b6074c3da834f0eee1d2c368827518911ed6047879d0e961d0c36c890b0bb61f3c18c833f292252345548a9d13962a642358c4728e1))))) (q (q (q (ReplayFast.packedGroup 6 0x130407a91bb0b4246fa07ad41d2472012c485808f098a03d40dc44c1854615fc0dc911d21d20d5e1ed961903e24caca4a429f83b60154066876f2472507484d41b99266131426040cd80964fe4a0e90a100964fe491c941d013a05ac02a81db2442445426985270c7e03348cf41b58c7a4fd2066c1f107b60a8c047876b0a9a1db43b280cd02a220f441c880511464b4414c829f05da18cc0da87632886179434d91db0b4247520dac0b118a6489c092858f03aa475498c91d6819b0f6c15181b3036e06d40dc8763001e02c405691df05da0c0c17f80670532218443188a3107652cc1ab80cd0c82399c7348e651dce476c1d5951b075a08f62f485eb047919062d091a68c7f445415186410c7e06cc0db865d0ed61d8c49991c30b4247023b1d0230b4240aa32ed1bd1266407a320c54d233d18fe29381f107b6023c0a8883d100a4b4414c829f05da18cc31f91bd239a4744a81858d0d3918fe3b591a70b4246d2293c90b21e643d43b585a121ed134e0ed804b27f248e402a92210546242c88a865d21c2586441b88d1107a20142a781bb07b607c49688299053e0bb426986330c7e19042c285870e32149c3d187630d3a47423b1c76b0eda522449a8e4f11b91976b0c883711a220f4402854f03760f6c48590ef03e2197414f87a309a6161a32ed0ef03e24b4414c829f23960bb4319869c8ca313bcb7243dfad6a589a0edd23926f245ac9bc804b2472507402a93f922e2194432e81db013a05ac91082a306321d9c3b191750b4245b442e81bb0a9a13a40459179220a131431d91771cf212a427788ef28324d4ca05866511a20f7cb99858690bb4de4328885d098a45ba42ed37900964fe48b89239283a0154328865d0a9a1d9c8ba85a122da06ec8b384e9095213bc7fc88d12832440a32ec3192122423c83a84c509d21d9c046863b211645d425485a1211a45b429584ef285629f40e0907b1d5519469bc941d2112012c9fc937922e2015404e816b247219448b4916b0ece45d42d0916d03fe459a328c60500964fe49bc917100aa507491c890b011e45ac3b391750b42131c76580bb1fde570c26080ac8b4f0bdc91741ff8a9e06ec27796b12bd9076e02593f926f245c448581ff283a4de4844804b27f24de48b880550cba194491c932322de45ac2d084c522d245b48b384ef0a564e2a02ad37900aa076c8b7890b26f2169c0ed804b27f245c40ffc5bf2195076e485804b27f24de4a0e80550b4e076c0ff869f0e9a16fc88a83db2141209634280ca8983003c41084cd2b8651dcb4382ff0981208625684cc901345c42df90d120e2435475b90cd09d215340458a8c8e9b444c1ed909e8d3f432c83983db2175198e57f919283b701540ed941d26f2242c92a896d08da01d492a96990843020c92741ff8b4e01540ed804b013a05ac91082a326f24fe44858d6503fe32bc1a28d5303d620245b441ff8c2a437c8d6916f222607fc103949510ba10822d3c05503b6012ca0e937927f2242c33181471ab649544b6846d0b4d198e02a81db009602740b592210546507491c937927f21a7c331909b07b6443a331c90b028e0a8c331909f214241dc83984e90c76524c84e8dbf0b421abc85246639216051c2a683db222a13a494f91130cc6596435791172232168488881bb1902344c0e9469fa2e2440c844916b0c761534274932d09d215b232bc59327d1176e36f86d90ac516c601e96768b4f36140f18c808983585413a803481eb51dc17f95c312660c1c2c9858f09865084a81405583b6012c04e816b24420a8ca0e923926f24fe448584c500aa03d42d084cb09825094058922700d2073c2ca85b1016225b432b85db1c8a45ac887918f1db6390c2d345db89d2176a32bce0d214a383c75690990756478c09a834f28f60f3c5d18b9f0fae2e9a2edc54d0ada230c46691fd108a176c8b495632219176e05881b30bb638bc7658e2d23c604d477545dba3fa558c88c8ebd091204d40f645b1816206cc8b89195236a445477090e1233e428409a848903e20f6c2a681ed2a3a21022d3d1e3026a0f6c1a7947b16d1130626085159dc202ec80244c1898202ec7658ead1d7a3b6c76b854d09ae13a427988a889833f4c7d88fff1fde18ec2a683db09d2512a1f0cfd701763afa108c6c92c7104763fd85a481eb507491c81db00aa242c02593792442027426081d30c0a0c6404780c7042219fc26585a5124a0fbc28a834509321fcc3fd869f07c25cac30f80f5028a047407c40f58c0a169c35d89072526176c2d8810524d203d437387288bb732140ef8ba28b63501465289fd1a79169e64181df173d14561a7807504ee189c529811d04ea1a6c26f80f8898302c491381250b4a0754238847f267e0d3a108c90b00964fe49bc9239283a02740ed922100aa031c18c80d9011e074c26585a5187e08441a7862f04ee1ff49e1827500ea03ec529811d01f22a1c5528a6b050a2be203ac07525fd09d601981fb0dbe1b642db9664842316943028319068a12643f987fb2d320f8413a80f5005e5cac318957f0b620434b3581fa81eb181407a8023042204740a24275a4660f74326933309cd08463028275021a55fc31840f581f200d407a8a4f042204b21f0cb01150e295457884672e690f7636f86cb0a3509d61088973098204b2108c1df18a231146428c7d0482) (ReplayFast.packedGroup 6 0x7f407780ff06320f1c1a283410436318c635cae30069318e4c3897f18a2265a12cc13d06f203fc1e3835918c61c6cac686290c5e1cf4311923d028a07d462b807d06820962631c13d18be31745e3892518c531a631884cc98cf51147304c6598ae58fc6f28e310566387a631cc091356167c07780ff078e0514007807d1262221c5dc821b03ea13045f08c6117e611bc18b963d291d318605382971fa9317e62e80fb0352242caae4c5d924a0f1c09e80ef01f62b2c6a0893098b7003c8014247878e58fc123964f0695315e0fa82369747424c5d14c4781de0502622d35b248255725e3cc57188a05ac00e83c7028a4ec45e34c4582d62894ae983c7028205ac49283c706b203bc9208c4514fa311cb1f4c5782d60f1c4b1935b255205ac00e8925078e05143fc947b15962f1e2658bc698a70904a854c518482236c1df86ed2a11311e56595b31261282684f916f20061d345044bc7978e5b4c7894bc782de061c8484baf975e4c8c8b84baf8ed61da48cf4adf986630dc3eb8c3a95af0acc165911495234bac34e4a05940a42440b9917a950b3804519c0b71be128260db8bae940b062c0b890aa803b1814ac6801c8bf317e432182530d3928065008a05178e18345e44a058c32531a500cbcb1862183c617493188e2311a404c93114662a1420189ac8843141c3ae86e484a71c74239963e803b00744048a090842094c1a5822d078e0db410d822b03ae280412b8a91110e28141bf4a9193fe18645664a0588420de409e4a018e3e108430283c72c7e11c4500814101de591c44384ad0bfd280603e84bf016201c2129ca091012108449283c7068211bc625836d0e1a0dfc51b80ef26b62804129963f140a18643088d5f1a022a446164a05940a18345e38c8b152232aa502cbc9195a2a446464a0195ae28043068a05140e4f32500ca031402092a56bc6190c222b8456f824a9413202456b8c4b14120db2625c46f0e3e0954b1f4a0988422b5c4048605078e0d64386837f01de312c5048ae380fa0512504cae318a2183c5048a0b279931465758aed27992b8e5718ae52799312e38f967d23d92b5e4048ad70695311e59a81d0988b11c45658a4495af202400e84210c0a0f1c1ac821b045a075c568836d0e3e04f44f98887097e17fc30086492d192a4604b84031bad007600e8809884209ec9d9401d901216ec210801d04360d041b6871f14c204f444389f300fa12fcb1f807108e202c2530c5bb15ae2a4209ec3c7028100762108a61003a013c09e4a61884216ec11b81f514c253ec1d19690987f03ec8f84ba382e23c525bbcf4d056a3cba530c5bb06b248f438f836c942b0dfc36680d6901316ec2108a25003200ac2718a1516d208dc168836d10124aa42be8a6090131c7c50a84e509c610843028a25078e0d641bc8a610afa1fe4a7d8799073e1b64b4685fc88430f1cabf958516ee0db451289d31012557407d84e30afa0f1cabf81d7012218141a183452d9253842108093012229840e8891a884318142104b77944a274c404955d01f6138c2be83c72afe075c27292690d965614302835916ee0d0c8fb968b23c92dde07d8a6116d326a430b897c901320241e3860516d2020c1484b69aaba0f1c93486cb2b0a55fc302836d0bfe12b425f972b110d20261e392690d8e557407d80ef01fe274cac2957f124a28941ac88090c7e27cc1b64b35ad6e058257fcc29180a10145ed49f384a227ca404c39f004e137426f857d02ce2bfc1a1834523ee24f433a869b24824ce40e8880914f2289c4cf840319c92026256860510125384989897b014e261a57fc36d04aa137c33a87b495af185c3098a069523282c576861515a11ed6920968886db1ed46678dbd06da36e24f9c257110d249623683c706b224944f983eb0da22a4423683eb124a27cc92a86d1078e126ca7d8359078e56642d081d895a7266c4bf8997135e26ac379853b25212a4644f92f6924b249451b4a7d94fa37a40c58dd694fb06240c38e3493e727cc2368a7d2412495253ec4dd2dbd28be03480ac93e70f1c236837f124b1b241f548f19d8a02d47ee48dd89d213b47af48a98d0623a209ec3c706fe04f43868a2e84974f34abf4247878e0d641d5893d2932092c123888781fe3c3231fc24b0c7d220e3a4888525be5694178948890bb00ec2889636907b13a4a03476d8ce21e7234ac4e10b361a5423e85a10f8d1d963b394688ec722dca3547398c8602bc1839011297602c434e91f90ce9197639c92230dfa19d2320c2210eed18fe12380348bd71bac309872a8bd30c641ca83a509360a2c41f45cb8ea61f1218ac2490629149e048921689a724cc05680670a6d130689490a91f650f863e4847f03a6076498f812102cd0a7e1e7967284271b2436d92410a3d08362bd84430f39076e377940527f6246207ac0f5273a1e142e8867c81eb19dc33c85d10b965a52002c213000a0832066c5bf23390156025923900aa076c06687690ede0a7c07a84d30a4e130488e84c707c1130691082a303721302293c90b21b5134e02581db00aa03343b79239053e242c91082a30ed2134a07ac29f03b60154066876f0ed2012c91c92210546242c07a84d38372134c260912b0ca24482269d0f10ca243aa260c357233506e62d091a281eb0a7c0ed8055019a1dbc3b4804b24725074910890b011e)) (q (ReplayFast.packedGroup 6 0x1ed600e843d087219f22fcc3c7020605021f1c0c307c511960b9928284cb09941f1c0b71fcd0de618780b085fb0e9cad9426585762022129c14b252904f606180bd1de500761e3801d027a0e7c24d421788ca0f8a0dec407151104f60de86052b1a06f400e813d0c0a020c9234143933e075c01a413d837a25c44c2826512621ed41e3813d0e1a17e4abf413d926225c44c28265037a280430283c710de04f493486cb15c617fc25682fc827b24c44b8898504ca06f44378a010c0a0f1c09e837f0d9617fc2638142827b085c0de860512e204f443483a30f6a094c4928a25078e2b8c1bc486f96d2075a1bcc37901fe0f1c1ac886f2c8e00cc2ee96d91521085e00e82168bf318141138a0124b216b42fe85f9250124a634283292e6106f600e82170379220e02f80b2843f1a14a4442178ff212820dec3c7042e506c4b8898504ca24c4434847108b21ed4129801d124a289425087cf0ff6087c0de8be917562fdc5f98bed17e21bdc4948bbd133a245c96f89e128ea15fc2c0868117d62fbc25e96fa837b0f1c51284592836087c4418c05176a30ac60c8c27141206f45e28221010623da441c3c7144a1164a0d821f0de2220c6188c07176e30d40de8929179106f61aa871304820efc4ce891725be21f40de89e091070f1c51284592836087c37883c7110630e44948bcf04820efc4ce8323123e21641358073028924a611082e0910719543428a3f1272242419486b8843f302c61d8bf5183e30a46198c370e921bdc34287b1126e4a4c4ce8bcd0106051210bc971130a099449887b504a60074492821f0b76085c50a8883094219f43e7892918162f8c61982970cb24402494c8e90cbe43e47a348e997ca2f7c3428a3f0caa5cbc35c4883924a1ed44988971130a099400e8253043e085c50a831d043e24944988971130a099400e82530f6a085c50a832917bd085e2dd913b042e23a45f18be517aa2f445f087d1110624a45408bde91d319f489d932122e1085e89d85bb042e4c8433e9170842f56140fe83c70e060dfc512898117c62f645f2898317a21bcc1908bbb042e221c03d82930c4a2f745ef8681048a1954474421f92e2261413289310f6a094c00e8925043e44ec5d195851752089c57f8a3317a12e8e89d8a25078e2e8c5d4cbed063a2f6a5d1d57f044e202457fd32122e2174c7aa82a9220d20265f18bd917ca2f545e88be117761bcc3e88883122e267210fc971130a0994498892515fe0f1cabf870d06fe087c4044ad38c525632404ca25124a25c44c28265101221a41d18253078e051403e886e94672eec1918bde942b2f9c5fa840517a1282637686f3186d261661f8984934718644ce4971878e25c44d149b19362310c1948c3c93630c8419c8c4e934724944348471078e268a498c86908e224941e3816b1262268e565814092630f1c512801d04a61ed425087f9126205ac4c2c869276253da498c16b148a5a6c34e89310f1225f6a0d867892630b9c498897d130a05c40c38f04930b0ad40b889a3130a061c78349a3830e3c5a4bed13b264225f44c2909502de3d5a4c2c6a705e233624becf2d02de41d2498cba322e1246eb1885ff0962221a437c37901de03fc1ac88872c8e137426f9571084121ae435818b02e2426a435d16b02e64222434c3c7003a126a3dac01d078e1326237849a892702b418642fd878e557493488870d9607ea14ec2b30539096623881d48497003c266413d878e03bc50a401d878e092c93486cd0d8e04f4512957f13a656140778c5f18ba2f1c00e8319124a0d6412c923d047e0514039800f010601f449882fd099218c4a7c8c4b04a22b4c3da888709ca19d217ec00f141101be037961a84b3092c4e9958518be2f1c00e82592a0e0beca7d94f7099646c217dcadf0fba1f4461a4259a8f60f1c12592690d8e274cac2957f027a317c5e38319124a26ac4d48c09177230c46138c37048e11945f980a704b20bec11f89f305fa1a0c61742fb978e317c09e824b2b0a0f1cabf8c2713a630dc12c947b1772029c4928c0908ca49a43638c5d0632094cb1f8c3929ee1a143e9891b05f60f6c8ba4259935226ac435886f11d624ec47f8a3f185e30e44f98252848f03bc07f834108de091a125c25904964e1ca3d83c7144a2f1c62f813d06f2167c0fe8c45003a0c640a28ae329f601cc041845908e611bc4348493110d246e0078fb090d326a44be89b1130a246c1df824104da214c43482fd0d0a268a125c3c7144a2f1c62f813d06f209642cf81fd01de03fc622801d06320514039808300fa092c3fc8493006a25f44d189ad077e250c947826c89270f1c0a280ff0436087c0fa9691288a28cc62d424b878e28945e38c5f06f2167c1e3814500fa020c24980ef01fe317c5e3801d124a1fec3fc89a9181230dc443824b04362f841238405288a38da2cfc9972ae2266c29d96d11355096612c81fd027a03bc07f8c5f178e007418c8a25078e167c5d4821f044e31ac4bf899718c61bb4625950b048626825d4c59f04b207f409e80ff18be311462e8bc7003a0c644928a25078e31b45718c6f18ca11c423794f700e6003c6398ba917d22ef437683bf2a1209b25d4cba918a2314c3758c1897532efc6308ba898e72eec5ec8c5117a1319662b963f18ca3844718962d1c3d31be13e8083042e20844434c6d8b3e) (q (ReplayFast.packedGroup 6 0x436a2e4c7790ce90aee15d82a51e5d17162e286c10b9131d68a382ef222531ce97782491fe50bce17782f3222d244e061889f816e3f720eec1dd113e3cdc4898f2697a710045e941dd913e0772637c4e30a4d31b61248bce98d70dcc16d845698cf1c9c2a24c65872a0e440ec4c6381c20da2630c66d09cd317e1c8839502ae075262ed0d30211138e2a984e32951313e2af952e98970f0c1e58238988f137c16f8c3e8ccb18ec1588664988b007c91049ed876a27b22eac4df096212bc2ea861f227a1b9261fc7810cf130f6383851a98771de43c28ef09873179c54c4c378fa62a7261ac4df0cf11e063c087911de130ce47b9328985f0e7c1c882928b331664a8b4c2b84820c8c46d4c2981f65572612c3f108a1308e321865c90bb032442e4213833a155ca04801b0f4252bc0b3857d08ee084c1f54c19898a2fa2608c26f069d30260cc8557224e4ffc0ec42178e8e085a603c43f093d034e069804f034a0dcc28b810e980b15642734bf78a0254ba5fad68703a92fceb13939326c92fc62f382f12a910a862f382f10541046608c814097df18ec15a931c97db190cad34beb8d3a16cc2ff4739860e51dc39c4be985a24db2139c30704e609f48f080b1069e005c012966c97cf2f9c19c833518212f9e5e4833b17812c1e5dd8077160d2f861a9845f240a2f325efc46d0ff210ac24f47e98fd251aa5eec477023616549b980af03b12f6e1e7873a97a30f3c3fd8c9882cb127cac5846d02c92f3e23d95ea979b1bd42068366978f1c0479c4bbf8e0656225dec15712d92ede38183c9070104a609494d2976b238443c4bab886e50a25d4c5cb255e19e25d1c1a72a492e2e084810d06e606ba5b4c67505a2177a59ac5770a352bfe1fe8b509167023431e84f111652a461568b3e9513366429f8d9c91071f5c5c4423584fa08d2371caff0c9e2a4471086e10dba1b3c371859d1c86146c71f8a891bb6576402a85a10996178470187971cb2220c28887671b3d2bfe710800f1bf63944a5880b71bb52b8e30680ca9523308c7238a8915220704371839d096614e4710800f0732076437086cf1bb638fcaec94b10a56178472884cb110631fa548ce21001e37ea544ce21001e02dc6fd4a858fd619d2540c35b06be1574a864a338a964d7a512c5e72a9128562958b8a9413179cb7149e187360e3c14995f086bb1b841cd835d073a0d7c2ff807113c21a6a4f9c64f05c926c692f970d1b2d26060ac81d49237346469187d91a4123a6367838f0e7922d60fe82e2910752f47254807895213cc40345978b2e4c7a437c69b0f8d21b682d81811ec9202640490fb056e3cea404c2ab05863cba3dac4b109be17c22fcc4cb0bbd0af63ae8ef0803b0f1c0a082bd0e1a007421c843d078e0dcc0a285f90d87132c0a345f98cf2132c2d785de8be319e42f045c78fa630e22dac0c31ee9167e2cf8f251e820a94799459f8b3e0aec15490be8b3f431415790fe8a274e247af442188e60fa207fc0ff27d63be2196d03306590f8e3aa9212865b3c2c7af81791df10af62fc807a84cb05cc0c2902e84a739dc123c0bb1ddd077619682bd04c903fe0c4818120a903be238846f110501f648f891911c222d42e386c30a2501ee1e3807b2b1a132c0a2407b878e051412981dd01fe01ec00e8439087610941e3808300fe01f404d81410996131c07783e3091e003c1a58b3518960db42328a851302260c12343e3878e20cc251839f2d0e246c1f1425383ba1ed400e8439078e05140a0808326de132c1b9825306590f8e1b6831f87c63d12129c34b18960db486f8f63059246b20eec31901fe1ed400e84390876109421e83f3078e05040a284a306e6020c03e845908e211cc23780b303ba0c741958c9f192630f45de8c9d192e323c64d86f70fa2197c12941dd899626c405e81dd29c22f6a07fc3c7028a020c03e80fe84cb0aac78d40ff803a10e421d83c7028203fc04d837301de124424b87cf00f61ed4212843d07e61fcc21085f106da0c7c2cf84dd04ca24c4a474265a1be489c59a846504ca16d47a2459f803a10f421c831f078e050421083730be20db421d80ff01360ddc077807b0f6a10941f98359184a11942cf8033126221bc2da832d17a22f8c4748bda8b6b437c40490c10b69167e4f0875d006a3bc42cf8c66863f20cc436831e8be300741bb80ef01fe10e4212843d06b21c7c625963f04a226144f0875d1de227ca210c01d06ee03bc07f8439084a10f41ac8631288a312cb1f85f104a226144f084212ae227ce4f9831f106527862729552930b138c26e803480f74ecc265807a92e302dc803486f88de523a03dc3c7188e007421d843d00f616747a58501285d16d615e8f9080f7007421c93b310de0f1c2da807a9263389c0618df08b6b1c6c1d1871f0b46128c0078a8501060db203dc5f9003a10ec21e807b08e61fcc2ce931f0af901ee00e83c70b6a01ea437c045020116d61bb814083f3060482c407b803a10f421d85f9124a4eccb4d8439084a0f1c1ac886f096201ec1c080ff289a5b4449881f908e211bc247807d0b69227e860832c8b6b12c401a80b30b6a0db41f18f6283f312c41ac963f113e07e401a49318c7e58fc247828c80f71b6425886df009254a403d892589c615f2437d32f084121a647b84a280f7012403d93a488cb4a0c23281891e25) (ReplayFast.packedGroup 6 0x137c2d58f21095a3d6c257803105da4f1c4308f5d13b2146c451951b021a1a04b878ab69dd7188c63b49d593aa50d41a08e4f9de61f6c3f18afc93ab12c42568f6713aa009c9138eef05ee29443eb8a589237137c25884af004e12b43a88ef125861bf433b8ad51e5e4f0c4499227286a0e7c2368eef1ece180c17b891b149a1a0452c469f89be16ac66084dd095e00b42568e4f0d3e4f0c7738ef511260e8423b85350b361692773c4df0cea3bac57a8af10fa23b9a775c4df0cea3bac3ee87d30c522bf2775c4df0cea2c043eb8eb78c522be26d1cda30fb61f845804da395ea1f54578469f89be16ac7278cc109ba12bc34f8da30cea2bc4961875d1d6e2a743ef8ee78c522bb275bc4df09ba00c41a0861f0d36538cb1081690b3a560443589a69b471a7c26f85ab003e132c7278cc109ba00b40188ef51cc2269c773958103622a744e9947b1b46043234fc4df0b56393c66084dd005a3adc77a8e611dd61a7c3ed87e313562bf477bd1f92b011a7e33984df0b563bdc936870923f2137401881692b02263c4c9869f068a267a77bccc1096212b47798341068a50d4318949b0c053bce55487d715413bae730801f0996137c2d58cc1095e00c4ac286fd1dce1fdc28d89d9132604340d84ee7891202fc7654eb789be1374257867525863adc3ae4ebf9d7e2a943ee8aa09d7f1f8c3f08af89d6f137c33a84cb0c3e137c01380b7017e3a2c93094e30159399e1e78c069ccb13acadc856c9cc31374018816b1cc252bc9934e6189ba00c40b5819302f652bc84d4e4f9982137c25786770cf24b0c3a596f1145a28e43ed87d7143e5b545184df19be23da271bd471145138c6a99874b2a5d30fe26f8c3e9a2b0f2c68a4d7f896212bc02b90b8998333047b48e312012030c05f8d7f229938c666080b71ed1389e26e95710b35387e22584df0066007c313861f2c1639ca708d2c30ce9373630288209b7318142588dcd1406185430c8ac91b722b92180c4b1003e009c256833f060217fc6e0922d1c0302144104df1817e3b926e6c4b10c1a183c3038a0b1b7227fa6e5c60d0c1e282a6e0c4df0d362b9419f8dbb8c32280a6dcc6ff1a8936067b480bf016e36026dbc24d0c05369e38482389b3b007c910809d27f255aa1ffca71132635441ff864114b921a61e588689b330b8c9104d9794ba10045384d938af203f428e4d8b959a27fc30c8ad09983007c0138cc127624dbc6c5914d00aa242c9fc82d30996417c8728147236a45d48d883650b7e298c61495f90109362e6c580bd2011362e66093b126de0c64ab58e5b1cb2009c9139207099632a48cc8d652362362c8ba848514e22a846c9905f283a42941ed91189b2712c425680d902622564b498c6d028227dc1c986110bfe2a626c5ccc1099646c48cc936f2762007c85b81a705b25bcc8da91a30a3a1b0c872905f0b7e14445564d89818a4532660cd892012007c66094092346009caca91ab095a463477280ad0366152c66e91989983007c91084ad231a3b9402c84a7214a022c062914d00aa242c169905f21ca44648ba803b025e33026c4c0bb1dc9360e288895c9b0340246bfc00f1dc935f66be8a1f07fa29726bec3f707ea285a6b9c01f244210fc04e4d6989be0b5461f4d67877e34ea394c6ed0e51359600f80272ad9358638285d89aab14ec2a089609aa3264c5388407154908ae15895de8437086c1158034826f04541e0853f026e1cb26a5c3951fd9305660a8c0b87ea10346054c4f8b1655f25fbc51d0a0d1d3e16886788b17174c7b14231821658d408342299ac23544339866d1aaa313c6b2858b0f1608c40278229009a006400b950317ee130c63e81b10e3e352c3a7925a9ac3174c02484cc9aa31fe42c54c4f8b161e2c6aa8231009e08a4026801f0032005c3368673189e139c05683ed18fa06c43fc8d4a989f02fc02480b71d151d3e3a78c4e8b1735542d28049003e006400b85d30cda35446b084e7099a162c2614c7d98fa061c0c581831df935960268dda9ac731fc92c86989ac31c7c00f80190cda139ca4685592a5d357e2ad952e9abb17fc63f95449ab7452c6acc2f3200d355e2b9857b295d35563368019003e3c226a8c049009a374c6a6c0bf1bb5352e207835117ce44ea6a4c39f0bfe22da5fbc7210e9e2fda62ec10d18ba56126a3d58d24a604326a2c5df05a217626a1c39f0f7a17f2032c06504ae17fa6a0c4f124c531b61e88c6c925311a44944d3f876a17aa189c0df062534f652a87df14a131f68278c7d1ea534eeb00826c9a571c2c2b88d2389fe146a690c3bf076a329208fc11f0236166a68ec47108de02c268cc6ed2cb9345623783430945344632c917091531be412288a89a030f3c39e4ce58ff63ce25dac367176a47a2667c7e1066e1232665c5650b49332609396c2998b242435e4bab82ae11dc5d54cad888e1902655d405113618140fe828c995310cc5de4c9f844254da64ec3cb068a126a64dc45d0919325e1e184390935324e09a812f25121cba648c68311fe4afc35d43b3a78a02ca189c3b30625323e4428216991727444ef853f1289267e4bf898b040e267a642d2c5030205b47854c83878610e424e4c818e3e09541d54c7f8d32095434e4c7d830a062c77b4c7b85a64dba63cd6310bfe12c401a4c778c861a6228bc5170a324c3a360d19f019a)))) (q (q (ReplayFast.packedGroup 6 0x3bc478d97050ea2358c57a8a4d052e29fa20fcdcb083e2bb26e0c60506ba313c1e78a9d0c1e27da69ec60509be197469e4d698c0e182c5034d3d979a30e6304860715d92f3624180b519822f3461c4c4f87a60d7261cc605095e2bb475f8ad10d6a393c3398e211c4638c25e6c4830c0a330425787230fc61c9c3ec8ebf159a2bd4339871d0e9654cc71f952e96d31c744eac74b1de125261d78bcc9087037c81d4783a4420afe15f8f4d1e760ae4790473b9a7a2902253c4ad2296179c89f4403895a459c2f39172836b1bfc2ef40b5836a35a405a873b095a12c42fd8cc109be00b44a484030cee4e0433a82d105ae129c3c18843159a18243058aed24ea281a421c6071b72183493a8ad08f070a8c66089490e7645bc8d7911321be46747b18ef309d6064c34187831085129e26f81b51ad202d439d84030cee0b5c16882a30cea33044a4802d09624e0425685fb094e009c5708ac913aa45bc8d7911321be46747b1804109d6064ca4e88431342469440e8805035e4d0caca900293ab36e4309927515c91cee25684b10bf633041c783991c5a38ec7258e55093e122461c440389be33040da80b50e7619e4a9989491ad212bca978f1b0805252625684b10bf638f47268f051cad100e0da8cc1016a1ceca99888f09be19e43bf8402911f00cc00f890f24f608ca201c4df198206d405a873b0cf21d4425684b10bf635a426e8031048e223c727896312922bf4545860d22de46bc20183fd0e9a1a0c4d98a6d02d2296423d936292931f5c4a48a8306860a5c528496395ca1f5c57449498fae1a04505860f235d223e66081b5016a1cec12384df0cf21d44a9984ad096217ec6b4801f15da2b8457a8a7f0fb22a7414b8a4d08de0d0cac18a0724424d8c3088c4f1cc2269a14bc2970d12445a39dc4ad096217ec6a286730dfe3afc5b483451dce0c041fb84239b722bb4570841f8c22281a1fbd1af22260bdc8014301949a29443ee8a54816b35a40da8cc109be12b4a6083f70602392c05a841f1ac63c6c75f8473093d107e05a81b507ee0c0472584ad1ad245bc26f94c1096200b40138677270247fc33a82a305ae46744b190df0ebe3d8c73084eb1086207440d888f10ca108ca348365234a416439d85ff073e224c4a4841f0e9a565405b90028e77137c77b8698816b06d41fb83011c9635a48b784df29823304258802d095a0e4c2ff869b24c21a64801873b16d23c6c99287090cee47fc16b8341067e437c7b183d71de627541b280b520b204ec76f4b6989be19e41a08ebe8e77137c2588ef10e962da433c43f789be19721aec4df256e1cec37f86748603137ca608d690602179434d92610d324f0c1fb860f0c1a181c5688a0b15060cfc95d946d14620d7455043f7860217946b484df0d324f0c930869b29822bb453f86090c222b34503833f257651b45168a9d06bb3c6c1fb8e2c8603137ca608d69036a330425884ad06022b8493e85ff14c20e6c1c9839f18fe3c9c56643018e7235a40da83190962007c2568dc106b20d6c1c78399073638b4371835d0bfe127c1808d7d14f5370626f94c1198212c42568dc124fa17fc5308393073e31fc78e8ad11e4f3c6c24f8ebe9b83137ca6086991b8251b478d920c9e3b33043ee861913fe283478dc4df096200b4992874b124135a60da8cc109be35a478bce4d1e2e530472b4f17895a38f438f8f058bce1aa45704d698632007c6b441b58632330426f801f0b5606d47828d699ad21b8c6e993f91a993c1626f82d50cf21c6c38e8e19048e3c14786ce4f15ea2bb43ec8a9c9e0b0b5400f8443013638741578dde9def137400f80310e964f0c9ae8ef7021d3bf666092872b0a3bd63a58e4e93ab33044ea8a5c9de70a8c6608acd1de62a7477a8aed0fb22bd43a593c3250e25245334ef5ab0a1bf45338ef10ea22522779c34513a6281c1038a669dd7137c2578677048e1d2c9614e6795e2299c200840d083229fc54e89a708da399a75fcebf15e22bb43ef8a9c9dcf009c1a092269c5f26bc4d38a178fba26aa4a4ccc107ea286c53f87db0fc62a2c4a48a8288471d7c6608a170846299c4eac7db0fc629b44a48a6892371d2c34fce4f15ea1f6457641b589be16ac660801f27f21a7c0da835906b60e3c1cc86cf0dba38b46ed8e15030e127c2448e1b14e229744c983db08020d947068aa51c0606643cd469f803e4fe401384cb09be16ac38d871d1bbe375470c8e2f058a091c7738673016a5114a748dfe848f28e451687d7146106d62658cc109ba00c4256869f1eb639dc7a681b51dce4f0c48d8f5f1eba16741238f6102d219447854247a9c61ce4123491b89be19e47978cc11dce19d426e80310ed62bc454383db1e16059c0b4862908fe1654a718ebf180e1ce463241b58d3e3d3426f85ab1e423304258802d004e4c9448d8f2f055a27540da8a2d09122a741a09227286a293477782f71ecd275634f8cc112363cbc25884df005a4c947af8f4d09ba00c48fc81691e1605fc1ed9581131d06d67a684df0b563c8466084dd00623cbc15681b5143628e41ed87db0fae3c2c50f8a3102d20f3cac541b589be16ac79081f11e9a0ab401384cb1cee12b47ad805919821374018867313aa56147758f6709e23bcc9138eef05ee06d451e81b307b605a47854ef3998219cc4ea8eeb1ece1bf400f84cb1cee) (q (ReplayFast.packedGroup 6 0xd766608297016a451c2e080b51c420a5c8a38e23095e4b0c2e88cc109be137425880310c5219e41ae8aed15e21f4457a847324d6320c53f8a67080244ec16f843f1e76269c0b3816f20f90d7605a8cc109be1284ab582df25c63cec83e816f142e26ba179c297016a330424182f306ba451c29785c18c523afa297c2f30e990e2e23c929686bb0cd405c42f3816a3304179835d0bda1e021aec48b1c450bce05c80b505e6122466042f3866a44ea060c033003e174c11c40b985e602e437e871b0716137c258801f095e00b401889cd270e27641c783d3128e1e0499289f10c4a146c4fa89f9021a0fd406f904a81730e2c17980c106ba0a5c3278cc109be12c425784ad0c8202e48f7847d0cee18c4a358ad5195a15fc2e083bb0fc647e42c889db1582045c2978327864e2ac22e0c4af15a22b945418a690b520ebc1fa86f90b8223944058a7701b21a7c55988938e0e15dc290469f81b2037c4b78083027d02e6660838b01721a7a320c38b0172330434f82f306ba0e2c05a8cc1095e1c743a592c30bdb122c710438b85e602e41ae80b51982137c25789f70716370450f83ff0e3a1d2c33b85d32586385471082a51c350e2e05c89f705e6330454e838b0c82393a1c5c0b905e627dc6568a5d0ce62a5c37c80c1052e193c25884ad23de11f454c8ebb28d616a433f85c111be239c2f683870716224c3208aa0912715fc2578591152614bc54783278e0e2cd2179c0b906ba330419382f31d7d1cee57e87d515f10c9e05c8c391981030605c8cc1018227dc1938a0d0fc2281a193ccc1016a02e406089f70e761c6c4f786fd140e1f6c1938a0f1c42275239dc9f714161f8c50346258e36137c258802d0ea24c94b5143ff9c9e2a72177c7d915e9030605c835d198203041778a4107fe0bcc39d43ff99820ffc52c871d09be1e041cc8ebb149a1a6c3f1862514a10ffe3ed8a4c85df030405c835d016a330426f83ff05de3c3438d87810d3a388470d82f11ca90bbe05a80270e3a224c3c080b31c42386c1778dfa9127137c31087778c4e1a6a310c47f1d750ffe05c835d016a3304013862105e60a0c05983ff0eee2be43ec94e316011dde66087df0faa538c57e43ff99822a9455087d129c62aa2060c0b906ba02d466080c10c420bcc39d8d5905050bce26f862b0ce90a0e6ad828305e60bdc87d42839fa60bc47ee40c1816a0d7406082831126132c47b42838182330405a835d01720a0c00f92210eee02d466088a909122a7452e8a4114e20ffc19490fb21860f6c1b2907d032a4112454d13b11522a741948a40915322a41928a4c915333043f1832714a219061e989cc890f290419d8a4c857f28c43f18a2c8507009c17082bf1b8230d450f8a310eee1f6451c93c323f2286c0598d7d2d5103061ae80b9052e02d4660801f01820b7491040c198ea174c0fe864f09be19dc3208d590182189c45440c18506030424388f11e75030689d8ecb01823d32716c489091644ea454ca9d14ba290454b88a9153131d62e9874d89be19d205cc35d016a137c26e84af0e9a0f2c63a80b9093a0e8c1cc847308da38b2310c4df0d36188433a40b981720d743a68c75186a109c1e580b509be137425784a3073211cc716c75d1c2102e663a8c3505be02d438f83a3074e1c747118c77061e377c6ac80b91bfd31d63a683cb06ba02d463a849d0882137c31686769b83137c315867698eb02d41d18399189d1d3663a8a0f0e9a330450387d70fee282a63acc750e9a02d400f871d08e612743c084411c42386cb3f8e15054a27aa63ac74d016a0e5c1c78c4f8f0212823a6ccc1141a137c50386750fba5b54505435d99820d743a68c4f09060f3c1e586a18d4237045064c4f99823afc6278c39940e27dc3f08a0c8e9b0d7463a8297016a451c7258e4d1982137c258801f005a00c4992878122de121c35086ad235e1a643a5928726ba30e44fb8a5d151e0f443a689589873007c01883cb079a27c44fc89470e9b043496046a1940e0f2c54e435d98ea0d746608297016a451c7258e4d0f0245bc24384b109be00b499292b70d422a7455086ad1c9e46bc3a58c3f07d24d742c88a8f232614ec54946a1852e45bc05a91471982137c26e80312c52127434d847108da46bc0b486ad0e9a29fa1aecc75052e02d48a38cc109be0d7433c86751d7e30e41cf8e2d0d41356601392268d43280c013846f08e611c44f78a0f0d4202cc3448d589b831f745054c75896212b493e85ff04aa27bc14b80b5004e31d491390029b770e4c91d4d3d896212b454c927d13ed2f3625884ad159249f44ff44a78b2214c214bc60509be197405a8cc1094e1ad471086051b960a5c25884ad1a7a3afc72787811e36352493e8a61179a2a5a6a4cae50c262b2269ec605016a330425386b50d52452c61f8297096212b461c8393079617fc6dd8ae4987f137c25884ad1a9130e605a84a2894f181414b80b5096212b4570927d0bfe0e4c1cf835d14c22f342518a9c852f34f46e08c39198218146e58d3d1b82107c2f280b509be0a5c35a860d1c42129c5508ad1116e1a6c1e5849d049230fc716c22505190a5e66086051b9634f46e0841f0bca02d45668aed153a1c9c1e58e2d1c7e0a5a716ccc109be19e457882250fa255f41468af5073e09244374dcb89be3c5a14bc673145a1c1426f84ad0f02) (ReplayFast.packedGroup 6 0x2bf4239926b29f611541a282cd1416178456886552a8d171666084b1095e29ac57c83b50fae1bbc580847324d653ec22a83f3068a0d041668369141a0c042f0887915b221641038c2a853f030410b8cc10286007c0188165021e2f1c71783cd063201ec05a8a450a2648cc2d2848f09964bdc0a28e2702261f1c33f83f108aa0d141a08ee706020a7c5438af913c62834690835508c61c4c440429f8ece14520b2c07b099604fa0a1c217016a330426e801f0062041c34f8143190a26bc4c5894117a215f44cb80df20aa1d9c82d4143879e1c6c10b80b509be1374019801f004e00c4ace816702ca4b8c2138ef10dfe0a7c07f89af130617140a1469f8182085c05a8cc109ba12c425780311c5e321407f886d02ce058c2be869f03f2196432d8ad915f21c2c3eb926b16011a7e23684271dce127c2ce8c64842f007c04e40c19982137400f803109420304ab58439084e11040b3821709460f3c1e68e2f020e1a7a1f0d07d02da411210bc4df004e11bc23984710d3a02cc1418a4d14b21f4c52a40c1816a330426f84b1004e12b406084a3073e11bc23984710d3a02cc1418603149a2964524868122961acc8d940c1894201ec05a8cc10066007c1cb838f079e0f341e18281018235cc10b40c1803e110c04d81dd0181085e0ee81f9946a28c43ee8a2c818312c400f84af0062110c02b8983020e03fa03dc0c11ae6330426e84b1095e00c46e5821700f610ac221816703f228b44d380971bb63c2c02b81731ebd07e6060807b0886085c6b980b51982009cb8c872f235a3d8c88981f9056e260a03dc0c11ae602d403d97190f0202e67b180b7017e316c76f407b89be085c060807b087648c46b980b5198212c401384ad15e22bb41f080b90fa2176413680ad15ea1b2493e92bb08e621ba3c0c0b51982009cb8c872f8d5e1aa47b291b3016e478480240b9818201ec21d8cc12462085c6b980b509622bc457683e10fa2176457a86c9017101ee6609231042e372c0608d7309ba00c4acf8e2f00f6059c0b181f90e5e2bc457687d115ea1d362ca87c88e5f03046b980b51982009cb8c84952b321abc320d5431ec901ee66092311c5e03046b980b50962007c018869f00f61094083810f24962084041872e87c31904516407b998248c471782170182567c6e58d73016a137c26e845506e60ddc778875d00f628b404b812b9e6a3d9203dc473016a03041b9814706ee33046e5801f00625c64095810900f604e4410412b803e12bc0138031095a19ac28d88210b3a003c04283e10a6204ac49e4217a46203046b983f3016a330426e84b1003e00c421c843f084e11040b38e2f0d3e0364083810f079a492c10b9719068a1cbe14b81f983f23d8a10bccc114ce2bc45768a7f159a1f441da8a7715ea21cc23988850946085c773929b13b51a7e6b98c848c832bc456685c58066007c11d865f070f3d94aa090e0818302d426f84b1003e009c25684a1070e030493e9705068a148c913869b24420dd45098a31145218341fb40c1998202d41c384a1003e009c2e291ad0d4a46bc61f80c129f60d0404292211dbe02fc7b145c5998202d41c384a1003e009c35786a9236630fc8f094fb010a1452297c0b71fdd0e1e250852f068229347738345096212b406085fb07ee0e1c570452f816a007c24ed22106ea28b21c3cd69083e2b3437f8bda8183137c25884ad187e1a6c060849e86eb552c5bb82b715ae440a191cacd0cbe2bc2179d5831eca445487085ed055e27aa14bca611b1509b62588033003e051c2ec8375046507e67258e4d03f205bc0c4909f233a4c246bf85191de102d614b80b505e609b46ce831b81863d8a060c3930bfd02e62ca8420816b0bcc26f80b90cea174468084df017219d42e882f304da02d466084af01820e1c18d832325850c6e18d84a0870f0bcc05a839909450c8e26f83a3074e3874a608e57061e0bc4180431b89be19e421384dd0eba11cc25140c189be19e417980b51982007c0188397071e0f341e18ef1094210fc16f92e3020e321471740b98172096c05a8cc1003e03041c3849d06360e5c1c787810f063baa18dc2f313a609b405c80b5067228b4533831b0406293470a8e190645127606080b904b60e1c136833905e60f3c38d89d304da02e405a8a2d14ce0c6c1018a4d1c2a0c8e3c0962881830bcc3fb80b505e611046dd80b904b619cca2282970c9e330426f84b10066007c01684ad0c620304301943508de58a4641838f075a0f3462593250a5e0c8c56e8acd0fae2b42191c4af040e1be42e290db11ca233c405891906d60364191849d0c4b1c1c290452f94ce29a43eb8a6c893b2acc55887d7156d0c8e06f85110e5e25ba060c0b904b619cca2282f3088209b405a84df0962007c0168031095a11cc3a591ef19061274060838f079a4c949ae810d0c4a0c8c5668a6712d614bc5584625803e00c40868a471476253c521852f840e210a1c3c033003e3d62179c26d05e6584405c435d82964222136c4df06ba14bc33a426984da0e1c134452f86ba02d47118e2105e602e412d8cc109be12c4019801f005a4c943c0852f152e2a7431290c304724a1c3a5938707fd18960fe82071dfa29722f6d6ff04060814531452f816a38847118c4e86bb02d47118e21052e451c66085d321860d743c08673227643ec15686291dd5))) (q (ReplayFast.packedGroup 6 0x2a7405a8033003e1274b8c82cd111e08ea24eccc10066007c2e0862f047107e60b280b5198207e43f08baf093a11143c187f7059a499c19a869e8fef330405a865f0fc214545668a67040e1a7e2918a068cbf43843b390da894f12bc25684a6893b33043f080b50d3e1e0c180c515145a2b3424e865f0602299a34fccc10ebe01ec3fb8ebf0066007c34f47f7998202d4019801f0f0649ec11d890f04fa1f2624592668f0733043af82bf80f63afa0fcc16500f602d46608033003e07e43c1879d0892112c15f823b0e0a246c3cb42bf816a1e742258cc10f920e1c15f47c9816a1e742258c448f0707e43c0c07b1d7e3302397c4b1040608145358ad906d71c342f04331823616540ec41f982ca07e4198842b06d61a86222958486d710ac53583af0a4629ac05a851515b21be46608a0d040e438486d86a107aa2f1c55a874121b214441b5862310e62bc4573871391ce1a9448a46a1895e1a8437dc7010a351a864b9801f00622ad462e88428a2b12c428a442b816a12c421586ff0c521762215c033003e4e1c2918238866307e405a8033003e28d421586a115b208ec11b890f04fa2bc4198865922911a86019801f24f61a7e9c382328a2b1bfc2f0449dab0a2edc0d08386885707e451a80b506d107e60b280b519821e740fc87db0892112c019801f0dfa0a7c11d8a2d06d3007c9108386860343841048a2c83f3059405a879d0892112c019801f0dfa0a7c11d87970e9628e453681f915ba1964397429f896217642f0862b2b0507e637e80b50f2e1d2c57a416583f226ac0b29387131505960fc89ab02ca01ec4c980b51982137c00f84af00620d841d783011282041c14f89af0f3a1bf41f985210f2e51fc4cb92e30ea226cc37d80df259e11344c787db20b641548178873054613a42a688850ada5694465863b11e90a7e03d8993053e3302180c1f9135601ec4c98cc1260a26bc14fc7e1134d07e603d899303f233020b2c07b132633040b289ab03f31f8c4d3416580f6264c0a19305128215dc4cb8031003e042426e84af095a59cc9c38395131614d406f899b0a7a414a0a1ccc109ba007c2578031135e15f43ef89ab178e4e1c380812b820e147a08fce0300ad03064049149222a0aa47b2407b80f602d426e801f0062030408f812b07e6050c21c843f084e11041a282d314ce269c0b38a7f15e2281c1d88c850dea132c06c810706d24bdc4398c8f13b5050e516814304fa05920a1ca2d02861e0a0b2cd73070d050e51684dd006600c4212843b02ce085c4d3838722fe3212095c11f016a007c24e811f01820d045268ee70256050c4858165079e5614ac58e6713b6029c7f741658182007c0a1809d023e04ac5788345140e33040138aed0fa22bd423993c329f64d8c53f896b010a299c20080771d95050e08f812b15e203041a08a4d068a281c18c807b0c0a02d466084af095a0ba40fe816515da1f440a18af5094e2b020b2c033003e0f3cb47414399821f443748c5315ea14fc23994fb12d504ae08f80c1068229341a28a07063201ec30280b5095e12b43ce812b05d216740fe87f70aee14c45768ab1158214ec628412b816a007c106809c823f030403d80b509ba00c408f84cb0256050c3ce8165068a0d04773859d041a07e40b38217016a330426f82e9048e1e643a5869d0e25091e019801f0e0a369a0fcc4dd006211b43a8931117be31940b14165816a1e744058cc1048e11cc2ce946a828704ac08f80c100f602d466084dd003e00c46b984410856110c21e878102ce0e1c12389830e963214a72810e82571fdc08fc11f270e047c05a8cc1028635cc21c843b03f238bc34f809706e604aa0a1ccc1023e0f0c26e84b1095e00c4256849f2b160e841cf846f08e611b417981690a6a180c180859b12c61a0c14f411f818201ec05a8cc10286047c26587c90a2a1a9440581f9068a0d04773886d00aa242c963886f02ca02ec803416599820d041a2848309be059434d86a10c3e01dc4b2865512e521be75c8ea11d963b641b2813112a121b626f8033003e0ba4129823912e2187c34d45158996145440581f88a2b3b9c28a480b803e0a8c91083748f9310fc0fc87839ae61e041c3cf35070d1e0613e958285e7137c11ac46f2d15059626f8c0706825a2a08fc165023e0f3c0a180c100f602d46608033003e132c39e86c90dfe167421082350c5e5a3c3c0834124420bcc79a86a51696465c09a8ee28f03009c060807b099602d466084dd0062489c1a5843f180e562c23681690e270a7c3528514853f12b48cb918b235245cc32890a2846b137c311869882cb047c0a180c100f605941e784df09ba007c018873d19321b24086862f0c461a6445b8421093e35cc0d585952d81059608f83cf016a330400f8031193204340b2919f20b646540988d8282cb1a948d0919720ba1d9c0988972823f05941e7814300f6047c0d2849f099653da08fc143079e030414f848f087e0684060807b09960f3c38d80b509ba339447486c90dfe05142d28235023e1f1cb3c871314d628d456c8f350e5f082487047138a2a3cd42e2c655144d0a7e26e829f018201540d7429f832a065c0cc849f2b1611b4ac04143853e050c26e803102c601ec26592f6853f050c060807b0c0a02d466084b1003e12bc018816501b2043c5e3829f0a3217143ee87d314d2) (q (ReplayFast.packedGroup 6 0x1f605a807d0dfa037438d816502d61374258801f095e00c4b39809d071e3bc402b875102ce052c0c08f4d02ee3c2a0a5d04b205e05ec77c40b580fa1bf406e816502d602d426f801f0f3a1e5c971826881bb037403e816502d6007c018814a81b7037403e816502d6007c01880db0297043c5e3810681b701ec0a580db14ba2a9403e816502d602d466084b1095e0afc5d7845124d61c04547856703f1052e03e816502d602d426e86fd0e962da43cb838f2ce5036e0b2816b003e0374018807d01b62f1c08784dd0afa05d435040db829605940b5807d01ba007c0188107057e02d466087e103ce416c53380db12d50afe26e84af0afa1c0428f41e79982059420980dd02d601ec05a932308ae03fc16987c8829705940f38972823f2edcab08bbe81bb4e1c03ec07b19823afc03e816501ba0bbc54183f9023e00c40b584dd02ce0afc8fc89df029638345b483690e120e2a177c07d023e1e04177835d06b21c245b4407d80f6330475f807b1542047c03e816505de1b045b487050e122a5c31286170c1234f2177c11f02ca05ac660801f006216f4312810f0e4e1c1c71f8b68823f00c40b2816b09ba03740b3807b19820bbc5508aa90fa22a941ff8447023e1f8c196411f80f60bbc2238a5d1542330455487d1154a05940b5801f006215dc087811e888f330403d82ef07fe2a8455487d1154a16f432f43ff888e0592177ccc100f6393c1778cc100f6393c576438b895e30f4224436982ca05ac258801f095e00c41b4857700ae29a40878ab301c2381215fc16502d602d400f80310f3a0da42bb8a69021e2acc070904a81bb05940b5807b016a330400f8031057e393c1c580dd0ea21a7ca72810f06ba2bb21c5ccc100f60ffc15fc16502d605d41c5407d998201f415f417589ba00c40b3874d02c5037639d87df0fb22c0203ec60502ca05ac05a8cc109ba00c424e862506b21c2434f816716d216f403e87d9088e0cb40ba857712ee2adc2a080dd20a5111e0b5821680fb1c240b2816b00f602d400f865f013632b422389f70f3a0e0c9f083bf0aca15dc0fe822d12b22a3c54b85411a321bb403e465f806205940b584dd016a1a7c0b38c848b7b02d434f816502d601ec660801f0b7a1e7422383730fee026c1c387d9143d16f6018816b09ba059c00f865f0b7a111c1b98a1f01360e1a2dec16b248216f40c381711e1516f62de90888cbf0d643848b69006205ac26e8167003e1f64545857707f204241e3865f0fef0d643848b69003e111c1b9809b070e28e2312c16502d6007c0188625021e15dc3f1c16502d6007c018810f0f271c1c257851a8c4b059403d80b5095e0d7452e83b50dde047c3ce83f30f26246443a8c630c4a2a3a3c9c3b5277614745478d190f0714ec4ac95711525047e03d816502d6007c2bb8a8f01c2047c8258187013a3be2360c16b09ba5674701816d1c190d7666084af0fb21f8c449835d02ca05ac00f8269016a1e740b2816b09ba007c0188167086a026c07f46a182d6007c134435d82ca3304360835d0912412a1aec16b09ba00c435091f902c647d43c1835d14b60384539435d87f20d723c1c9c301c2273a360c4dd02d612c425780310f26047c350871d23f249ac02b81631c1a276c0a58a7e8d432adc0708a6c823f12c42578e05023d12760b2816b00f612c400f84af00622a8424e857715660da4534810f081603847028e030d410da6660816500f62a842bb8ab302d602d426e84b1095e00c41ac869f02ce2a0c1fc836902ea25bc06e8e050d43015c82541758e120d640b584b1095e0f1c9f0838100ae55847078e0502ea377a1b4c16b003e00c41b481088d3f1c243a884310f310da61e3870902d61374018816715060fe41b4865fa4d24224716935b0b7b05bc7a64369803e0da224ec4af187a12721b4c44706e6026c1b4449d816a1e74660816500f605ac26e801f00622bb4727947f23f21c240b1810f08920cb421a809a889305ac00f8031021e05ac26e801f0062059c134c09d065907e6070905482cb07e40b2857b04d21e02215c4b124e509a621581f902ca09a42249585034a2eda224c1f902ca01ec660857b1d7d0da61c38a3084d301ec660826908923afa134c449093a09a453583690a4628321b4c369075e02d4660820721c216f486f862315e22b9c19b86a510fd16f666086af15e109a624e836903f2059405a8cc10cbe1bc43f08da314ce129c1a9840d040e15e456090e11c2e432c4a48ab109f61d840d3887310f2203479088590b7a122c05f82688cbf0da466087e10d3d12761b481f902ca01ec05a8cc10af63afc28a8ad90fc22b321b4c07b016a33042588369093a178428a87051d7d127603d8a9706d207e40b2807b016a330454e857b154a3afc32a90e10a4627dc103820514ba1a8450f4369889201ec1b48cc11d7e197c9c3849c8cbf00cc00f8956889307e42bd816486d307e40b2857b00f602d466084b11d7e1bfc2e085d883f3059403d80b5198200cc00f81f90cbe2a943ce844908960da4119823b0e0a49ec3cb8ef515390da603d865f154a02d43ce844b06d2287a32fc07b016a33043fb865f028e2a5c3608767235a2a7430386151a79197e66080b50fee197c5d7807b0f06145454b862f13ee081c1028a1f088a29723fbccc10ebe01ec75f8cc1016a2ebc3af938700f6) (ReplayFast.packedGroup 6 0x18143e7801f004e24a44f7834113d6488432d91710c82101420d80ad13ea2ef44bf4241840a01ec0fc84df0cf219d4b6385ab140e181421189f7048207a44bf442380f61f3c18c84990ff61fcc1a0941b1416283c4f789f10dd20ed44124241848207ac4a34267a7861ff2120cd93185227e44f8840d2ae245a431489fb0a76282a10bc9f1081a27da0fcc20500f6085c4108a0709be12c425681f90cea19e42978db90bfe357412a824083f301ec41084b1095a10ac0fc86c313fe0a5c6b487fb14065c841a741f98856007c013807b10420214ab889fb0b46003c258890b0846176492586ff13f2282c0fc853b0c8245a43b7918e842f099c0fe860b042e2084297c01f27f214ba305c26703fa081410b842b904201ec2d1842b0a5f316c05b8f62885731ec8d6916f0ede4672133c4df0066007c133852f046e08cc33c842a8a5f099c485820500f612b416682d10b46133400786410c1614bc3b780b71ffd182e7a6876f1ebd17c62a5857d83824d82211c033003e08e4ac6829684cf437c10bc07b042e137c133857d028e06d421186788afb2b343078ac8836b12c40da41e783ce107c30c8ae084cf01ec26f84b1095a17fc2fd82550d3a09063f9834e842f137c25884ad0c1618545308ae10bfe17ec12a869d0fe20d3a102ca0d04822b642be8205042e437c30a8af0842f08141208ad9042e2be450682072b1a29aa102c57d04822b6450684df04ce28d433d820515e2196487042678afa090456c821715f21c6c50684df09ba12c42578267040e29ac1ac87032b0a4e1c372842d0fde1d72133c57d04822b6410b8af9141a099c5359585270e111424b89af03d22a92133c3190762099c429885510ae239c46788990df20c6425884af0c462bc457388ff23d2245452a86a50d020d046608b01154a1cc4935889d150d099e30282670486188c573457d842e2be40198241003e08e438183c9046e57fc2be873d0f9e181438d84b1095e1b943a1831915e217c4552834f0fde2c0425884ad08c25cc4a38867f23d62b9a2f8c7cf06320d043f88a55160211a623497328afb085c57c80330482007cac682388483085c57c84df09621bfc1208d45050b19e42ec42419d6e085e5068319077e085c03d87cf050a29541208af1069e0d2c30c84970932506c53596db123e2164484826b00e6208430f8ae70d061aea142c07b141a0efc3918319096212b457886190afa0d0455287fd23de11f457382430be2247c42c88db04d607f414245f1941a2bc430c87cf077e12bc39586e70dda2ad42d1851a850b2834121861900f61f3c10b83bf063201cc03b89730b425cb409f867f01b21f349b98211150e5b1c1428a6b078e55fa2beca0d15e2186403d87cf042e0c6426f84b1146a19e42be86170be2051c373866a8c2f01ec50684df0cf228d42be8af10c321f3c10b83192b0610ac30b8ab50dda19ae4ce891f10b2236c30f824315cd185e06e80b512e607944d7457d83fa1cba10bc07b141a1ae452a824115b2185c1df83190f9e27f448f885911b609ac0fe820700ee29ac4b9834f0cd613740188497003a30a408d857d02c6085c52289ae8d73283456c86170e460c6425884ad00f61f3c4fe891f12121bec11f824315ce180c8f7867f15e21ff435c83410cb228d237dcad9141a1c8c30b807b0f9e27f448f8859077e0c6425884ad11b609ac1028073146a0d043fe91ef18d104562398114853f1bfc14f46f78816302a2e4c6470b911b060078c728d4312bc602465f89d22fba312c2d51371187625488b287c71c741f145ed801e3b2a2e1c4e90ec910462088a108717120c1c545c18fb65c2a2dec4ef2bd916a61e08d188b330f34a87420d8ff208322b3c5010b3114861c8952289f70234456414d82da053224ed1fd2ac5112604694a2888f01a497443ff89d257421c5d25f2e190da60c293b886bb13a43d543538e36584a19bc4e92c990bbe27495cc857f00f497342bd89c256ea134c4b1095a56820fcc4df09ba00b430296ab01060a5c13682cd028d079e25884ad0c0a107c2ff8ae483c317b44ff89f1041227aa0bdcaf5141e2ba456e8a6d0caa0ec41038bb4820b09041218a48816b12bc0828579016905d64fa807712a9050e0a18983080e286a0a1c41b080a263a095c5650a41045e0dd9078822b137c26e83a308da0af206ec4af1221036e06d81150c52037208ac11519822b645788117156a1bdc06e85230c0a188c506938715ce0edc19b824314d616a4103826728a61c4c4294117803e12bc0188bc70e0232640ba83c90255045608b81e901b6050c08a8cc10fc212c42568da315622b3425391ef0de62b0457085230e3213ec6b485a9140e4e1c5338353040e25244398879101a23843b085c2822b33043f08483096212bc256927b0dfe187479c8da31562281c4b58ae1094e49ac37983b70e2e090c5608a7f022a0d5422d83fb10fa21cc9678a670b82243a08bc0db1982045c6d194e301ba188c7384143895e1c040ba81430a35045e06d8cc10fc2368c52689db094e2b0438c811702f62b3437f8f3903c225aa0bdccc10fc2148c5039387076e0904533820717c105d625785790df5059621993c2829711fc5a240dd9aca208206dccc109063afa05ac70f0a4101f655880e114cd01ee66080db00fa368c03e80db00f633045548c371549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c53180df20b909de03d84ad0962181493e84df15f22b440a385df0c4a19e43868345067e29a4550869b081a100a120c16503f2036c25684b10c0a49f413d808309be259c1208d49028e19e41a281eb153109060b281f901b612b4258860524fa09ec12d808312ce2b9c03d84df095e06d44a68675179a2abc32a85a1232a14c429e8abc82cb373406dc1f904820594191833f068a0ef413b827d09be19d418c80db00f61f3c2d0862f0c4e1ff4102869b26e60a2432a8a97148e2b4456483bb0d06032a144c07b0f9e2a745268aed14fe11741dd83fb289d05960fc83bd0512137c120867502ca17567708269817e3d920b2c1f9077a09dc26f82410632007c9108345067e059406dcaf115b22a9452a80db0f9e09a46488ae684d3036c3e784b1095a09a43018af90cfe171637582678776032a0b2c77703f2007c91082d3068a0cfc26f82410cea45c4133807b0f9e0ef413b8319096212b43018165153a2a646488a9682cb12b425881f9077a09dc301801f24420b4c1a2833f09be090433a917104ce01ec3e7809d06320fec31787fd02ca29fc53c8c9114f5099e03d8a41081a0fec51d8a3d1456099a1dec4df048219d48d681f9077a171419f8a4d095a12c493e84df0d36009c91383f68b8b137c25684b103f249f41de833f0d36090403d87cf0b8a2b245238683235d171625684b103f249f418c865515ce324452a43bd8482137c33a91ad06470c8c51a85c514590c8e191865b0cb22b62120c241070b1f3c03d4241998207e426f84b1003e00c42569257070a090411283451a8a051c3fe870b0e1a4fe431293c3099a45bc04185a3021a06c4b378d510dee262a120c4df0cf209021c2c62d03f109060a3827b1041081625886e70de21ba42f08ad083f3081403d83bd048207e430287cf063212c400f8027095a175404287fb0fe616841c2807712d625bc4bb83bf0dd2032c3a289290cfe1a044a791eb12cd0e1625684af0a62183c3a2838515822bb435c896a8c1f12b4257853112ee2bf435c8ac6870b01ec3e78319096212b4494838528e25cc4389867f126e4a4c4a18a5123d62b921c2c07b0f9e0c641c283890c1e09ac528885b06822434518865b0d791c4e03d87cf096212b43d894710cfe1c4cade860314a208fc307471395ca259c55e86b98a7e3b622eac07b077a1fec10281f904820ef426585d48c1f0efc307461780f61f3c35c45d580f61fccab884990c0a4bdc09f96cb028a0e741d48581004e02b403d86050f9e0c6426f84b1095a01542ea83410d3a180c30b86b98d761ae452c868315d11ae603d87cf0e8a24a43408a488c2f241c482929325be250c5288a3f15f9175603d8319095e03d42ea86408b0301ec3e78ac115da2bd44ed86e9133a1d1423585810f66245a2eac60500f61f3c32d8655137628e4513846b0e8a187c71b43bd8482081403d81f90c0a1f3c18c84b1095a0d441a784cb0b42185c2ea83bd29ee1ae43fe8aa123de0efc3748943019618c454c891f0cfe090c42c89090f9a236c35e86c903fa193c2f043bd8c0a01ec25884ad12b201dc1de87fd23de14ba1dec959077a18143e787ef0c52188c5548a990d021c4a2eac319040a07e403d824106a20d3c26585a10c2e18143e785d508361fbc31486230e2e07ac4b34717876e1c4c34081eb12ed1c4e12186bb120e23ac42b891504d601dc4b2441b876e181403d87cf096212b43fe841b23de090c37d93730cfe5cb4380c1eb12dd1bee0ba860a8bab0c6410281f900f609041a8834f0996168430b86050d72106c12185d48d73188c35c441b876e01ec3e784b1095a1ff48f78ae50dd2250c06589230cfe4a149b9841b14f517560fc807b0b4612bc2f285d50a361c2c38086308bab17940fc820500f6132c09f805529ee54b412083b706320d441a784af0b42185c25887130df6175437386e90dca1c6c55946fb80f61ae43fe8ab30eae250c37d8a728e2717940fc820500f6132c09f805529ee54b412083b706320d441a784ad095e168429886170de6175435c87130ffa2b0c3ab894314ea1bee49192850835175625884af0baa1ff438d87310dc917562f280d90c0a1f3c18c84b1003e12bc018871d0fde1f3437286310cfe17542e8870d2e5a0ba408784330df51c4e0fc80270996081403d96cb027e53dca96834f0d721ff43db8713015a0c5a389c7570da21bcc06c807b0f9e0c640a58bcf26120f1c37d853b22d210341fd8a5a8df72a0cad18a688d7353dc26f87370fde051434c86fa8c2f181403d84df09ba12c42578a9d0c2e1c6c39887370fde188c34c86b90dca1d7423a81eb12d6051437dc3a52d260c5a35cd52d0cd707ac4b54617953a0edc03d87cf096212b43fe8aed23de1ba44ce8ae1123e248c1218859250a09ac03b896b027e036430b842b14fd185e9e183f3085a27b4533460b876e108c44c841b0c162a0c307c26b251e250a20dc3b70835182e1db83890486333c1fd8a7a8a5f2a8454c83bf1286090c9504423a526215c4a1826b04862b920bac07712b225bc1db894312464a140ba841b88b60fec6674241840a07e4120841b13ee01ec50386050f9e0c642d0842314161ff437483bb0e56032c491867f250a4dcc4fa842b88b60fec24644238c0a01ec3e787ef0c46283c501874508c251c220dc07b0fe6283c3a28497140e) (ReplayFast.packedGroup 6 0xf141c7811300f612b4266862f09be18b433a8205062a1ff438e86050f9e12c4257871124d61b943a195fb0caa1af43b8833b1b2d04de18a84ad095e044c03d85a10a62036c12482950b461f3c04b80730996020c0a1828d07220eb41e983c50ffa0c041a286c32afa5aec32787cd0cfe0e641de81371a521ada1dec701154104de3068abd14ca2abc09b896687332bb4560896b14ce04dc558434581b6092404b84cb02860a341e98083062a0a54089807b0b42137c33a8399044b0d141128aec873312b42578531235a0e645668a9704760cec8ab43998caa0d563358a9c84772b444b2853f157508961a28ae10c122b320a1c08309960c5406d8249052a044c03d85a3012e137c258801f004e00c41cc94c1116e1a643db84930fde050cab382250cf208ec113924b08ae54fc5c581aa847712c4019801f095e08ecadf9526844b07f4110822505b60d521cccff30621050e0fe84cb062a036c1248295022601ec26f87fd02860884112867506ab0a241a281f90caa46b20a1c0db0492009c04b847d09260c3497a93c30e3a020c089807b0b46137c26e801f0062488433c835502ce050c52289a686ab09fc00f81af03620714184954f2c89050e26e80310286059c8b88a450cb6260a144cae1153a2bb4566828914cd0d166a486070c1a2b4218ac07b01b6092414a809709be11bc3f98699061d0be619981658cb64522089caf102ca0cec552811304fb1fcc03d411381b6137c0898249052a1a620b2c4df022619fc57880db04920a5434c827d00f62b64122862d02ca25ca14ac4b1095a1baa13ec4b1095a47bc573860700f61f3c3f787f315f21714552411381b612c425691eb15ce2bc40898681160209f4356833b19821fcc552427d804e025c06d84b1095a47ac5738af102261a04580847d062a02b438e8e2118da25cca7182458fe607ac552411395e2036c124809702260ceca8c8aa48227025c8a540db89be044c34e82f500f61f3c12280db052a137c12280db0cea044c34e82f5012e099c243827d15ea2ba452c834515b909f608984df0d3a0bd412280db04ce121c33a809704fa0be4570868922950be604b84df02261a7417a824501b619d4133848704fa1d1403d87cf0d0a459432a84691b9a020cafd427d949a2924523868104f9099e3fd807a848b044c03d84df0d3a0bd404b87fd04ce19d417c824515ea2ba452c8add06520d16341827c848b1f3c0139227048a29345248a470d02195481480bd22c909163a2824515c22b24194868504fb19548b24245848a1a2413e893711d60d14576948715990d1613e893711d623fc568860d12510be603d87cf052b2bc452a8ae715b20ca43038c9084cf137c089869d05ea025c14a8af114aa2b9c1338af8852b044c3e784df0d3a0bd40139227012e0d141cc839f08b20454236849108e21c341aa829515ea2ba41338afc852b0bd414a8ae113ae0ca434280a71fd50a563a283cb0d1209f449a8937127221d4949829505f22bb453f8a67080232aa17cc3cb07820ca413382f92276421c1ed8a8286ab293452c8a51149228ec34094750c1a24bca0243458f9e0f2c26f869d05ea009c9138345149a29645288a490d021d14306849b07e635cc19883331426325c1128a3b13e6076a1a2c4df0d3a0bd40139227068a2b845768af50dd21d14344827d126a23641e58027244e126c1f98d730ee2193c198831d25ca28b2198c3311fd50d161e582f506520d54341834486ab0ca45748685068b3fac24d8d73066302dc7a4426786521a0c306862d22c5036e31580da8227044c239807b0e3a0e6425884af0f721b9437387bf0f7a11e401884dd08fe05a404b84870fde0bd43e78027244e0cc41a289cb13b6275c4ef86830c1a099a1a2c4ad014e078c26087171fbd0cc652081e3137d044e03d87f302250bd625884ad1b6d044e1988027244e121c35c86f7012e01ec2d087130e2e3f8403d87cf014e272c20181d903a62a4c089811b02921c644ac87ef03ca0d1455089930dd20ef40ab891714e222141aa874708c60bd41f24717895e12b4298872d15251bde35c848700f6009c9138097095a078c2d084a70dee3f7c7f28fe103d614ac38b46f7894e009c91381eb0e261c5c37b872d8a56451237bc4df21fa0bdc37b869b22b51c5e4e892cb12c11c4e256913e8def12c4256824d0dd7189c2ff46b9804e489c52081e30d7216544df46b983d6078c4a792cb137d121e243832506522a72198c027244e1ae455281e313c607ac19889728d731fcc1e5809709451906ab381ac8c1f10344f64539872a0e94149413781be04da22ec3b529e229ba201c4af095a049c29c43c189ba00c4ae58168877b0f04396434587820ee455043018dea1ba453442898c125812142cd73255509f6344948884ef5c441884241ae22489a0fccad9152e2b44b028a6282cb020c41040db89be12c40da86ff044a0a1204bc4ad096207e406d860524fa137c0b2827b04822b8404b8aed0c122b34041814712d609dc33c409783f2036c302824102ca09ec0da808312d6025c13bc34503d62a7204bc4df0cea2bc400f9221060228b41918f65012e269a120c165001e07e413d84ad0962036c302927d09be007c04182410c1a181c13b81b5129a19d413e92210646190213ecaad12ca137c00f8031067e317434d8a47176e)) (q (ReplayFast.packedGroup 6 0x248c942891f10b20efc0a1826b0712090c0ba82118c3e2a645328ae1081a333a0bac10f0c0a0efc04b813702960e1414f8301133a247c42c814304d608fc66084df0fe6041630f869904ee04120a1c143021e181404b813702960e1414f8301133a247c4848cc1077e09b40fe84df00e605d43f9861f247e1a64ab892f72d965a4c2c092ad0c2d05d61808cc10c0a1ff466085a1027e53dc06c817514ce183c54e41758d7a032c327867f04221f320a1c10f0c0a025c09b814b070a0a7c180899d123e242442c8cc1077e09b40fe80db096212bc4a8896b0406187c4a58967048609ac17587f302ea2564935840d0ba2050c89d42eb92ce25ac4bb86810d750a7e087814b070a0efc13681fd0c0a2bc453596db0dde187c48f8ae710b22424121826b00e601dc4b98cc10b421af406594f70c9e19fc34082110f9a2c0214accc5123d09b606d8137021e052c136829f00f61f3c04b8294853f18144f88a6714d629a44a1891f0c3e2164532824311b50a560398605052a282c57c807707620c044b7861f15ca04fc12180d928b10a560398605159e501437783b507e6247c48c885910ea4fdc06c8295042e4c546498946852b01cc302807711b6090c09f861f12cd09b608784cb012e3b120a5c0db012e137c019801f0cea08e413682e30296025c06d826d026e043c3188033003e08e426f86750962009c256843f00f61ff48f792271c3e069c0d0819b218641f48a19045095a452487d913f100e3f720a5c09701b609b400f809d029509b6019801f0472137c33a8294829700cc00f823909be39ca087c10f01b6025c09b8297228e036c0878137052e00cc00f823921be078426f8675012e0d140a5843f05c5052e06d801f00f60d140878137052e00cc11c90df03c2137c33a809709ba00c404e899f05ce109c0b385a308c9043e09b80db09be12c4256810f068a01ec0a5829f0bfe17ec3f98c7e8387036c506833915e1052e08781370296036c1a2801f004e208404283cd012e12bc0e1849b2b9611bc2398e271e96099c503858115e1099e19c832913dd070e21f826c82f725fc19c89a68297007c04e80db004e043c41080850b4255c425680c31f123dbc7bc852b13f60ce4560410f812e451c26f84b1095a036c09b829f0bfe17ec63f8393074a1c7c0a5801f012e3884257803100f6043c0f3414b81b6099c13680971c4204dc25884ad087e01ec08987fd0296311c0bd8f45053e17fc2fd8d43074a02bc3dd81d91dda3d0c0e089b713b618644ef417b81b6025c25884ad228e0a7c2ff85fb015e0c520a5c13704ce036c136843f00f61ff4219816b012e13742588027006212b40a385d903fa559c37386c903ce052c0b4859528c6046c23f81d9244e02bc8f7817b228d052e09b807b03ce1ff43d18ebf01b6025c2588027095a052c056831f053e17ec3dd83151e7a3d0c7768f0703fe13bc0e18dd905d611744e14315812e227a136c4df0cf209b2133c07b04ce079a087c1410f6e50440874267812e44ec09b80db09be12c42568267053e17fc2fd83a5073e31fc3dd80af2556076417582170c322bc4533840d1539085e10b8a0c85d72a840f189de853f107c5018ae10c322b92133c097228d079e06d801f004e38020bdc1e7083e280a09bc0db026e05ec37f801f004e021431485e282f704dc3148820826f04dc1f980db012e137c019801f0cea08e40bd826705d60a5619181e1218d099e04b80db0066007c11c84df0cea04dc1f98d98836b06d41038a670caa29aa0daca0d0caa281a0bdc0db02f504de06d809709be04dc33c9583053e0c8c0f090c702f7099c1a2413781b6025c14a81b5026e28345788a6b15b20ce410390c2826f137c14a81b50cea1c6c06d8097096212bc256807b0fde1fec1a28e2122760d5409b86e50dce1cc44108073005a17ec0bd831513fe280c6b4865522c10c561b58a9914ba312418a436b8e8a01ec3e783b708c2333c44a889725be2364a3a87710d021954564402d89be007c0168027006212b463f8c790d3104de04b84df09ba007c09b875c836b18a40da435580f61f3c5038a6715ea2a741d886f50e8a11842468899112e21dc46c83670ee2081c327851515990d161a28a07066a2a721a2c339067627da18ac3150dea0ec403d8ac904861fbc3fd826b02f62a5c42b84611132333a18ac2070caa431a14ac0db0066007c11c86ff004e0a5441085e301090a5606d8033003e18a411c4289945a105c5334277804e09da110c46f05090816258836a83f312c4257835927dd050e00f81378866027417241138e361c743fe40db80f6036c1248097004e12b418a8137099a18bc3fe871d08fa044ca968c6d0925044e18a83550226036c1248295062a12b409b84cd0c0a18b43178143040a07f41a28221051207e21a2c4df0cea007c91085d485172a845498959143e14fc199915885131bc403d87cf05122a645508a5d23d253d469f42898de247741448ae514d210345da42898de201ec3e7872b2c0a247c53288e123d108160fe832304420a2432a81f882870c541aa84ad026e13343178315077a036c1248097026e0a2c1d6811300f612b4266862f09be18b433a8205062a1ff423e86050b4616843e7872b123e24240a192330f9a19fc06586b70caa0cec54b41439232236448f890901b6092404b81370516) (q (ReplayFast.packedGroup 6 0x2a8454e870914ba1c1454b8d3f123221d41da86130e0e2a3c3738211068a27dc1038d3b2bb64fdc03996cf12b1084601387eb0c4e00b2102c35906b6297453883b50dde043c49b929313461cac302860d1a79043e3a48467096212b410f87b1021e29020fcc031004e1fac5548a9d09be1c7ca608a990d02395a0f3c793151d070e1d783f5113a0d9c18c88b4836b06d453341bd849209da0daca6d02f712c4256821f0f6228ec33f868123d629920b2c031004e121c19d8ad514fd052e53484091461050e3768a5e826f118422d8a8a82570cbc19d8a2c821f19fc34091eb153103ee1d3830e81c30e5c1d1849a81b712bc19340978fda541a016c4b1095a00b42fd407d896212b43a1875112522a0c5288467254500c61c2803080eb30ec1714031804e1fe46604027821e01ec070807d01b6025c25884af004e12b42d085a30a6203ec03a87fd0062193c09b829702ca050c8ab84cb0c623b1c8f792270255050e0a1814b02f61954562853b15f105ee576853b15810596257870f0a35052e55a86551561050e2578ad1157608ec29d8911155904de1168204806303ec070807d012e137c258801f0062111404e91490cea0b6c38685f91d8a02fc79d4105951e07a44cb4031812e03848a08105012e01f407084df00621c3433a91488063043c03d80750ffa12b425785a10a62168c070807d01b6025c26e84b1003e009c018926b0a36059c51b8085022a3554762813512dd04564ae81eb151d0416256809701c201ec2d0913b00ea03ec257853100fa137c2588027026e19d4082870d045a0e541c883c70bf2075405681151d8e04ae05d8fe0822b009c0569713191501d607d810f00f6168c2d0811301c201f41ac809709be1374258801f095e12b41e4870315a61fbc37286750eba10b489d837f022a0274a0e954d12da04ac03a8137a2a245648af8651210901d6087876f00e904ae8a7908122ba19448aa411589be19d417340fb821e01ec070807d012e137c33c80fb0ffa2b4c191914881f7137c33c810f01c2025c08a80fb02562a740f489a6825705944c181e9143d03ee03d87ef095a12bc2d0853101c201f404b80b501f628c45118a210a76450207dc0db01c2043c03d87ef022a137c33c84ad095e1684298807d012e009c07d83c703ce04dc0f581e3128e25ac4a2841b244e319207dc10f00f61fbc08a84df0cf212b425785a10a6201f404b812b01f604dc0f582f912d504de54e865b051504ae06d80e1021e01ec3f7811509be19e400f92210b4601f404b84dd006600c40d881ab085e05a4a8781dd03ce08dc302861f025607ac4fb8a9d00ee14ba095c94712d61bec4ac4115821e01ec03e8245154a25cc0f481e3078e26bc4e489e2821f01f404b83c3021e11cc3f984a2821f137c03e810f087219e421284dd01c2025c3ae91490646388c0fc410f80fa0f0c1ac80db012e12c4256849b07420e7c08a82f3003a1c3438186030c62079a082c4df12fa19d2070c07d01b6025c1a280e1140e0ccc13389eb08de325a070c07d01b60d141e1809706560ce41908a2d149a10e4264407d81b6025c26f8027020a0d140e180e100fa0fcc20c840102f604ac19c8321051229fc0878a4c8257036c08281c301c201f420c817b0802105c1f98345012e137c0138a0713d627d4133810f88da050a03ec0db020a03840e1807b0f9e043c3028137037a501448c88d910ea0c041a28097096227b456780d903fa01f46b9814b0672099c1108947062627e40959171036a4d444ff412b80f61f3c26f84af0c9e19d42e8812b0ee9052e06d8105068a025c0878605038604dc18081bd00fa35cc03d87cf01c22b3c0fe9405123221d4258801f095e009c503832104ba081c5268acd044202144b58dcf1ba20c4c558870b0bc21b94327874303b501f603d87cf01c22b3c0fe807d0296281c19582e11459052e03d87cf159e07f4199833905c227aa070c9f10672299a03ec07b0f9e27b456781fd0296109c21481e10f6a05ec38580e100fa0ccc510414b80f61f3c56781fd09be052c21f867903ba27ac19c8a2c8297052c0bd41bd94160ce4576414b806213740b3807b0f9e50144f6891901b2236419685650ee606f43f987451515050e9e18ca9015a124c63f8310820b043c09b80db012e041450689f114160c040a1814b07e61064200897f13ea11b4955894703be2ef44db414b81b6281c50687dd0c0a27b403d809722760ed4395891911b21fcc50787450ee6076c0c2865b12fe10fc4f54143821e181406d8137020a282c5038a0d0fba27c41da83010e56248c942807b012e388408987fd042e27dc4f48c9b113a117c0f481eb13de27d44db897f128e2f742ca8c5f179d0416136814b021e181409b8097095a04145768af914d201ec101861f1462050c3fe8aa1094e1034561913b042201cc03b896f0b4204fcb7980bf296d0846305843302eb07a44d54143826e0414087814b0c3e2b9457c807b0f9e29a41d88aed0c0a036c04b84df003e009c256827d15fa1a643a2868122a6050c2118ec9126e02143d7957122b614ac561414380e601dc4b7923f29ee5a4c1428330820b052c0878605026e0efc1c28cc1053e0c044ce891f12462164942814300ee09ac1c4824304221fcc11f814b021e025c26f81048287043c302813702960e1414f8301133a) (ReplayFast.packedGroup 6 0xa1600f966284fb007cb2d4277803e52a2136c01f2b8909ae00f938e84cf007c54a40f1803e03c212bc01f1545091e00f948c848b007ca334243803e523a11fc01f279d08ee00f920a8433007c10c4237803e139a07cc01f01f1088e00f8222806b007c01a422d85ee18f46a04227854e0bc431e937a82cb05949a44225855a4d0a110c01f0a4e138c1709454843f5334af942058c760ab4102421785ee2892108c01f2106149c0ac93b084131d6c1f74207850e59c2102d5dd2be507e646381e79056039a0bac01f0c86149c047965b02ea138c2f786750f121d8c63b41e18e3e595a080c2d30201070e3219011298217bc0ba41bd855a57ca0dad3d7076505ee0c9838c82eb007c321809118de4e020b2c1390039052e1e2838082873b640078ffc82571c2c9854125803e034402593d102c64ffc0ec8c65023604949d1837d020d03ae8a091430a224112073c0eb0006039a08acc6527320762087d4570f2a592a082c01f04a2095c01a40dd803e4c7cb8f83e881b712a42a5933a819713b456d40b58dd20eec395892f13c901f630c8d6680f70e5497c4075825e418a019d03102e24132018d02d227605fc824402d8aee1472013c19b29cd007e03d80270fea007c03a870901ba00c4087802d07761f3c03e846101b607a40f580b5020a1bb40198681019500ce019812a81bb17942588605083e089411385de81b7225496f88992526043c230802d0776007c01387cf0e561afc37687b10d02036a018c075021e009c018811480fb01d408780270fd607a40f589b325b625da03ac02d003e043c01387eb0f9e01d457a8a6d0c1a0ceca028923250a2274545807d08be279c5d581e9136501f6a028923250a227454583bb13d2102c0f189b31756279a03ac02700ea00c41a2831909be1fac00f85e50d3206f4243407580ea01f4087802701ba04ae53f81e903c6269c5d589da81bb00b4377810f0776007c3e7868115c501f6087802714b607a40f1898b1756270a03ac10f08c200b400f85e5004e1fd43e7874900fa299c03a817a80fb0eec25883f5113a27a444c8605044a21dc38285df03fa226a03ac3bb126e24ec9499285113a123453383f903d618344c589510e56364c0a1402d803e043c01387eb0fea1f3c5768afd06761a04230802d14d201d4541874910f6227203ac10f004e1fd401687eb15fa007c57686810676137c2f286990f9e12c4257835b0ea201f421a8ad514a201d43728705044a3244568407d8ea20d6c53483af08c21f3c26f84b1095e052c518848d1132225443b92df23ce1ec456886bf0e0a0d9c37281fd1c5638e431285e0805b009c3f587f515fa007c5768681021e0cec3e784b1095e0d64384802d15061d4421886e500eb0e8c1f5402d88c21d243d8893b250a03741dc896f25b605d200fc10f004e1fac3fa87cf003e2bb457e8ae5067600b4302807d00e9037624683f903d626ac96d896e80eb009c3fa801f15ca1c7c25884af00ea29a41ac87090dc901d601387f5003e2b9438f810f15da0cec3f58afd0f9e12c4257836100ea2a0c1ad8f2b18761b943828ad101ba2b540a58d111461037600f80270fea1c14568810f15da0cec57287eb15fa00c426f869d14a20bd43428247069e282c10390c880eb118425884ad113a1d2444a92df14321ec42408a50803f043c01387eb0f9e12c4256801f15c22bd401684610c0a037453386ef280a245c48c892325be21d4942812b00ea0d6c1cd8a7f0c061d244a94075804e299c3f5871f021e1f3c26f84b1095e3cac61d86e50e0a2b348f38a2d038629fc0b28ad50d3a0bd403a412b821e009c3f58af508c21f3c01887430ea21ec453f867f113a0bd41a240dd804e1fac0168605021e2bd4230871f07761f3c01884b1095e12b41ac87090dca1d0c3a8877b14fe037448b892325be4a143d880330cfe47ac24340dd8e561bb49198ab0806712341fc81eb134e4b6c4b5401f821e009c3f587cf03ce08140fc80dd0c4e007c53689f108c2187c53189fd122e07a40f192df1316270c0da8bab0e92296a00fc61f0c4e037409580310066007c11c820906a2078486142098256043c3e786ef077612c4256807523d604de33f80ca80eb00cc00f82390e3e009c01884b1095e0d3c7108f2b00e904ae19d810e822b0d14656812a81bb009c3f5810f0f9e082448b92df0e3e1c2425884af06b21b943a881370e8612b40f481eb03c6037496d8977043e1ec4240894e81bb1d0c4d9894112f6087c1e3811b241e261a05ac0b501ba2502082c031004e041496d81148413009c38f8709096212bc1ac86e50ef6043c1dd87cf0bd61cac37692330c3e2ab20fcc1e7021e009c3f587cf03f108160f3810f004e1fac3e7802d03f32ba419d846103f229940f481eb13424b6c4b341f9877627a420583f5134229ec5d581e313ad079e08780270fd612c430286130c3200b45e68a030e0a17642ef867310420cec113878b145209ec53284092275043e01387f500622a74550810f0c0a183430c8d3c821f00c43e78027153a1fac55481f90fea2a8410284b1095e0824372875114e2043c49b92930ef6079c39485a90f05082601880270fd62aa43fa8aa1153a1f3c38387050e122a3c54b8a5d1a7e245c48f88e725be23840878a7104222a6447f8a4115aa287c10491f284231f3c01880270fea)))) (q (q (ReplayFast.packedGroup 6 0x55bc253473180a200d21a2c55703320d12307d23d1e050c563078eb1036e3a4a0c6c3151d9e05c47574177831a39b40bb8e6a8e5f023c1bf81c92dee564c9ef80b08e5b189c1a846e98c761ba2243c06b1266129c093848705e51ca6250831f16e51c662a7935e8e2f2d5c5b983f516c91c4e7428e7f029a3a02388c12f026a40f2387c2bf26fa2ffa105c36503e203241ed949510c220ac425820b01c50dae09a836a8e0700f401d903e8e030d9459d46fb874a57ba37bc1c92b265bdc058847505fd1ba60b9854d056a1ba2202cb65168e10145cf44d7aade01acad78091061e0e4c12a84d68deb30bc97a44d78986293c175417d82fa1534043863d05660f6c26b97088c1f070430740a7814e1a3a1adc75906b501d609a807488af5244b80845689bb103c33883fa85ff0fac3ac84dc83e701aca3b893305fe07140f943318aba0cc2378c63d287a4d3a0f3c1e710c10e36254838c8dd31ba41aa46ed8ad220c475a41f9830a07e41ae46eb85ae4fe4050804b03591ba61ed942c86b71d6c11b40ef80be0d6c07780848d8b017c04893fd282a4bbc9d88399061e4bd498d824f01f11afe12f85bf00864d3c79496e88d77507c40a9574800b16fc00246b98ed656da35bc0c9292e4fc448e4271809209c4042469d806a1b7c0fd468da0423fd2084d3a31a460422037c06f149e2ae22e0c7a70b810fbe29583ee8d1348b49c39235244653b2342c7270b7e36f2341c52b1b6119ae19a8d868c7f179c2958dae8a1b14ac286462b8fe608d230cc1351d8e04bc8234617825e04d4829460b833e155c30540d381a2591c06943bd877a449a307c1bb1d01182e89393ff259612aa1dec5570126013c0cc93ff077901c61ce839b00e2095a1c2c3850b05180ea0c8f2e841f097c2df820e89a74fa42694297852e2172077c0ef255517e611b85e9ae02130a2f1c18316111756841936f282e503418681d48b970b8433e45c58b961f143aa82368b830bc42e0441da5fa10722e0c63d11c6240c34645a99a0e1f6467545818c8a180a26ec4b124aa024c11b431d86920c748a641c3ac3e13720bac1750385034ea6a80d286ab13a41aa417b89d205ea150c2ab054114be152852e89f713c427d43e589d20f92095c721025502d63ec80b485fb0e6c17e4559874217a213ac02b04e914c62d68d5c85431a9c150452f8d562fc227dc4a909f50536156814c85fb0e9417e42fb8e460bea0e5c09303950d5e15883568a4f1b2c36c879a87830f04388851bac8e4f8a186c05f015a5a1c0488049072a0ea4b4982f3042a4d2211ac2350619145628a9001036e427228ac1c103763ec2285c5591abd139e024849b25565642271cb0d181e304a26fc4732bc113769e1899124a90fee60a8bf918020fec5fd43b988fe0372194c3b926ee1ff218ec32906660cbc18e8d1a86530ca466c832519d50ca619d832919ad0c3663f830d0d3913266c686091b0d12d649f89a90a7e266223dc04f2bfe08e401781f5020e52fc9df447388fe11ec34e4415882a2f8c5e98bd4886310c423986192c8511ce6188615184d10465818bb10a822ee21fec47319be104469a83fd1aa50d2692f89b11e3e17043ee8d94860b0c141a444738906493466f4349a86a11cc1a444558ff21fcc6b194ca88a7115422983c324dd12c63ad83ea895f4f0c4c883ea8137012c0ca809a895b45bc8ce819120b111c602f800f015e11c4253cbf5015912460238438891b04c42a14487ae56130a013c045004d12062b384c288f30b5424a834c88e3017cb4383952d260a349a4446987b60a9c0bf953d2c92222a233d57d08360fa46b1421f83e20ab41b28043043d1196287850b0d890a7e14f828c871b02341c643b38aae0a2a1c6c04303e20f6c156838d01920eca231c2df2aed070e9c281c2825304a429b4461a98a525a22fc4ef09691176abe85db0ac6116e36685de88b31f043db85a488af176c11b44478e961fac3cd44398126034401a43718d3622dc1864297a7524d6207bd47d227503ce0fb804f0122111cb238239052e03cc07b837088632f245e28613179510b62458f7e884f176c2ff4425ae1e3d72211c30d0d35107e1c7839b052659fa20dc39f24b222da20bc17d1d59102e9ce8236880714649ed43f9a24e4f4c0e383ea81a7034cac793092bc90fbe3938db287cb1534b1743c1803653ba1bfc64706fd0efe0b9854d05dd04160828c78877b0bcc0ec43b98ef21ff21dbd4fd22e10ed68b885e7044d086e2f3821a8767200c26c953a876317b474443af9d7216fc7704399808a42dca07438d82ee032404581f107b61ffc41c92b8871314144c2437186e250c21c2c5e51cdd0dfe2ad823686fb156c325823686030b6ca894221825e3bea0e1c64303860a2ca60822127b20c021b5c12f1f4505d632194c102e90d9e41496fc863f0c7c8a6848922750d8684192ef282e55bc0ea40e181c2044a1adc0ef19390d661e1837a840b1dbc10243558ede4a721a2c0d106634ffc11f432b825e4182193c3650a2204c4073432380864dc218fc4851b490c560c581731d550c4e0b892bc86031e5433a422d859a5a0a10dc05b0459007e00f821a85f3007c63042f5803e3c22179c01f26ad0bae00f96ae8253007c0944119803e04620e5c01f03950a7e00f863e852f007c443428b803e149a144c01f2769) (q (ReplayFast.packedGroup 6 0x5427c8ec522924ec431a84e902d606540d0907d042e44ea286c015096302dc79d4163832a03440b184b12b8d053605185650299005605b8014845702540c48512819747ec065416586321b8c13d82d102ca0d2c1a8822b0eae123c3df875c88df00241b4435da706540a0b2c04f04f60592159c2b305350c5e2af85612a5e515200ac0bb002905961a8834b08de5a9418b83a702ca51ba115c46f2d4a08aa106c20d16d9086e1ae82b51bba232a053d2c32735005600a890b0ad2028c00a890b0436029a00ac01500aa14342b4c4cb1ced143600a80550f82086e73b8f631e5e131c7ad821b0be21aa47b083af8b423da2191c173036e5ae42b4421787ca06dcb5c4015802a085c4858e770996242c2b28ef90262131cb8787c8842f028c48580a6802b02243e08565042e04fc28e8eb91cee3a840218511026206144ad8b0f075e131476b805b1d7a07c40f38ecb03363ab4064801506450ebe0518edf05ee0b5c59f8b810d523b942d08edd03822c8c63281d302ae066c5af8ecb2d922bfa17bcedf028e0ebc5be42178fbe52c42638c7b276205ac265850d042e416c82082f70f79085e10b918903f2459a10bc217222a45c48d687510435085e0fc9103042e45ba286d0e10a1a437a3efc5652e1e3be409884c709961f267ad8f632aae17c44528f61117a1684ac38f688f83028c053814d1db652c42639183221e436c8cf8217099646721c6d18522da415c86e9111071a42723dfc063062d08ae13d82d1009208ac9ca47bda0a248bc82c46c58a22217441880e88457093c18b403d8b7e00f4130822a878357fc1e044878122121a077c43f01dd0c9ea5886c4824b0654092419183220c9a3b0c4e90ec105f6275817c8d130124344461980e61862380d22d0e011eee2708da885fb0e4c17e47b98abe54523dac5bb06d9146e12b851a81b713bc06d47b389d2517a092c093024903ce36980f2844f13c411347b189d2575a186c39d06191e0e123879681cb528446188c727ce20ac00880e48e934b0c33b46858ece1a142df8a1d1b7d15be29588a5117a55522b5c4eb2e2d029604480c9014a4d62074c56f099e15aa052c0a501d11c064878e7d0215169e35287a70f05143685d85a721ad0b2e1659572829b029c1da814d01761eb4380414d82020ed491c875b098a1674a56877b09f202ec3a4814d22da3aac2868ecc829b02ec756814d1d791d2674c8e9f1d46194475245e3826a04c474d452f8262178a1dac4cb0203040429790030a5e242c1da8fdd018a3a2a1dad569013e131c7ee86ab0e92403c7ed84f107691d267e982a11ff514be297890b0eb51c0605e8ec48a5f242c04f84c70e9202f42979149245e44fa297c67f0505040608087010a5e1ed429787b30a5e0a3c3d88fdd0d56097c91c813f166604d40988e7e8f631ec4297d0032762131c0d387b91fba3fec278852f1fa51ee67df8fc51f821aac27885e7044e3ef23dacfe7018a3a523d9cfe1018a3a3a3d8ce83018a3efa3d7c4f10a5d1c0608087010eb702f4389c0bb1d891c0608080450e025be426387130e9302f48a347138e921c4a3a5c0bd22811d2605e913b227e555c450885f044a43ea389c0bd21851c0608093b12bee4dba080c67f020252c416b944d0e2616743d680a10b4652b45d4857b0cfa488c7e1870120061d2c7db8fbb0e921aa46e4474b9f423f4c3878fee8e2752c416b944d027e16743d680a1295a074c2bd867d0b764e5c3bd89c701763b2c3898e990e963aa2389c1b71d420d9e0988365163d04061b38ffd200604047e1814729c252b402a813f1d1604d41308b2f2a6e1d645a947018e260ec2080c0450202502491c8fc30eb63fba1b3c367138e1eb4a568055027e1c043bd47ada95a015499b4701828e015438087ab0d4616fc05d93471d411eae05d8ee08ef702ec75c47018e0202ec768470181763a9c759814d1d810fde098870086cf0d9c263910d232646548c0821721b10d9e022923928120404263836707ee437c889905922de053484f43f787ee1dec87091712142053482d477ba45e435c828877b22cd0fde88a922f22150d9e17b867f07ee42ec881904120ee442caab813101920d9c45040a7814e3d7a3c9c0bb1cf50ef60498557077a49dc9e9478986920ff48ba425383821e22053c0a704a51e260db8f108f0725a42e28ba0815302ec73b40a79dde132c3c080a71ef202a479840a78b3a3d8c7b080a70b463da2054c2f70c7a13e42f3859d1eee070405488230b4624049008f7e842f13e435182b1042d1e062638f5a83cf060c1b281e70449186e354861a8d6f45048a2904520fa533c35b913e8ef716fc3a540a780b64a9445288d5114e24042f384f90d521e9c05387248ba70f6c799420b8076082a180c5d306011de6ad78de08eef11d4a1f4775a1c245c48cf905b0a3a55641bd83651a6d034e04980d28ee70b4cb414771a43e504a3b2d13b0dd243ea3b1d479053d1d8628888188bc31b1c36985e128891d7613d8049010a0504166827b001e0e4c1c884952c2d1d6e7d08fd3029a3ec23accfc329b23fba3abc3a12b2d11962328936891b14442464751843e20b4193474d8ff20d420fcc51106ca04c40fc466590a2199238ac05f015a073c91392f50e2a0c3a3a5c2251e5206f23a4cfb30e4e3eea3a3c55d046d1d0e3d692948e77) (ReplayFast.packedGroup 6 0x860928021099900ae321874f08ce19d2010c05b004e049425785a300421dfc3c78545003200ac2be8421286a0d042a9920c8afb016c0138125095e06a405181d32599154e3218421251a50d434c8d150bea08cc2ef45458c860bd2010c02700b6049425781a90c8651b433a854500422494385925d29a235122a2c05b0c861d3c33a957d004e0494257939700a2070c2d18c23046e154c3dd972b035212fc01a80d7072a0e8424f83e9069245d41fd80bb02ed12be3218bed0f2a55dc33a82db0b460144257861f0d321a6c3dd84f904cd12be2d180a303a61334abe84f3095e15d428bc23709f302f441944afa59a12ba279c421046912beabe82370aa61eec2fa84bf2e56177c01a870d01ae0e846a58c2488e71554321921503cb358c1f487bb073e4962092c05b004e028c05e80b7099616742d184c704a6053479d85a3184616740e986432b4e072c0d489dd177208dc17a81e50f7619d459396b32975009e01381250807005405d8ee2819b02f406642f7a9620222092c05b024a52c40138089817a0222087c557012608dc201810e824b009c1b341158c86024c11b8561051203440ca84af0229009e239802700b6190c04982370aae152414480a3024a0bdc279813f0176190c04982370aae147405e809f1d723a8409885111d8a0b5c5488ebc89e7016ca5884c709e602f48a244f38afa02f489f42f785ee016ca5884c7233615f405e914e88e7016c1448473016e3d8405d80b70a8a39da239c05b0512190c04982370a92155c27c84c7016e13ca08ad5c708e60452013c0bd00b6009c28b85b101763b2a2d8c643012608dc2ab82890ad35bac2d24517804e02a2191c0bb016e39d2013c05b0c86024c11b85570a920a2419194b1004e44ea286c6430c4a1692191c05b0c8602dc26385a509e613dc312832289ef3d0c2f88f3c89e73e042be8f6c80b702f402d44b78b4212820ccd4d50b3a066205ac609016911860c08f9287cf0aac35f43b78336588a044c0152295016e02d80890e25068e05d8e9c811302242ce805b01120edc9d881a72276068c263940d0d6d0d9e05b80151ecd066604985570332034489393d327fe08fc0ec83e725960ea428b810b2c96168c34f41cba62e1c9c789916f0ca2461a0a6cf8f1ee6072c78c405b81120edc91c8089076e242ca5685a30b3a0d9c26584c7281a118402d814d071a04c42be854f205d118684b9167230a442c86b835723110536279805b071a15f4295854f029a427c39390a486cf02241db859d0b4652b448580a3027e1eb428a81d30ef602ec7658ee51d423b843b4848902620d9c5948b2107864ac21dbc089016e02a41db80a309963d947b185a3098e16747b497031eb63d84357872709e615f4295854f029a3c2c0f281990e0230c21dbc0a9011202dc05184cb1ec6168c2ce84c71df23da47b097031eb604c439384f7075f14ac0a641cb8a9e15f2052c5bf056216c2044c0892286022405283af039645142f884c7227d072e265914722924dbc9d885a1229a55ac3b383b70342072c3ce831f2186051c2df8d84876f089482241cb839657f43b2907c875f022438940cd81763b22052c4b1011302dc05280891ebe242c02a8c7b098e4ec49b790db20aa443c8b5918302d60a8c8cf8365099603340de8847109a212444694972cce06e48cd4089814a02dc0448f651216015463d95590a3a45c41db90e120b644542658365026246b43a8877517020f1c69b4089814a02dc044433183f2437a112c511030a04c425b4089802a0ebc485805518f60224871905d03f245ca044c4c718f6015448580890662118411285f122ce07e486b4225844a4372230d0412096414482b863b0f610cc636184cb0a3a4ec40d6808f0afe16843a383310f3a192423081310a222e146cf96b30106557491685ff197e34e43da972888c340ec82c850d20bd0ebe1d784cb08c216847b085458be21e02230cf631ed21d9c357872708c209ec3448aeb1b8e1e7412387970e0a5372230cf21028e3d8c2868f68875f13a477c80ff09960ebc7b084610f010ebeb87851d075e16847b18f690d121abc6d043af9ec6051ca6d8d9b0d5e0eba052c7ab014a0bde05d8eda814b02a44858055027e147405280bb1d423b7409885110be20bdc2628ed6814b015448585a1014a13140a380bb1d723b9476f850d8d5e1a12052c51d01763a8475c8ee51dae04c40c2851103f2010c3b384a9161e2e140748ecb0896230c46388cd03362cfc8fe882b014a3ab2054c0b7015113e605b8792896f561c9a6883c86631dbc3b39622864745b42f88f4e844b07e48b6421781763ac20f3c1310c323a720b1c29106d9053625b88a5117a1512092c09b032a48e457993b1044a03440ca804b024a0424a7b92cb02c5005605e83230a1a025410b80bb002a3b14822936f02620b7416f90c3029a44ec87d80eb03cd0c8e05e850d017600540518ec522920ed400a850d042e02ec76284c7227e12a49d8816b26de0a8c31a904509f202248a180eb09d25104191914520fa066c89d87611196295c33383308a1b02f428643318b42453210bc0bd042d0896579819501a20cc210bc0bb002a143410b8af322763b149b793b105ba06540d190c321f641f48a1822507b6218c41d94a4842f143405d8015042e3b148a1851383464ec210bc50d0176))) (q (ReplayFast.packedGroup 6 0x2e7c2218728831b13a401e417b817605ec0c681a3802a1d2a0c6c015232a02dc0c680150996068c4858c7b20a6463c886866321b245a42748204834700547ae418d802a168c265919920a606340ccc0b71eb906368c986af121631ec33190d9112245a20bdc0151db105de32186230c5231dc45b87e90ce905363218699116e54e2066d61f041208da05ecaa71d8502a62df826105622042051c8c902f5025e0478643046e242c16b93f9099a4834a368017031a130c34c88b70fd6165a037c093062e0be202dc7670d5e1982018c27b098e01243218ce105a247fc6b1870506a2173c22c924907c6111c21e92190465009e0498557046d00860cc8344802b009c010801500b600c4037405b804e016c17b806f804e0d9a018c0550199009e0138021006201543ad4065829a06ba018c0a9004f016c3218021004e00c40478af30996049411b809f098e01842d0858d1ac65c8c293867480c3190c04782370bb611742d28a852e4500c6265805b004e00c403285a100c2131c0d78a450146308c32180970cea33846b196bb0b220a144ca89990a7626a2030c05b0c86008403284c700de053420d8d630b2a164403080a30c86530418c82d50dc651b449e969e80df00c402d802100ca131c023965f00de028e05e84b08113190c2c78595046e2704a1a406f8c86530416a920d1ac6106c2ca8591050a0184014893d28f259f41a5406580b600c4051802703a602240d785a50996131c032864300de1d3c33a845d2afa358c11b924925990536321920d089619d206bc64300e2119c16d946c8113016c018850d098e019605e80b709ee3d02015c6430996168c263802b0efe15ec17a8071064500c602d8643004e028c05e80b70996167426385a31846074c1298473029a08dc41989dd17da072a010c021080600c402d94b100420222018c3670043016c3218021011e08dc01380d70aa200c40d682df241a01942c6861f0d310196a36936f241a190c04782372982163434c818d1216013420f850a8063016c3218021011e08dc06b85510a3a009c05193b1027e00c42d0817727564ec4321808f0d420df411b855101461634032920d05be08d418f9287034505de9d585a1276204fc9d68643011e1a841be8237298251b433a82df0ba24b0c9cb84b7063e0e3ca75873d1c1616341a44031a76204fc9d593ad0c86023c11b85510a3a0df414785a102ee163434c818d241a0b7c11a831f250e00c20c6c7050b5a177a0bbd3b127564eb4147813f0c86023c11b855128da19d416f9397096e0c7c018c17729d606345028031026a098c59540d780b6008401380d7038206a6321808f0aea08da06bc02100b6035c0db85a50146016c01080d7099604fc0db851d004e074c321808f046e5bac0df81a90b92158c28081e716062ecc29e8bb083cf009c05185148353016c01080d7099604fc0db96eb035206fe06b84cb004e06fa0dbc643011e08dc2d187bb05ea190c30f867481af016c0108027036e035c0e0c5690359035e0db851d0146009c0e9805b0c8600840478237275a4ec49d5845d027e0a3c906867505be091c2b192b301ae06fe05d818c81af1fd406b41b780b6190c010808f046e15d402d8021024a04fc321808f05ea190c23185a327560c7c051808f046e15542798125275a1eec33a85ad0bbe4e5c38581a3a9d602f40d14177851e04fc5868bc10262178ca6b81e6824b190c04782370aea4ec2010c021099602a2032c6432982248433992c3046a594a010c0a900b6008401381ab065a01942d0812502ee016c9068c230c86131c04b82db05aa13e432180a3050a50d44ba80bd016e10c47a240978a4e5c8c2ca8591050a4b3404b84b482ef016c013806500420cb40d586430cea02a4092c51d0c86131c6b18285132a02dcb874065804201942d240d7882210c46264065824a04fc03280a3004e074c010851d065a06ac3fa817680cb019402d86430cea049409f80a3004e074c010851d065a06ac31480d7082106a6051802703a614740d4412589960196051802703a6008428e81ab00b6019403780a3004e074c19681ab027e035c3fa841081af06dc0e0821680df190c26387f90fd64b3463f8699084e08da032c3050f9e028c01381d30042147419681ab00b6190ca368675037e049411785cf043a13e411b8065099a01bc1b884bf006a14142b180d70eaa0e84249943480cb08dc2638d6308361edc2b18505006a537c0328422837f190c33a864f0e9e4e5c22e81c3046e26344d6899512f2262437981b7037e100494a43058146009c0e980210a3a0cb40d5805b0c861894b73878b05b619d409284cb027e06a631481778a2a1042092c0270042016c321845d0a2d01c66b1841b28d500862ce812500b6190c01380a303a612bc0d485a30042131403884a1259a08dc17a87bb0cea17cca5d407180b6190c0138125095e06a42d18021098a028c0e985ab00a205dc3bf878f00e20c14191d20d259a10841a09434860b016c3bf86730c8618b430f83052af501c6a60823700e252e43dd4177824a016c32180210b56014401384af0352168c26280a303a619d42e88177124a147c36d861f259a108434c41778c86530411b807127b1008602d8027024a12bc0d485a30146074c09f864318460084250831f099a4b3411b87bb097a138c05d81770645) (q (ReplayFast.packedGroup 6 0x97425f84f7098a121417886370672346c250807b0b42140429b84670a56347a080c10105e2031427b41018cfe0c4416e82df0546031427b848511c6487c438833d0d5a1aac2ac846b097e168426285010c6e14dc233852b192a30cc68b400d876a154402a859f0cd20404274800d11f61a7420f8568801b15bc10481010cd2154c0978185058e0d94006835f0b42156cb7a892c801b547c46188c7001a20acb7e4669876a17444858550876b0314104855285b314442b44101820208242a982cf818a1542080c101295a1192080c4650f5a0404262859d0ad20a862b782790d3a19441af420980e618d41da80fb04120a84274936f0ad2167c167856f05b202dc2e8841f0d390b3e274936f05461dbc33488f310ca1d82150c4c726de193c2658751059e09e42a882a10969082603983b501f64ec426381a1032a015413c856f0d3a154425484f10411170606285c08ebb03142a9472b83424ec2150c2a10c711b9e12394e4802313bc1d7400d89d200440068aee852b2c5cac2805d07064e5c58c8b1b0dce2c4c218872b0caa0a523adc3a72dad089e35585e7044d1d6676a81bb25e11d5e27491088cbf0c1c8f080b128a2019c0e38c1082a718ec32f854d02a5135600884d5029d005600a87588d1b0054346436b802a0daa1d8c0150761050e00a81428ea7005462d4751802a53823a7c0151bfd1d2e00a8fba8e8f005480f4743802a3ed2394c01520091c4e00a8fe88e1700547434705802a3f82380c0151bf91bce00a8dfa8dc700547d546c1802a3ea235fc0151f491ade00a8f9e8d3f00547d7469d802a3ec234dc0151f591a1600a8e808cd700547dc4667802a3eda330c0151fcd195e00a8ff48c7f00547e84639802a3f4a31bc0151d1917d600a900a8be700547df45f1802a3a422f1c0151d11174600a8fc28b9300547e045c1802a3a0a2dac0151f8d16c600a8f9a8b570054777459f802a3e822cbc0151f4d164600a8ff08afb00547fb456f802a3fba2b4c0151ff9156e00a90088aab00548034553802a3a2a2a8c0151fb9151600a8fce8a2f00547ce450d802a404a285c0151fc9140600a8e9289f3005480d44f7802a3a12279c0151fa9138e00a9014897f005474a44b5802a400a258c0151f9512be00a8fcc895700547e24493802a405a23ac015205511ce00a902488d7005474b4467802a3a3a232c0151ffd116600a9018888f00546fc441d883a4d9a21ec4f50d5a1702213c427168233ec2a08cf2884f109c59f853f19e9109e29e853b1691108e091869d0a6910866bd8b6f0a8235aa20fc1310086106e28886ec88231e9c27a8dd8881711d405843e38046005c08343a1810e13a404c84ef0a5613a42a58815103622bc73c88652c1e160c31b863926ca170c2b6846b08ca51d21bec0af060e5194aa8945101624b642d9834f27ae0a1c2ff4371973e1f445ce4361957e17146da435f802a400213cc0151ff503ee07d9143002a3b6c0078ffe82cb003c0b241b982622dea09ec2fd266207142d2827925e503fe2958cef155503ee76d81b901f603fc26391bc81ff03ec09e867f098e0c6406183671ed903ee1b8813d00be5a1c97783190cfe03ec07f836707c503ee18c80fa81ff04f433f86c10cfe04f497784cb096659041be831906be0e8420585e7263603fc0d5832d082103fe09e867f25de06e426584b32c820dc41be831906be0e84205931b0a3a017c0428049240e4fa42f386ab06c25a1c04881490f720c3c2cf839301fe10440ac82370c8e4e74a3186e7083606c40ab87911a0a340c67183f30f4e1d0a20dc3192c1219ac66644118d5630b2205c31900be5a1c97792072d2631b40ea84032d660c3a201c05f2d0e4bbc248824f27d90d7e02f968706be4bba1b0c05f2d0e4bbc18c80c31f020d7e02286c1061e0d841af808486fb0dc409e84cb0cfe0c9c1d0837d0b690f8e0618de68743030c7c1437d827a0dc433f832725de132c25996410d56179c06185a11f0e122c3938d872462370a1b8c1b9233d04f600a81b9203e04f404f84c71fae3f2480587af099640720dcc4cb002a0dc47ff86a7240e4bbc2638657037219fcb20919d231e460c31f919a86e31f3c2d284cb002a030c7ff87cf0c9e0c6433f809100be481ca71858f1ebe01149b793b12ad608dc3608317010a48b41a4436780be011497786c12d0e55bc042830f064e129c1afd41d2d650d7602e840e864723ec3ce43178f06091cb5e4305aa6e0dec1e1835085ef156c3a9823685df13a42a693f3077d098e31a826281771dbc15a865f017623bc009877085974b84165402986be00a406a938308150b2e123864c858b024c1ae42638d4a4cd2129c6011b89064e2dd892a8197010406540a38326028a065c2c90b7e032c04c423587e60f6c0668b0a845f04cc2b796268147028c165421789d6511a104c08b0a9a1eca102c16d03762c0a0f3c36f089d068e16296cc800b0d941638261000902ee31d941f28b902de0cd93b08043024c01085570c8608da00ac0b700290186265809f00c100560d180bb002a01547ae419981a2024c023819880b70bbc26c805a8397142c9064199832e12ac3b14115831610c204dcaf30096026c16e811482f74834490946c817702ec00a8ed9002a066400a817b29621d2a0e0c2d1062d06fe1429434836f122c3598b73162e) (ReplayFast.packedGroup 6 0x412c8b9812f09ea203c8b384c322d2149493f95551162234a0a6c319029a08ee3218367012d03d60538097098a0974a0e872f0b4a14748b684d30f72025c26284cb029a44ec8b482d70bda4fe400b80ad036608ec7198e3501e908ee2a5823a84bb132c05386eb0201091689d80c51d5508ee66e916683b7518c3e6810d88fa02c2070c0e118820ce463840e186760cd462140a7812e0184322864309c22bcca9290b70336006c00b9227015a0384253839d0752049cab795bd098604345fb80a6821b5b8426640e180c2025c85b8017015a489c322864301c21314a488593098503860308097216e005c05695250336489c4e2801b2dc22bcc32184e1021a038472a85930a3a13342838e57014d043604b90b7002e489c03086450c8647ac056952503362714b43801b2dc22bcc16f84e1021a16842ca8593027e1474266850702d6076c143862d0cfa1d7c11d82451c863914a134245848a4e6c7018e3f0d8a3832122ce051c821b1470741db8c0a147432796ed06a2110c9b1867d0c5208ec18c82bf04ba091415c82c7173e2d5c5ce874503b50b1e35e8681120e2e6cb018b548573097415c817a857f04d40978e071c12509a15cc2450d021f5c5cd4245a4522e945a6928b16b905ee0bd807706e22e8211dcdd31baa509a0bdccd519a21f44669410d812e42dc00b864301c309041d3839b01c2025c85b8017015a006c57982df0cfa164c3c8802d28c1038604b8643216e005c1208393015a2bcc16f809f0cda49bc2d092b5089d0186047823701c21a842af817b0dd644ec086806102990846a5d8674821b025c047823701c21a84366855f02f61bac28284ff013e0844102801700d202740d681c3072253dc934810c840b1cec91341a980d606a20e1c24100ce07541bc417b85be5ab433c4101829a44ea070c08f012e08dc0bd81c30422027c11d84c5048a44ec15c82a301c219d408087cf0b421fd4b118563040a13d415f81c702b2027400b922704824bd4b4b42bf815a02c45178053061e23dc31885e5057e228425c9166857f217c86586f12205040604b84c50422027c2d2879b0a4e163c37e80b1145e47ac18788f70c6103860bd808f046e070c15c8245042219cc31480e122ea12842d282850691038689d810101c24b0a15cc245011e025c11b80a1244219dc33c801712425a1c91380ad0b4255bc4c0424585ae19dc33c862d0e9a248211dc08f012e08dc0bd8211041208ec16b93f905fa133400b867714961204499423b812e070c8b3806b126658ec2404211812e420c9d894b100be4bbc19381590e75082625984cc840b031476941c3812e549485b819b002e158c2c780ac835358ec261417b811e025c11b873902f6549485b819b002e158c04480ac82f7025c39c808f046e44ec0bd85630112420c0a6417b812e1ce489d8211029b0314765409b827e017404d4101818a373a04dc23b015e1ce4a60809b099a16943c287eb2c4a1b9204dc4c512660a3c2d293310fea1fe41eb40978202023c321823701361584013814d03520b5ca36817b0fd61fe404b872d0d3106a62a881c30eb9026e0a68101011e190c0e1809b01b206a412281ad2756082404d81c3020205340d480d9011e190c12281ad275a4eac163818306ca0814342870b09ee17c4064848505720f6c20e4205813604040a681a901b2023c3218245035a4eac10280c50d35081604d8183038604040a681a901b2023c3218245035a08dc9d693ab058e152415f882723fa4ae41ed80c50a8906a60a681c3013603640d48205275a4eac9cb82c703a60364104818306ca2eb409f9501062908160d481d3029a040432181c301360364906971b05ae0a9409f82c705ba178c34f916d025e081216ec1d303060d9429784c1175906a60a68101013603640d481ac829b0b7408082df28da1e44906808f0c8608dca60823b286e4e0c2d6814c85bb0404321846308ca040404d818505ba0b7ca36875f0d3a1b142b442dd8aa6070e08093b126de0b7c16e809b01b252c40478643024a08dc0e185a500c20564152862b0ade036428e83b508ce34cc6968c5503be03ac5a7833901063282233c4850aa10ed606c8014854b190c16f82dd00ba4e5c33a41c3824a026c06c82890731026e08082a503861afc02a809b0a16018406285008387070c265833d8eba0c420e1c1c30621025ea5880968623167c02a85508387040414483190b3e1a7425a8af30ade070c25b8639090a0f6c6a786b505b316842ad410182021552152c1010aaa167c02a85510afe026c3ae8061824a131c0304101820252c42a982d90202015448582d7054a0c14a5880150ba218e42b7812f055a04fc59d42d9820201542cf42a5820201542cf81012962154c0808055296223eca5693ab02d61a74232812f054a0d7c2d0855b0ad2147409f885d0a221b145c088290fba22ec2a342a585b220d2141c6ad2b9d097659b8b310d022cca113c08f012216aa080c10126de154c080822700964882113c67f0622027c2a8810126de167c14186390ba215a4152825d0266321caaf8b3882030b7416f82a30202131c2a884cb067a121431c83b50956089c86f43b585e2238c90f8871096a1aac986433d8b9218fc2be87af0b21040616e8101058f17042f9410185be0404104d13b018a178a080c5510cfe0c4416f810104be))))) (q (q (q (ReplayFast.packedGroup 6 0x152c27a84e90c6a03dc76280131cee0b0c20b92c9102a55cc001800726d1004e27a82b301f613a431a80f71d8a559cb798eb91d42010c0bc936b2592004c25488471dae083c2628ede85670acc75e82b9057e03dca418ec48573094c73b80f71d8a3b2cab382b8857f154c1298e7701ee3b1475686f728123b7402682b98b463ae475e843d1dc90ace2ce8edc84a703dc0f341c1874a019c12041a98aa637546e981c103520e541d28067015a4cc40be41c181ee3b142a981c1042f05f437b828283833b9476e87a701ee3b1476f86ab0cfe154cb8e8d91064a0cd469286f519a906a607b8ec51dbe1aac33f85530122168c07d85a11dba152c76c81c1072601a451792270366092412a94a71d7a3b5c31e81a9267a159c29987a3046e1b3436d86df0e7e19343fe82f906d9070607b867f0aa63e5c26640f79baa374c2a980f705ba0bf4a1283ab0cfe16742d0817d01f63b64ac9960d0aba0724a00859b25aa14d436d83eb20fe1254750813f0a2204c408acb2303c62db207bc55305fa37546e98edd01ee02b4913968703660bb475e863d02fa04540e28ed70382168c91e8ed901f6152cb0784cd26be23448f1800b10be4ef41a841c1822a3b5c6ea85531ba603dc05682fd02fa4cc40e28ebd0c7a489c17681b31dba19fcb8e8ee50f4e14dc0e08ed90b4a1eb429587251cee0d8446886a510be3b8410b8be9057d070676b867f04a63b7a07bc55300d63b5c00b8edd02fa03dc73b87ad27f223ec07d8ebd1dc20ec4046863d0f6103de2a9806b1dae014c76e808701ee3b8431a84ed056603dc7708ee50d4a3b7477287a70aa601ac76b8025002e19fc0488ed9025214ac1b040f7810e154c0358ed700a63b740e084cf09d603ec2d18ee51db21e9c07b41c18aa63af431e806b1dae014c76e81c10567168c76c80db01f507062a9806b00ce14dc0be8ed71dba19fc6ea8dd32e3a3b943d38ccb01f6043c76c8ea1027e14ac0988b8e822b3b642a984c51dbe3af431e817d126607146ea8dd305fa4cc40d9947705da01ac76e84f50cfe024415c80fb0b4a152c15984c30bca292cb80823702b2070447c868b0d463b84b4e86770cea3b2c19f87f502290706462885f03823b841aa95e71d96544475c41c19baa374cb4e81c1057f3b2c9cf8eb88567154c76e854b1d7a18f404681b309ea19fc04885250a66159c93f86db0dbe08dc46888d311aa193442f88b1091a3a8402a8e7709d6085c26d8ecb00260aca15ccedf05da154c03584f50122168c77287a70d524cd447e825c82fb154c75682b91cee05bc0be80fb0b3a168c76e8ee51db213d43d3961d11a2235c46988371202228c9e4800915563b5c03594771266129c1768ebd024e01b431e965082fb0ae473b82bf02fa079e0618ec482fb3b642d08ee51d5a05bc33f85530122079c46588c3100a05f42788ed700d651dc49985930b1e130cb3a95bc82fb154c756854d09d6022c0be8ee10c6a442496496331dad05f62a982dd284a0bf40be42dd839e56c20becead1baa374c1d582171d9605f475e421788f254441768eb919623af20f3c553284a0bf4756854d012237546e98337042e1ae4adb8ee10a223b2c3af837f1d420b54ae083ab07e212540f342bf857239dc33f8edd09ea3ab476e81bb0a9a13ac0b7808b1db20afc46888d5102e231441b81c3279213543af800309b602643198653054619e477042bf9dba3ab42b28553012216142de85251dae01aca3b84c3098a115a15ccead057203ec16e8edd057e3b1402a82c685bb3ab415c80fb0b423b9416396f300aa3b2c7628ebd05e211a2163ced91d5a05cc750813f0a3a14440988b0f035a0fccab380611d723b84274841e857f3ab415c80fb02e63b6415f8ea1027e1474288813101922c3c9a581ad09d20fcc0308ee0857f5bcc76594831d790ae62ce85a324723b7477284111d410a0e0618e7684d71a84708425d8b0e16242a485250bd25aaa122c4f50a56179c9d388a7114a240446a85830b1213640d9943d0d2108ee02a82d30b3a06b2108d6f3009601546cc409b8516157c2b083b30c861ce4170941d013504363e381cf0219070e275946882a75b9c06b920c824b0f6c0a9410189da3cea07fc393048103de27780fe81c3190c22a40b3aade02ac253824102aa093c01a408f88fa0372030c08f00c2191c123867500c2191c0478097016608dc3aa8561048e027c1bf957d0cf218a430f82d70d3208142d280690ffa34740e140b380c21b6436486dd0db61b44047826a814f27141f8847701650186030809717463ba42d180a705ae003c39c93ab05fa4fe42ce857b002e19f405684a7149653fc093806d06a218b426640a7812e01845d18ee92472029c022805f024a1c5410240a780c2025c5d1859d22da44ec2d191751dd2027c04784a1014e131407a8205048a01a40e188f701ee06ec07080ab018a0c841418ed281ef20fc05581bb01c103d6321828b015e1eec17a8210814f018404b85a3174612842ce913b22ea027c047828f01ee029c321828b0f7620fc17a86970cba0d22053c097013e01845d185a30b3a3ba407b828f22761284ae1873b107d018603080a701ea053411d8101029b025c39786ea81eb03d40538097013e0184322864322da45ac0a6913b21960b5c02a800f0bda0bf49fc95352b7a005c05681b322de) (q (ReplayFast.packedGroup 6 0xe9424881d10736006c919802d2d7600c411982db09ce4b32016c4e518fe018c023808501fa483433a87eb0e0e1e6c22092cc803b09341cf83a7136a075c23d8750803717dc07e824d04aa094428c85a307260e7c2bb801b09464b3200dc4e506960d3c6a2801d03ae19d43a840198996131c1c996ef049a0954031839f07360e9c1d296b30a3a08e49a482710bf6006c00c80450b4600b42ce857903b203743d09435136a0c743a98c8508610c7612a839f0726128c172831c84731b7c365851e803b0e9400e82390092013ca4c42b780e60c9a122c2b704890dc628683678b4211621b0c72902ee001a1a6c34d06ab0c9c2d5434d8aaa003600680970e510cde0628712865348e42d54327817e001a121d6870486489a192c7a7171d057e23b815f03a90c8636496bc862b168417e8307016239c42ca8bea84bb1e9c27a809100d624cca3b84c503660bb412e88fd04c50c261ad83f0817b1d9c05e83be85df13c417742f18c8e0b02163c2fd0f160b5431284972d8e5704323829107a64d12161cd8d2ad630c2160c091046d0afe321858085730bfc0e3840a843f0d940988191027e20bc427821f16ad0ace15683f685570bd412396be854f02842bd83fc853714745874283899a024403589330b26163c26194212d5509f604b89130b5509ae344879d0e4e371a009c0390025094e6578ca507ea32f2122c63b153d085e37e8796841f11b421482fe837315c428185f882f301cc09f820f02fa09842ad81790372091459781fd0c0a03148a682170e720bf4525424584c2181403985bb099a16942bd94770cea2cccb8086071661083e0dc855b00e618140fe828f0e7205e41079203042f01cc04885a50aea1334ae182371266130c322845b1991083e26685a50af651dc19f867c8373156c0bc809102fa01cc09f826103fa18140a381a9165e0a3c17e8291072a0f2c1e28b7116a61334ae195511266129c0aa815703e600d45b1805107ea4dd20bcc17d00e604fc13081fd0c0a05e458281b9028e06a458941b98c0a48d458c81fd051e1ce40dc8b1524062c4c3098b168373183458b417982fa098403981b902f1079e0c181871e0106e682f8181030601847b4417983fa05e40d4c5bf236905e609f817882fb04bc09a906482f318140a38b2f051e0bf414883cb03d22dc20bbc09702db02fc2d540f78122138434a82f70b35026e06185aa80f712a4277944080871e9c122400780860fcc00980611cee001c77185530e72079a009c04300263b7403d8ead01365bcc750816d01ee52b42d18ec51db23b94098848b0eb103de021809b2de601ec1638eda813701ec7568e7702de3b8427680131dba153c02180071dc6154c75e80f7060e55448f080b11dae019c12c84a909de0d3435d82cd27a901ee770804300263b742a980911d7a18ec03d88fb2de6559c0cd8ec51d423ae4050809d055607c400d8017015a489c0d982ed05360f9c43088631dbe22c446a84c51dae3b647fc852b2c1e04c42a48edb0a8608dc0b38509086a5a6a03dc0f70086001c77185531baa374c18382fd2aa202c499882070999010e76580071dc6154c75e80430b463b9476c848900f601acaa884c52d0e3b142508edf05fe0a9c39386b51b1a33ac6a78c2305ce0f6c7748eac80f7154c0218ed9000e3b8c2d18ee51d96004c76e80911dae03d426986510a563b847568769068a3a8409f818302622e342bd8b10808701ec76b8ecb000e3b8c2a98ebd1db6010c77080131dba37546e9809b1d5a194476c409b8516190c2af8561099a05dc3a492c30b4a19d43fc87eb013616e4194407b800e3b8c2a98ecb1d7a3b6c0218ee10516190c39c80131baa374c03594771266131426f856707da3b6426194d10d2e169403d8309038a4e0c0ac87850e66532ca3687fd0bae34ac386923f1d720b84983852f1d4101ee7658ec5090a004c75681d507b614e403d8d4f0672329a021c0131dba18ec15a81791dae010c1ff41798c76004c76e808d0f61010e0038ee30aa655442628ec50d623b7a009c013008503de1418ec48027004c7708dd31baa154c0038ee301ee3b2c2ce8edb09d25094057876702f20c1c16e80b107563af40e48495040e18ec756834d1dbe0efc15186af15f505e62a980f71d96167476d8ec5018639dcb7986f7058d03de75e80f71d5a004c77082b50aa6167476d849d11860f9207bc0131dc23af431d80071dc6154c0e485a11dca167405893010dee564c46e830702d60f649538ec48027001c7718553012209f476d86430d421ce476282891d5a0dfc6ea8dd30b4202241428ebd1dca02c4499869905da13342f7846904d61b943c88eca800f154c07b8ec5056603ec00382531cee004c37b8ead1d7a0bc423480438b423b92009c007056603ec07b8ec51dba004c77086350d4e0b041ff401382fa001c2a982531cee027c75c941d1d420d941f980f71d8a004c76f81a9051e1aac12f8d1d09360f0c651401384a639dc2a9941d027e3a8476e82b301f6131476b84d31db2147429585110371001e003806104a639da003cee101ee3b142a98007042e3b72003c2b301f613a407b8ec50d4e3b2c27a854b000e3ab41298e77283a559c75e819b1d423ae40c289a50891001e15980fb09d218d42a9808b000e06cc49980ad1dae014c06d8ed8800f052404582b301f6) (ReplayFast.packedGroup 6 0xd7c00d805b118613bc29580970b5613ac259800d054601c445288d52c1e160c0d987a3286a358c33a875f15aa15b4adb816b15961a72038c021002a190c2b4835f0036016c40a80970b5613ac55580012cf5016e277852b109222bc1c2845e803312d401080150c9e00342aa84650ad2179c1b0801900b605942e8807106be16842ad87270d52370c73e85232b1a48b4a114071802a025c2d584eb004213c42b484a9010e152c29593a71142229440b88ab11aa15ac31985830ade1e9c312855a80b709f400a4019804212cc00c86008077001c015c1770029008600a80970b5601c419340158ad200340108329002a0c9c26584b4804300ac2324015805611942ce8015001a036418885ab007615bc0c380210542131c19340218e5213b40158465001a00842aa80cb077a174201dc35f002a003406c83110b5600ac2328605017e001c07e803b0042449c2d18c090c164c242aa87c50ab6049c3a881470f4e36b201dc35f0d3a05bc0ff8070802b026c01d86b1018a001c18c802b001a00549d89239283a05ac32b8743098e12142fa81ff09f2168425b879d0d1a363a01dc00d018a001c01587470a26026a015c00d01b200ac2d5833d0e5200ac2d5800d283a00542b7869d0dd218e2015c5690e5200ec193818912261ca42758087098e09e431c84a90c7600ac02d835f0a9613bc06d80010d75016e379800d0c7209ec3a78079243604e409d807b03ea07dc1d5805b059a123ca6e83471ac21dda02dc4b50aca016a03dc00d009e10e4b34869d0dd215ba03cc4b504f6159400680252cd2016e2b7876f05b21f3c357826a80770c9c01584eb0ba2010416481890132207452b84c704f2206c43284470e0212d43a880cb00b60e842ad85a106bd00ae2658326803715242a5854d046e024c33340158e560036006802b08c900362cf803b000e131c006802b00f200542b4801b0b4204c42ad82792b0e089445d88b90e52205c46288291092025c07485ab0ebe00fc96b836905460024a3692a50aa901e603d84b4807705b403d807902ee11cc2748597007604bc271841b0cd61444039813f030a00ac062829b0cc2066c48583310af901e600680bf018a16ac04b85a106d6060401d813308ea124c38985111216561c25888bb11820984414881308de01e2099c0c5017e16ac00685a1030206141b58073027e025c0c78133044a45320c7c4e9018a02fc2d5800d0b4206040c2803b06d601cc09f857f0056242c0c78371095e144420d81f905360edc3a5418f89d2089435785b501e213ca0c0c0970dc61adc360890b09d21abc2d880f10a2d00560b58189002901ee265802b0a3a01ea099c5a106ce124c3b3813280f701ec2b44133836e1c1203dc59f000e003409f8355025e168404b803b005614445c0807b1b120cdc0c28b0f012e13a43b386b30dda2e1434d819b0f3901ee2cf8007001a04fc1aa85a10ab61444097800d0b42025c01d802b0e52025c27487670dda2e14191869c801b00ac0068464802b4ec42d5400d8ad200ac00d859f002a15541a6835f09ea152c00685ab09d6063ca5088c3115e03f42c188c71056212401f8087098e09e403d83690d0e12ea07ec52b00e3131c13c40158ad20d7c03884e90b3e00ac28e801b026206149b288c3118e23348fe882b1162207c76a80e70d3a04cc2d580b7002a242c2a880c5000e131c07e848c816f02dc0cd813f161d04ce01f81d080e315a41af859f0056147400d8729012e16ac275818f1112528415188c728da20ac03896e70ff206c42b78c0d02621024073407186be1ca404b85ab09d6063c0c084b52942231c4588889054651b490686430ab601c4ac384c70266001a0c0c4c5099609e45f980068207131c00340e38996001a015c0e30e52025c2d5859d0b3e0c9c39480970b560d7c2b481030c86009c0e9802b1225040e09884cb096a155426382790a564e9c45288bd18ce168c2ad40e3820612d4265859f0ad204c42ce8007027e00ec05f85ab01c6060c2b794ad059d038e071819d0f5a2c5c2a885a30d66156a081c1030b561814327859f0b3a0d7c2b481310302001c09f81d7030615bca5695690aa21d440a3828f2bd22cba0ebc03b01c61eb416740e386be1a740e9851501923b54581883923fa069c2bd882b108215bc59480e3081a07b20c0d40d2762131c34e816b03fe09e2081c59f007e06042ce835f0ad204c419381031176205c0e8d5750c71040e2d1855b098e319c07ec52b04f103c62df86650149028e01c80a281bb4ec421f936e805b00b45c98063972218345ca402d9512150429e8daa803b0d244de80dc80330064023824d04a2018c042801d044e16ac07c93b0803b006403184c704f20944248869d02de07fc1af85a1099600641268047098e018c25a825109221a7413c816f03fe0d7c01680851226093412a839f07260d3ca7d834b059a0b5460386c30861006626384cb00320074b5983a50b46167429b84b50b3e09e42ad835f0e4e04c450a401d8726168c3a0401b8036119200cc4650b3e5acc00c84cb049a0e4c00e402d872616843a0401d8a2212d40988b2d17024ebc30a873f0dfe2df200dc5110b3d006626384cb049a09440318019008e021407e80f10206139400e801b2a8a17ecb5083dc8037132c00c824d00c6011c04280fd04a203c4081801d073e))) (q (ReplayFast.packedGroup 6 0x34016805d01361cbc03083f3019a06b40a6809d0142005c01983fb054a03fc1bd403387e6060c019409b813602d601d81aa81370064006805d06fe16840169301065a026c06c851d000e006c08680b51842307c60687d501be4532074d13b01863d4204dc019001a4c041bf85a105ba1ce41f8810d013619f433c8453272e13748b4409b801a003c09f800706320b548b483fb193e0dec5df83ad069205f414a405d803200341bf85a1284a00b4074809b001e00c417e82dd027e06ac1f880ef05aa19c402e879b05821b1c36786fd0b1e0eac058833f07ad03be1a880ef2caa1132077c35d22d103a6006872f00c20fcc0d6809d0142005c33880ad0b1e0b0204dc00d005a14742d080d9000e481ca5a801b0996188419681ab143a02d46108c0d183a026c06fc0c30859036606280bf1e7d025e006851d012e509401680cb0186031400394b501b20cb40d58425181903669d8936f035a111436184cb20a614748ca90d90cc635b469880df16e205041e88cb504be464a065c02d228102d600680eb018603142128007008a1c5204bc02d2282122c038c5a1233100b600c800d00e2017c01f84c7008a509401d93b1035a559c0078715015e108c2d083990d86132c28e936f089603bc97792070afe025c04285230b2a163c16083490d26453405a91b1005a13240d486b121ed02d60f5833b025a48a45cc8b9d016a2e4a04bc019001a00fc038803b276206b49b7844b088a1474ab38399008a1b0c00787150b42017c2639425015e108c0778097099605ac90392ef02820f541e880cb0b2a163c160838b0d260db48d840cb8a3a12940658d7101d60ce416140cb8a7634b462c8d6c812f003402284cb27624dbc00780ef240e509404b814107aa0f440658d7b196634bc62c8d76819716541a4914d0676330a04bc00d240e017c00780850a4610842ca81eb06922e2419d914c80e3003401f803b000e04fc03880ad002e027491081ad087e08ec09a851d018a03ac08a4071800e04d400680cb007e03a4a9294ab013a005c05085930b2a168428e9565027e025c43492b5078654ac0388b2d07260eb41e78b51025a2e0c5c38b81275e090437787d1067204da04bc019001a00fc06580e92a4a00ec0e783090b2616542d0851d012e04fc07e922901b207a45b640fd8032047c2288247042d03a601d80cb10d6025a065c00d007e00ec0d683f300c2073c09f8007284a14742d085950b1e0b0406580c501d60b4c07480fc81b3003401f858f0582164c1f98061039e509406c807105a603f6910801723c254c400682fd24e2193436986e1267101c6038800681ef03dc5b98335166503de19d8339165503662d0803f2ace04fc06c80e901d621a42918b9d06762dd2074c00d003200fc1f980612ace00ec16983092442005c91391e11a2a0c5c190814b089d036600680190b4200fc1f980612ace04fc01d857f0a762e243eb80d906320b4c184922116c2005ca01922723c224ec68a8317250a2dbc0748b8c81b304fc075886906762dba065cb870b4203641f980612ace2e0429180cb170603dc8a6886906762db207bc00d00320fcc030857f06320b4c184922116be005ca01922723c224ec68a8317250a2db45c280e9877610aa06cc3f300c2559c5968b810672032c8a682d3167e0d4421d844316a22e14101865b21ed032e3e987db041a2e1204bc13f001a006401f809d002e489c050829b039e00ec2bf85a10b26163c58882c10a762c64184811f0a462c5c582833901d652ac18386eb06820b2c58683fb16361f84b11403f807e5c3c00680970b42509401d81ab065a00fc28e8093027e05048f883d507a2003c9038c0d183a2f0c2ca83351842026e3ec914c812f00342d0803b03560cb401f8135000e003c90385950b261474b878c170a7e30742658523246228745f38d6f2299024e28e970f161d01e637b800c807f0c9c006803b00f213ac0078093007e04c420d80c320f9024e006800f0186411203cc0790123003403dc00f064d01e60619142807700c401d95e3001901c606280ea80770064006807100560c2ca5a80070b420a24018855d03923f8c54082c104ce03dc0918ce902d200ec10782ff2d0a066c219842f027e01e4a12959527ba01ec58e81e3167901ee012801703ba521414092230692362203cc0070c32030c03240719ca60032032c135044100ee21b937e806300c400695c3007500c6018803bab2a0032018c00d0aba07247f18a810046019c0b482dd23c65b0415c402bac1a0032010c2d3281d006e00687390112481a00cc091001b0034265803a802b0bd433a400d8032167400c80210ad21bcc3a78015012e16ac006835f0a564f94087869c803300842598015012e16ac25a80190c8611942b4801b0b42308c2ad8727005600c433a8d6300ca1dac2b782d51225019657b8284806315a400a8097051216842ad87270b5608ac3218673018601942a889a908620cfc0df402b896a00642b48015012e006c14485a10ab61c9c232869d0a9a008401580070b5608ac27586f30c8612cca36920d0ebe16ec6b1856d0f46232c42788bf0fca1f9c35a84830aa200c42e883510c72010412d82af2871006e01080190ad2119400a80970b5613ac32184b306be006c02d88c300e251b40a9875f242215ba038c02100320054321856908ca) (q (ReplayFast.packedGroup 6 0xba4738861f04e502e6689800c815723ec7bc409b801a01aca1d84c2802301640084065801a003c032813f00aa37c401885a5001a003c077923f0062014409f8a53028a4f4c1a7835107aa2b5400e406580ca014401887cb01de00a405583ad050e036404d80b90f5a131429b80dd022a4614006800f000e04d405f8ded1f1a37ac3528ba117121ea43d285290a5a048c5ce93870c4618a45ab8b9917261be411e412380321c8c29d817b0dce2e0208ac00d01ba003c0038115026a462c08fc05909de14ac1d78b890fae2e3a06ec00d001e001c08f8135017e3dc406e8f94823f02fc7c5409b8062169400680d900ca02ac143805100621f2c014800f000e1eb404d800d001e001c8cb9191022b1e9c2d386a500ee335206cc0310b4a1eb46c040ab801a00a401880510f9602ac07782fd0756396c06c80ef801a019c0e280ac81b30034014803100a21f2c05582fd24e20eac720800d0e361c8402880310f9600a40078007026a0364724800d2b5e1c843d38e5f00b213bc2958883075d03665d09229174a1f74a728ba6815700340078007073a0e3c71f8e55028a39447238e59026a0732032c00d00ca00340e280b9001a009c018802905fa003ca1d80aa817300c42d240ab801a009c26694212b5900a6006805105fa003c39c8029006202ac0e280ef017203642d280272b564a64a6a8645284204ac26695c3098503fe0ac815f089903be006856105e1037e007820881bb14ac19240b9801a003c01880b90b4a0d1409f805100520bf439c802728421eb415c8007099a570c2618a4f1aae0374168861701be02fc7a640df8cfa101405f8f690b161aa47b340dd801a006400781f30e6102e600680ab00a200a439c82fd001e168c26695c328ee037416081590ace4eac2618a4b0cee19d419f87f50172037c07781871ebd03be006800f000e02fc7a940df8312062c7a640b9886202e206ec00d001e014401484cd2b5e570c2d187cf057202ac0e281b300621ce432782fd0c8a508426197070a6613f4abc923d0d9a0eb406e85df01be015403082d707060d44912800d001e04fc003811501de464c30b80fe81df00340078007063204d438b80ef01fe1af448392930bd62e0c5ac8b6716ea144428795a2822b044c07f906721be4714159912c822704d419540ff8e2e03bc07ec6070c262e6a077cb4316a610245b840df801a003c26695c305fa1ce4a1084c30a4a51dc17680df01223d7a06fc00d0c661ce40078007017e3c847b08f2f1ece3d349cf84f510c6235493f40dd801a02ac01882d1027903660068739001e0b1c6ba96c70f16125c089826e81570034028802900cb24cc1254051801a0c0c0e380b08053003401884c509a61ce40078007015602b40e28029072e1c740a2805111f6036431696c7012237946f08def1bea37dc295813506490146048800d00a202ac05681c5001e00a41cb81450e36489c17681b3006213142698c190e72001c03286d51c32387406e82ad084e0b5c07740dd80c2375a032c00d00a202ac05681c5001e00a41cb81450e3a1c6c3688031098a134c39c80070f5a168c1fc8def1bea37dca3980650f4e48a2028ce41005300342628c19015602b40d980dd038a0bf400780070756478c06f802901fa02fc7ae40298032009c08786450c8e0afc02881fb006a035401492c30e6903f600680df015602b40e282fd098a30640d980dd0756478cb76922705da00c439c800f000e02fc077c0ef1ec20d8c7ad40df801a02ac05681c505fa13140d980dd0756478cb7680311dd20b5c30785a481bb0034018800f000e38ec71f8e47017e01645198ddb0f5a390a055c00d001e001c00b93f901ba353405540dd801a005c9fc800f000e02fc6ef40d985aa56aca8985a48157003403382fd0756478cb7682b901ba005c9fc8023006230642628739001e001c2d2923d069e3c0c17680ab054605a40b084e10a92157c2b0816b258619d43af80d901be02fc077cf811e663db47928f5301de3e1206fc0df1e5e3d847b38f4d1eb63c84077c63d07be4e7a06fc0391cc90366006807b01b1037600680192dda0ae40118031098a134c17e80270aae512415f81690af202ac3dc834f04ee58aa06cc01727f23d72065c59d006502d617281dd177501c68d88071035243da038c5bf21c900ce01980712aca00b404bcf5d017e030c0a1914080e3003405a86f70c8100ce016803300e1017605f8f74806700b48c7802d21b200340168033012e4c048ca9099077e231c41588c323fa414c00681730a9a025c01680c926aa06cc0ef81e3240e02b4b7e8007027e005c8b4805d161a027406f409b817e3dea04bc033005a4654006802d016a1bdc04b85a1035a0b4c9108017015a06cc8cc9053231e42649ac949f077d025e00680b50dee06b4019809701ba001c02ec0c5019500ce0068033016a1cbc03083f3035900ce00680331a3a1684016805d0136037c06c84a3000e0e4c977801b2a31037e0068d1d284a003c17e8495000e02fc6f28de30755026e00c800d2602168402e832d284a47c468e837f005a1284988849f06b2003c39c916907960f3c003809b0696105458389210a4e068c21895bd0c623de204dc00d1a3a168424f83cf0796128417e805d068202c4a3b858f058219bc15f84310c6202447bc405daa4a4eac25040338032) (ReplayFast.packedGroup 6 0x2b3c049408d801a0e0495886c90119026e5ca8b490cb22e72049cb3b16a619645ab4091801a003c08e84cd0c5e0d42046c1db0ff9019600695bd0b66176c1604051801a0fcc0078055027e242c0028065035a01442d1955121ca41cc86e903b0822438a032c00d0032242c02a8005001e001c83990bb207605c4097823480a3242c002907321ba435c32890d8804b0064006890b00aa0014007813f00a201942d194ad0b3a023400b802500a601ac04e812902d615ec1c68091205e0d5c8254091801a003c0038091025e0034002800f000e024c84c909d214a134484b40938562082a048d16d0126153c8b481bb26be459a046c00d00320144032859d000a52b406685a3001e015409f890b0c9e001c91391e1015a0bb4155803129fe579c1bd886110c6212c41d808d025e02448b68ed501270014844409186ca06f438b865516b50236af3885f11f20014825808d206e40e41319034811b0d5c82b406580a2008400b808d00c9008602a800500424882046c00d000a0154019800f000e489c8f080ad05da06ccaf3886110c6219c425883b10ca0294046909b213a428c84f84e904ca52842a5861d013502369ac8ed523350196006800500aa00cc15881f10c764154817905702e613a42a686e90376412c1699221002e489c8f082ed20ba579c27a8863040220ec26a405da44e0d3c058806704b1014602a9041001a001402a80510066003c00390772222443c0dd82972219014602894ad0b3a444c262800520ee440c888910d0ca2442a028c051001a16742d1800f000e09842df86051216015432782fd000a13340a3817912661abc0188291198d0146006800f000e09842df860500aa04fc485864f05fa00cc0a38051025e04d48214051801a1814002800f17262cbc35182910062477c5928117226500f60bf82b5024900c61ca93ca805324cc006401fa8ee0032002c029003e4654006801f00ca168c007800701260164028800522420174006800f000e015448581130e0602a48754005801a014404984a9003e0194018800f000e13a4048808d00aa23ec48591690ede00f4277854b2a3e232c461884f283e410c00290bc807b448c01e90ec811b003427484a91c7e00c400780071bca3ddc79884ef0a96023431d84fb10023df4423865f014a3c8a028c00d0126007c03285a30062003c0038051238e44948e2808d0c761ec48b480bf01550146006801f1c7e0194077805105fa028c18381e1247a1732051c01f00ca168c8c7800d0126007c018800f000e465c88691910c6a02343d89169017e23ec7ae4093803e024c8c9809b898a4602049c01f00ca168c04984e9231d024e0188065003e026c8cb80930b4646442a5918e8137003400f8e3f00ca168c00780072aa246e472e911b0cbe439c01e876f22d202fc47d8f6a8127007c71f800d003e01942d1803101de014417e800f000e1a8c8c8809300d646e472e911b075603c4873890b2a223dac05191688127007c03285a3231e003427a922705da1a8c00f809711f645a405d910c80ef0034007923f14a60d3a01bcb11161e14ec58c401f801a00c405c809300d6131400f97070dae130a00fc00d012600a4077803100ca02e42629477126656bc03585a300a20bf491e83ab0136130cade97010d961b640ed801f07a6499419f87fd058203fc3cf401f8032003403285a30172024ca3b802901de00c4035809b098656f436c86cb098a5c0417e8a4b2b5e014491e893306a20b040ae815902be00dc485822d003e03cc63e879f07f602447a64037801a024c035893328ee00a4077803100ca02e4262809b09865c0417e95af247a01441d58a4b2b7a1b642d183dd058205742ee8985006e057c0ac81db0d961794176800f000e01dc3af87f50f3e23ec06d91ad1eca467c0c4843081b7036c06e910f03123cba06ec8dd01ba46848cd8f5f233a436c27a86a32ab5037606e803d03123c8206ec1891ec5036e05f84311ec501de006800f000e1ff41e483d508a2042c03b80db22da45c48b9910322d6412c09a84e919b606140724077801a1144007800700ee45c4865910322de06348b5407788a20fec12984ad00ee2e5c30a871681b70fec2098419080e349a04dc00d01de56bc01480310a6612f436686df01360b12049c00d001e024c06d8055027d036e00680b900ca168c0188029001e001c0488f5b1ec23d9cb1388a11ebe3d94797854b09d24e32049c00d0062003c003809300aa036c05f8f6081b702e4049805501b602447b340db801a003c00380bf001a00a401880650b46024c02a800f000e04d42698f5b00b214ac4af82691ebe237431a80da812700340078007026a024a06cccdd0a96467a049c00d006201942d180dd001e00a426680b901de014417e809311f6242c06c927107561b4c2f083530c9a0d0c64e82c10162056405040dd801a003c0038e3b1c86380c1178e4681b312641438520812714740488ddb2e1e377c91e83ab23c62db439b835107ae07a40498445036102e600680650b4600c4077805105fa003caa88307016207840d980b9247a173426640b9801a003c0038e3b1c860d8c7234065801a00c40778051001e001c032955109a602e41c786dd1c7e38ec0a283e91c8e396409a811e817300c403280b90b4a003418380ef05fa078402883ab040e59e405880290f5a)))) (q (q (ReplayFast.packedGroup 6 0x5b41388c6d014a05dc0f880bd01bd05960c49573103621941df85c301be0594085420d82fe081a074c5af1ac102d60d183cf01b9001600280b481670014074401980320ee2006c005001a0064059404380860032102c005040a0032105c01906b5082615c800c821b04340064101800a0402047c019011d081e00282410019080e160800c814f029c00641b9803206e207ac00d003203d2100c01905ed07de00c831683e7134c00641f1880600320ccc00503310226002808883c7001495a40cd803203320f0c7790019077e00294ce83bb121c00641db800a135c00641d98032001414f41d7803217120e9c5d50019074600285ca839f00641e041cd8032146a0e4c4710019071e186800c838b129c006417582ea00320e0c3b3001906fe002831e8183001406041bd800a0f820dbc00525e906d60028d4a8353006417c4105803204120d1cd1d0019064e00c82f4831f0064350418d80320bca0c5c01905d5046600c8118830f00144f04183800a38820c0c005126105fe145800c82fb001489d417b800a4aaa0bcc005229905de002971881d700140754171ad2600320b6d687001905a6a12800c82cb41fc0064163a7ba00320b0d3310019057e136800c82bb570c0064153953600320a6c01904cd052ea5a800c828b4bbc0064143893a003209ed33d001904de00294b68267006412b412d8032091a057c0af001904ae903800c8253006410c406980d20032093c005229104960028f3a824700148a0411d800a38a208bc0051c4904560028e22822700147a0410b800a451207fc005228503f6002904481f3006407c40f3800a452a072c005061d037e002907c81bb001424d40db800a128206cc005094502ee00291468173006411140b1800a0b9a056c00505c102ae00282e28153001417240a5800a43ea051c005227d026e002828c81270014149405f80be0032048c005218500d600c803480f702c40064077815a003203ad227001901b60e4800c80d70714006406780d60032032c7270c350166006800500b1018e1ea8bce80bb003400c824280b3315c981824080ab003400281c080a700340348249244d01460028393073e128a01fc019001a0ee404780b0804b0ea41d181d4804300845cc8b9d0c122e4a010c0fd00c500560028d88801f00142d1831e800b003403d8005001a00548f08017060e02c4aa8800f00aa008406585a300ba1332002c00d007e005418380b10366478402987392aa2078401282fd000a3dec78a8df31ee24f5c38c8f8a807f003400a91e100ce005c18380b10e7207840128005071e0e44018837d013616742e68207004253ec7bd80a3007d0056006807500b20054028806d004a001400780070042005c91380ad094e06cc09380650986462406c91a680eb003400a805100da242c02a8025000a003c00385a3295a45c403a809100ee42cc83691db02e212243ac4077801a009400a8055121601b402894ad22e20244007813f000e01d42d1800500ee41bc85a90f70e1e44e203bc019001a03348b885c50f4e2dac1558ba7091210045bc8b5d1a3a4872028c055019500560128f65001a005417e800f00a20a0c2628f5a80a301446ef8019001a376c00a80590b3a01dc16e85a106fe1f1c0028309284a0bf41d591e32dda024c293879b124256f439a4093835e2914049808d1ed1024e0d78a45270e0f3c1fd8f4c811b0bec56f85c71861005602c8015098a3d6c7b0800d000a003c0039627114a23542de8f0a802b003400784cd001a0bf4002806b002901667ae806d00aa0164012808c81230034002800f000e41a489890af23aa1c3c87a408d81964722036c019001a242c02a800500c24eac9fc82d7019601b202cc019001a00142bf8f5d00aa242c02c806127564fe416b806d87e6005c0d680cd060a02b42d194ff054d01660129194802b24cca3b80150986049c25340158032292ca10801500c9014606f800c804b00940498f5f004a024c02c80511bb61684036803f012213140028f671eb63da40468f0a80ef003401f8ddb05ba509417e80b100ee028c6ef93d68147003491382fd000a0e5c1438207069e06bcb1f83e28123003416e942505fa001418381e123c2173403b81b52c7e12540d783e280db00947ae4051804a3d8c0068059013601b435180a3284a0144ad7806b004a376c99c94771266024c00780071ed23d7c7ae8091026a1c9c63683d31739028e2d0805880a3003402c809b00da024c0128005001e3c2c7af80511ec5026e0069551062901b60128f6680b30164036405d80ba189c738409380b21674036c0251ec10176006800500b90166006802500b2554403685a31ece0034007825d1ed101b600680050afe0164499806b094e049caa8806d00ca51da02cc0251eb60034049854f004a003c00380591eba06ec9af4093804a00147854091801a009446e8005001e001c7858f2f1eba0efc07886e9007e232c7908f4d29ba295c0c9408d8c6a022c25482ee80a3153404584e9000e2a347ad4025804a003448580550c9e0bf4002800f0196014486594ad05a6008400b922723c202b425380650062049c0368091011a437c0a38162811b003400280550196242c02890cb295a0b4c0108017094e02b4093922723c2019403680910062003c09f80070c0a16943e784970ee618b404687110136) (q (ReplayFast.packedGroup 6 0x7e016803b0aae080c02f816d00e63d7400f80e501260dd405883212d66109c2d1873c80d70ff47a6403b80be01dc03581030a6d00b601d859d035e291404a8f5d00ce00b40518c030b4206fa051c05f12da01da016c05f005a011c0b6817b01ba0f2c00340999e1e174c7a940959e9a3c2c1ed8f2e81270e4c1c880e480e7017c03a402980e6024a003c029000d024609c8006811b04ec003408b84fe001a041c083000d0206040800680ff01fc0034045808a001a023c047000d0126024800680bf017c0034087a782073a042c44f0f1100763e7801c80df19cc037407b80f2169200dc0d10035004e00981d680c71c6c0314067818a000a032c2090199010e15d80028083057c0c340398cda03a2015c09f0b1500a602f808480470f2c06c401f864250cc28f40178ffa005a00dc023019e071200bc34902f1004e100810c802316342ca814d00f5003e2d181788007003c051800301fe168c0bc8011099616740038123021607cc01f8135017e047ca798124802302ec00180ff0b4605e409187270026001c09a80108027005c05d800301fe168c0bc81230e4e003c051801302ee04ac2ce93e9021603042958db319f21a2405440178176000c07f80170b4605e40918727022a060c91c80fd02620044003859d03a60114a0681c88023000c07f8123001e028c008801a802f000c07f80f30b3a004c093800301fe168c0bc86a50246003c051810b03e600fc34140138246000c07f85a30026042c00f800301fe005c0df81252472084c07e81bd01be04c43ac401f82460fcc0308125000603fc00b801b8b3a042a00bc00f0146000c07f80bf0a56001c26585a3017605e402193e501e6070406f400f801e131c003800301fe48e40098067022a005c2d184c5007e029405d801b024e05dc08080f10122013c00f80d30689007e00784c7000e019c00b84c50176029400180ff0b46004c01f801b02ee049c91c810101e2024400f82ed0052049401c80df053a05f40d283732b36071200dc00301fe168c0bc9239024a04540c1810f02fe190c61181930aea037c0b7808c802f007c17680290366000c07f800f0026042c0338115030603cc27a84c50176005c08785a301be05e42a787a70d5204f42c3863311ae080c480856727421a3a00bc00301fe004c00784c5017603cc033816d003e131c00392390306049c08086a3014a076c078804f0121003e081800301fe003c00b821300c9003e06f80fd0192005c0be81df0026042c2a780290366053c8fe8841000603fc0918131001e07b200bc0fd000603fc00b878d0f2a05e409184c5017628740bb84c70e4e001c09f812f1739005e033800301fe00a400b90b9098a06e400f40178052004c033800301fe05b42d1803102f2078c26287410039004e001859d01fd000e2b2801323fa010400180a3005200ac0d9812301be00b40b9854d02a2131c00380bf012a0492001c041002647f400b81b300da037c04581730a9a054400180f309e21d5c093858f040618cc96480a509d60f6c03081248007004c8fe8041036601b406f9521000615349aa80fd02e605440438179012a049405f80070036132c0938177048a029204ad6f302fa0f6c05240878b42010200bc0170245019605f8124802f01dc00b812b000e01040098565005a02fc092807924425bcc06f82a302fa050c05240418216004c424856500ca04940918041000e04d4b1380a3005202540d98127010e012c02680fd01d614740488297030a07e406f80b702f9021e009810b00ca04948fe80872de650740be80df2c320292043c0131092048c02080072c4e028c0328125244200a404e8ca902d6025409384e9036604d42b280fd01d6147409f94a1052e2d7c46388cd01be20ac42280b701ce07b41fa817c80cb0c9c020c013115e04ac0d981232c1e02f2009c8c30246026409280130216152c0b280bf0312001c0e1812b0996131c3af81b30176028c0ff94a701be03cc020946c8027059404c812509d6021c09188ed1186159401680bf000e051400d814b0996131c2d082ed01e6037c05d80a302f213c435485e700ca1534adb84a90d724b4c2dd875f02fa18cc009867a82cb026409288c3024e059408580bf000e052c06f83bf0b4205e20b2c1270132049427580870246230c40a80bf0312001c0e1812b098e06cc05184a9146614ac27780012856194cab940998246230c04c812709d20594085819102fa5bcc07e8185294106460b2951f021505962b2802d00f25bcc06f83e502f902664458061013e029404882ad0132042c2d0807902f2037c244876b062502662bf809f012201840918827032203f4025941d03ba037c32880a2812b007c17684c5017600a4039921f024602fc0928061013e0294048939f055a18cc31e8143040603cc06f8159283a028407e82a5043d010604a82a3022a060c265804101fa2224091404180be03440f8808301720664056401387e6018409280ff09d6062415182db0122010404c8815115e037c2a680130b42042c0dd8123017e3fe400380bd898e028a009c0ff09d60624151801305b6024402080991036219406f95b70ebe207440280a5017a017c19340bd812201dc03a82ed269e4f1c31980f30406516c2c787bb0c3e1172009c179054604540c1812702ca0104009809100be04ac0a281c70996) (ReplayFast.packedGroup 6 0x3c03d809f0b49008e008802301460042011c003008642ec1548f20802f01040584011801e005c3e7802f007e008c01380110eda080c2c78019803a01da008c00f004e00cc3e7801100ce1f3c00c8348807f00bc00b803f004e019c02f80770b2a1f3c00c805f00ee01cc0b4807b00e20d24044804700ae02a405e816280e31f3c00c80710691006602380e3003101c602f80770f9e163c03c800f03ee080a02bc00f0d8e1b443cb403f801e1f3c01f404b801e03ac0618424805f003c017402385be010200bc00f0f9e019c00b80ab00460f340038047007f00cc2d24017803a01dc00b8595004d00663a083d507a6001a00bc01719e200640f48be48033003c00b8cf1007e007403b8027006605a42c98cfd0032343c3f08d0a8033019c00e816d00ea00640f58b4c8033011c03d9305011a364c0768d0d031633dc29d8018807f003c00e8077002e1f3c91080a10096000c019803f00ae036c0da819b04b1015e678833b1a15005e0078017005f1f3c0558023079a019c0138007008e00ca013c00f018d0076033805e802f005c00e8c8d19d60cd4001401d802e1f6c64483390005005e00b87cf0a45005e67685a8802700fc008c0110025003e033801701c601cc00780a5008216742d1808f004e287491892230e8205dc00e80a91a1201c467f402781c6040c2ce85a3001e0104013831b0005009e007802703e60104001817701863da47b083ef1eb5009e020809680333d740618116802f038c02f816d00ee01cc03d800f008205c400b808d018232045e780630d8e1b4c0c085d901060db200bc17101c6017c0b6807700e601ec00780412d020504b59859918da024c1e383d50b461674b62808f004e5c043248019005e07ec00b857b02ae067c0588084802f009c2ab800f008208fc0b380572d36005c1a4924b17ce0db4230906a80af00e421a8110803301cc0b881410126017c03b816d0b3a5b14013864900fe168c04783d500f65a046368599001e010401a80bf02b603541a4805700760062060c3a702e2011c02e859d003502fe0bc8439023200d4b4083c702b6055406a8be703ce45d402b8450816f093c21c96b2813b017c0a381290092001a02ac0c31ed10076024808a802b011c003400f8b4601542ce91ab013a003c00e83f300c23d743ca801500be038c039810302da02dc7c996411ee607cc7cc81b71411027602a8179013a0314032c0e300ca01ca04ec07b013a308a02ac06700a902de06b945a80ab1f3c00e879500a9003e00787cf003a1e5415b80558b3a017c0718073020605b405b80f500a20392007c0c3001d00762ce80c10b4606fc06d804d017e01543a0801d02ba01d40b68015020603d4b2080c9036e05e465d8cb9196e030c3068f92819305e40648d8d1b0e030c3088f9281930ce40bc40c1809a0e541c9815d038a155c10640bf8b3a01340ae8067001902ee0ae8204803b00741a4847f08fa075c3e181530c8605fc0f2945a816f00fc0ae834900ea308c032c0930e8101562ce8573040606a43388054805301a402f948526060f140144055809a483433b878f0af6019402a815d038a081c1d382bc813b05fca618174801b01d403b8045013a4884006806d02fe05640e240ab83460362011c1a30045027e0e5817e812b027c020407b8dc21b3c1cd838f00f6017c08181330092038c040873f0bfe177c1b68e4a80f703140c140798ce2080a020c041009b019c07140418082019c02f804500ee4884a0480b68083010410880950066019c055404180ce5594026805f00e601dc0b68041001a081c0db80bf00650106922804d00be01dc036807305da05b408195652ace01e402085a103aa50740aa8035017204140f7821d000e543c1ea836d2326444c82c916f233a144410d4041a48a013402f807700da01cc02095672aca036c3ce807b035a02f40b187410e3a0d2401e40ab80be011403b816d013a488403695c880f3445405a8079042602ac026924500ce017c0718077016f05b403693b6815702d404ac0ab012901e603380b522e2017c039804500ee05b404e9221026602ac071806d016e01e401980bd0176081c0db80bf849e03e400340bb85da168405d8162817b0234045c08b000d02ee08e8e631cd211a470940b780be01dc022922101c601b404e80b7032a071205bc045244202d404e80ab01c601cc02f8077035a05640aa8203017200d4b808007043a543c1ea836d235902d6ab396f300ce017c0228077013a069c0cd80330df6071413a818c814b0304051c2a3012b4884033804480bb017c046805c80d7082c053403d813a488402f80e300d601b40e2857f0112167406581a12c4602540bb9119214a00f48d14095838a02248da406d872a048408d818d000e08540ec406b833a01ea01bc0ef015e0eaa002c51d01520e1c0028bd917ae0cd4075402d80be01dc63e81b100da05b407181030a3a16940f9802d01ba02d41e5817b0ff21fcc1c98007041a012427081d10a6228048c98037007604c477f403b8186000a016c05f00ee01b408181f30a3a31f40d8801f005a030c075402d981a306c19d8002803f14742128c0d182e306c19d8136803300645df80b50aae080c05885a3003e192c01d806a8033155c10180b1005a017c03b85a30032036c00f864b00760d247b4403b8af61e64384840f1e99))) (q (ReplayFast.packedGroup 5 0x1c013810322e205f42d0892722da07cc00b833b02fa33e405980c30a563d3a003c06701c6017c03b816d000a011c0108027002a00c40cb8025006e001a012c05f00ee014c012809a802b01cc03d836f006600e400a8053013500e602f807702da00da018c00f0062017c03b816d000a011c0398021004e01ec118808d006600de2d096c48067011c02f84390eb600da018c005008e1b1c1bb803101a2065c077805d020d00c60028377004e1e1c364805f00ee011c24180a7089e01b42d081c48043019c01040258b4200c2010c0052de600ec24180270066013c03d807301c602f40128103006e3d8c02f807702da009c00285a100365b14082809d002a351c0f58020806f017c0b6803700510096007805f00ee1b54ac785a1004900ce180815d06e61e2c635819700d6581a017c2db2dcd00ae0338102803f00447b44013801e1e2cb73945b05460b6c2dd94391e490016033805f019600140098040800b003c065810303e6120c01d800503d2007a002c00f00be01dc002800302da01cc24181ab02b205fc10681b72d6607ac07b400580565a04002402b801e012c28e81eb03d200ac02f8077004e2c3c0d881ab02ae05240178445014a2cfa017c1eb16be120c5a8803300220fcc0f581e9161e112c3f58b3f170e0cbc9c893411139001600781e90056017c03b807300f6120c6368005001e05c40a083c700be01dc065816d2d8a14740158027090606c40ac815500fe00ba019c0a9089d00be02f807700f600d408181f30f7202a4a9f8f2b0b6e080a015c00f0196017c03b816d00e6009c03d848303fa038c024851d03d207ac025802f020607cc01981712d8a02dc0a0806301060f1c01c81b102b2055c0aa802b006a1b243c38087043a113a01cc01103d230745e18bfd066a1bbc03e8c1a8057003c06580270092017c03b8073020607cc28e8483036205640ab8155039a1df4227802b005100ce007804900be01dc03d808b000e2c3c0298161035500be007804b0a3a1c7c36386d30e360604b4085d917062dfc3048b7c805702bc024805f00ee01cc03d844b0172001c031814d0ff900a602f816d040e06dc05b8006804f00440bc81bf016a0152011c011018605e2009c0e30019004600880230f9e0a8c052946d00ce017c1038051002601941a4802380220a8c01180a5004e01a41d380af00a600ac0fa802900b100ae0118067009100a6096807b045254bc1c481a8804f013400880a500760a8c0119245005200e42e7802b004e53042fe871b03c237d4b6e8f5c804f0044052812d0f9e0a8c011804d005200e403d952f00de009c0c780ba805348340148206804f) (q (ReplayFast.packedGroup 4 0x402040058002016401c8f6509d2152c7ae802b1eb612a4277960f0c062342000c01d00b2004402b806701c61684081800d03e600ec7ae800700a6005401b803f0042010c295817f0c8600942a480e100b63fe49af8005108e2344005800106720ccc42f80130096012414c8081015a003c02a4007803a004402c801900ce038c2d0800d00763d740818ddf1ec23d8c7ad854b2c1e28cca5388d1000200247b38829106e0da40bf95211df2001c785400f803a0044016806701de038c2d0800d0036005c007401b8022019c01e802d0b4202f400d804e800f011c00d8159000e014200bc02f0051004603380190046007c0228095002e038c0188103006a013401387af002200ca02cc1b30031015e176802c807b00740b6402d80ce01ca008c0110079003e007802c80ab003c04c4053801e03ea028c00f0211013e03d818a809b00440bc4005800a35e2025c005196501260028ce68087003c7c2403f801e044a01cc00f1ebd00de0078f80806b00448c64033802246da018c0112361009e0089118804b003c7994021801e3db200bc01121c900560078de8800b00142428002800f011c048805c800b003c033805f00ee00140238073000e009c241817d002a01842d0801b006a093c10695f50212024402e808314fa2f9a00ac04100ce) (ReplayFast.packedGroup 0 0x3018600042d08010800300040028f608003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40176 : (runProg 6 (evenMask 217) (s40176,get4 s40176 0) p40176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h80 h85 h98 h102 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s40176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R (R Z7132 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z888,Z4294,Z888,Z888⟩,⟨Z1507,Z5125,Z1507,Z1507⟩,⟨Z2645,Z6156,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z183 100),Z3575,Z7337,(R u100 Z183 100)⟩,⟨Z1030,Z4502,Z1030,Z1030⟩,⟨Z1603,Z5301,Z1603,Z1603⟩,⟨Z2811,Z6732,Z2811,Z2811⟩⟩,⟨⟨Z500,Z3824,(R Z7575 u85 85),Z500⟩,⟨Z1181,Z4732,Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R Z5499 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z6916,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4130,(R (R (R Z7734 u34 34) u98 98) u108 108),(R u16 Z682 16)⟩,⟨Z1357,(R Z5025 u120 120),Z1357,Z1357⟩,⟨Z2401,(R Z5739 u120 120),Z2401,Z2401⟩,⟨Z3193,Z7022,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,Z7162,(R u65 Z24 65)⟩,⟨Z920,Z4336,Z920,Z920⟩,⟨Z1525,Z5164,Z1525,Z1525⟩,⟨Z2677,(R (R Z6454 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3644,(R (R Z7359 u34 34) u98 98),(R (R Z297 u72 72) u102 102)⟩,⟨Z1068,Z4544,Z1068,Z1068⟩,⟨(R Z1656 u80 80),Z5341,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2858 u103 103),(R (R Z6754 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z550 91),Z3863,(R (R Z7612 u85 85) u108 108),(R u91 Z550 91)⟩,⟨(R u8 Z1207 8),Z4926,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2168 u98 98),Z5578,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6949 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z714,Z4172,(R (R Z7757 u34 34) u98 98),Z714⟩,⟨(R u91 Z1388 91),(R Z5053 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R Z5811 u120 120),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3210,(R (R Z7043 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,(R (R (R Z7217 u34 34) u85 85) u98 98),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z4380,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1541,Z5197,Z1541,Z1541⟩,⟨(R u37 Z2720 37),(R (R (R Z6544 u34 34) u98 98) u108 108),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u8 Z365 8),Z3732,(R Z7498 u85 85),(R u8 Z365 8)⟩,⟨Z1110,(R Z4636 u120 120),Z1110,Z1110⟩,⟨Z1811,Z5392,Z1811,Z1811⟩,⟨(R u57 Z2916 57),(R Z6814 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4052,(R (R (R Z7645 u34 34) u98 98) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1229,Z4958,Z1229,Z1229⟩,⟨Z2239,Z5644,Z2239,Z2239⟩,⟨(R Z3103 u108 108),Z6976,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z733 16),Z4202,Z7788,(R u16 Z733 16)⟩,⟨(R u27 Z1404 27),Z5077,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2562 u34 34),Z5860,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3251,Z7084,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7272 u108 108),(R u65 Z116 65)⟩,⟨Z1005,Z4446,Z1005,Z1005⟩,⟨(R u27 Z1560 27),Z5247,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2774,(R Z6640 u108 108),Z2774,Z2774⟩⟩,⟨⟨Z478,Z3776,(R (R Z7528 u34 34) u98 98),Z478⟩,⟨(R Z1142 u85 85),(R Z4696 u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),Z5443,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2943 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,Z4092,Z7682,Z665⟩,⟨Z1307,Z4994,Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z5700,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3160,(R (R Z6996 u34 34) u98 98),Z3160,Z3160⟩⟩,⟨⟨(R u16 Z783 16),Z4246,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1469,Z5099,Z1469,Z1469⟩,⟨(R Z2592 u98 98),Z6068,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3279,(R Z7111 u108 108),Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R (R Z7136 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z901,Z4302,Z901,Z901⟩,⟨Z1511,Z5135,Z1511,Z1511⟩,⟨Z2649,(R Z6208 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3593,(R (R Z7343 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1034,Z4510,Z1034,Z1034⟩,⟨(R u16 Z1622 16),Z5316,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2824,Z6737,Z2824,Z2824⟩⟩,⟨⟨Z507,Z3829,(R Z7585 u85 85),Z507⟩,⟨Z1193,Z4908,Z1193,Z1193⟩,⟨Z2117,(R Z5504 u120 120),Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z6921,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4138,(R (R Z7738 u34 34) u98 98),(R u16 Z686 16)⟩,⟨(R u27 Z1371 27),(R Z5032 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2407 u48 48),Z5744,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3198,Z7027,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7170,(R u65 Z28 65)⟩,⟨Z925,Z4352,Z925,Z925⟩,⟨Z1529,Z5181,Z1529,Z1529⟩,⟨(R u100 Z2687 100),Z6484,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z326,Z3661,(R Z7378 u108 108),Z326⟩,⟨Z1098,Z4552,Z1098,Z1098⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5357,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2864,(R Z6766 u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z558 91),Z3873,(R (R Z7617 u85 85) u108 108),(R u91 Z558 91)⟩,⟨(R u8 Z1211 8),Z4935,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2172,(R Z5594 u120 120),Z2172,Z2172⟩,⟨Z3073,Z6958,Z3073,Z3073⟩⟩,⟨⟨(R Z718 u80 80),Z4178,(R (R Z7761 u34 34) u98 98),(R Z718 u80 80)⟩,⟨(R u91 Z1392 91),Z5057,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z5816,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3220,Z7050,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7232,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z4404,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1545,Z5223,Z1545,Z1545⟩,⟨(R u101 Z2738 101),(R (R Z6552 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3746,Z7510,(R u1 Z411 1)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R u100 Z1854 100),Z5405,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2931 121),Z6827,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4062,(R (R Z7649 u34 34) u98 98),Z618⟩,⟨(R Z1249 u120 120),Z4963,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,Z5650,Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z6980,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z765,Z4210,(R Z7824 u108 108),Z765⟩,⟨(R u91 Z1424 91),(R Z5084 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2567 u34 34),(R Z5870 u120 120),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3260,Z7089,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7284,(R u65 Z126 65)⟩,⟨Z1012,Z4460,Z1012,Z1012⟩,⟨(R u27 Z1571 27),Z5256,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2778,Z6708,Z2778,Z2778⟩⟩,⟨⟨Z484,Z3786,Z7533,Z484⟩,⟨(R Z1146 u85 85),Z4708,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1913 37),Z5459,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z670,(R Z4106 u120 120),(R (R (R Z7690 u34 34) u98 98) u108 108),Z670⟩,⟨Z1330,Z5000,Z1330,Z1330⟩,⟨(R Z2351 u48 48),Z5707,(R Z2351 u48 48),(R Z2351 u48 48)⟩,⟨Z3173,(R (R Z7000 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4254,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1494 u85 85),Z5106,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2606,Z6080,Z2606,Z2606⟩,⟨Z3291,Z7115,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R Z7152 u108 108),(R u1 Z16 1)⟩,⟨Z908,Z4314,Z908,Z908⟩,⟨Z1515,(R Z5144 u120 120),Z1515,Z1515⟩,⟨Z2656,(R Z6268 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3604,Z7349,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1039,Z4522,Z1039,Z1039⟩,⟨Z1636,Z5329,Z1636,Z1636⟩,⟨Z2832,Z6742,Z2832,Z2832⟩⟩,⟨⟨Z511,Z3835,(R (R (R Z7592 u34 34) u85 85) u98 98),Z511⟩,⟨(R Z1197 u85 85),Z4913,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2130,Z5515,Z2130,Z2130⟩,⟨Z2998,Z6927,Z2998,Z2998⟩⟩,⟨⟨Z690,Z4146,(R (R (R Z7749 u34 34) u98 98) u108 108),Z690⟩,⟨(R u91 Z1379 91),Z5042,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2414 112),(R Z5749 u120 120),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3202,Z7031,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7181 u108 108),(R u65 Z32 65)⟩,⟨Z929,Z4360,Z929,Z929⟩,⟨Z1533,(R Z5187 u120 120),Z1533,Z1533⟩,⟨(R Z2695 u120 120),(R Z6508 u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3668,Z7393,(R (R Z350 u72 72) u103 103)⟩,⟨Z1102,(R Z4608 u120 120),Z1102,Z1102⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5364,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2872,Z6774,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z578 16),Z3880,(R Z7624 u85 85),(R u16 Z578 16)⟩,⟨Z1216,Z4947,Z1216,Z1216⟩,⟨(R Z2217 u108 108),Z5602,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3089,(R (R Z6964 u85 85) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z723 u80 80),Z4186,(R (R Z7765 u34 34) u98 98),(R Z723 u80 80)⟩,⟨(R u27 Z1396 27),Z5064,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2523 121),Z5829,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,(R (R Z7058 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3496,(R (R Z7248 u34 34) u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z977 91),Z4412,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1549,Z5233,Z1549,Z1549⟩,⟨Z2758,(R (R Z6558 u34 34) u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z437 65),Z3752,Z7516,(R u65 Z437 65)⟩,⟨Z1134,Z4684,Z1134,Z1134⟩,⟨(R u37 Z1876 37),(R Z5412 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2935 121),Z6835,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z642,Z4072,Z7657,Z642⟩,⟨(R (R Z1253 u72 72) u120 120),Z4982,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2304 101),Z5660,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z6985 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4224,Z7840,(R Z771 u80 80)⟩,⟨(R u91 Z1428 91),Z5088,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2578,Z5988,Z2578,Z2578⟩,⟨Z3265,(R Z7096 u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z139,Z3545,Z7309,Z139⟩,⟨Z1018,Z4472,Z1018,Z1018⟩,⟨(R u91 Z1585 91),(R Z5264 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2788,(R Z6718 u85 85),Z2788,Z2788⟩⟩,⟨⟨Z489,Z3813,Z7552,Z489⟩,⟨Z1152,(R Z4716 u120 120),Z1152,Z1152⟩,⟨(R u37 Z1970 37),Z5463,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2951 57),(R Z6894 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4114,(R (R Z7694 u34 34) u98 98),(R u16 Z674 16)⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨(R u112 Z2356 112),Z5722,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨Z3180,Z7006,Z3180,Z3180⟩⟩,⟨⟨(R u1 Z836 1),Z4264,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1499 u85 85),(R Z5111 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2624,Z6088,Z2624,Z2624⟩,⟨Z3297,Z7119,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7157 u108 108),(R u65 Z20 65)⟩,⟨Z913,Z4322,Z913,Z913⟩,⟨Z1519,Z5159,Z1519,Z1519⟩,⟨Z2665,(R (R Z6364 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z272,Z3616,(R (R (R Z7355 u34 34) u98 98) u108 108),Z272⟩,⟨Z1063,Z4536,Z1063,Z1063⟩,⟨Z1650,(R Z5336 u120 120),Z1650,Z1650⟩,⟨(R (R Z2853 u103 103) u120 120),Z6748,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R (R (R Z7596 u34 34) u85 85) u98 98),(R u91 Z541 91)⟩,⟨Z1201,Z4918,Z1201,Z1201⟩,⟨Z2162,Z5537,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6931,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,Z4158,(R (R (R Z7753 u34 34) u98 98) u108 108),Z704⟩,⟨(R u91 Z1383 91),(R Z5047 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,Z5790,Z2421,Z2421⟩,⟨Z3206,Z7036,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3445,Z7187,(R u1 Z36 1)⟩,⟨Z933,Z4368,Z933,Z933⟩,⟨Z1537,Z5191,Z1537,Z1537⟩,⟨(R u37 Z2708 37),Z6528,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u8 Z356 8),Z3725,(R Z7490 u85 85),(R u8 Z356 8)⟩,⟨Z1106,Z4626,Z1106,Z1106⟩,⟨(R Z1788 u36 36),(R Z5369 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2881,(R (R Z6796 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z593,Z3884,(R Z7631 u85 85),Z593⟩,⟨(R u8 Z1220 8),Z4952,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2222,Z5623,Z2222,Z2222⟩,⟨(R Z3099 u108 108),(R Z6970 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z727 16),Z4194,(R Z7776 u108 108),(R u16 Z727 16)⟩,⟨(R u27 Z1400 27),Z5070,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2537,Z5854,Z2537,Z2537⟩,⟨Z3241,Z7064,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R (R Z7253 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z985,Z4420,Z985,Z985⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨Z2766,(R (R Z6566 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z459,Z3756,(R (R (R Z7524 u34 34) u98 98) u108 108),Z459⟩,⟨Z1138,Z4688,Z1138,Z1138⟩,⟨(R u37 Z1885 37),(R Z5427 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),(R (R (R Z6841 u34 34) u98 98) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z648,Z4080,(R Z7670 u108 108),Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4988,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5694 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3149 121),Z6991,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4238 u120 120),Z7849,(R Z775 u80 80)⟩,⟨Z1447,Z5093,Z1447,Z1447⟩,⟨(R Z2588 u98 98),(R (R Z6061 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3271,(R Z7103 u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3568,(R Z7330 u85 85),(R Z165 u36 36)⟩,⟨Z1026,Z4492,Z1026,Z1026⟩,⟨(R u91 Z1592 91),Z5279,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6724 u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z496,Z3820,(R Z7567 u85 85),Z496⟩,⟨Z1170,Z4724,Z1170,Z1170⟩,⟨(R u37 Z1974 37),(R Z5484 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2955 57),(R (R Z6907 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z678,Z4122,(R Z7714 u108 108),Z678⟩,⟨Z1353,Z5011,Z1353,Z1353⟩,⟨(R u112 Z2368 112),(R Z5728 u120 120),(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3186,(R Z7018 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z872 65),Z4280,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨Z2639,(R (R Z6129 u34 34) u98 98),Z2639,Z2639⟩,⟨(R u112 Z3306 112),Z7127,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z7133 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z894,Z4296,Z894,Z894⟩,⟨Z1508,Z5127,Z1508,Z1508⟩,⟨Z2646,(R (R Z6194 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u100 Z187 100),Z3579,Z7338,(R u100 Z187 100)⟩,⟨Z1031,Z4504,Z1031,Z1031⟩,⟨Z1606,(R Z5308 u120 120),Z1606,Z1606⟩,⟨Z2813,Z6734,Z2813,Z2813⟩⟩,⟨⟨Z501,Z3825,(R (R (R Z7578 u34 34) u85 85) u98 98),Z501⟩,⟨Z1182,Z4904,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5501,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),Z6918,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4132,(R (R Z7735 u34 34) u98 98),(R u16 Z683 16)⟩,⟨Z1358,Z5026,Z1358,Z1358⟩,⟨(R Z2403 u48 48),Z5740,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3194,Z7023,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,Z7164,(R u65 Z25 65)⟩,⟨Z921,Z4340,Z921,Z921⟩,⟨Z1526,Z5178,Z1526,Z1526⟩,⟨(R u100 Z2681 100),(R (R Z6456 u34 34) u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z300,Z3645,(R (R Z7360 u34 34) u98 98),Z300⟩,⟨Z1095,Z4546,Z1095,Z1095⟩,⟨(R Z1657 u80 80),(R Z5348 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2860,Z6755,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z554 91),Z3864,(R (R Z7613 u85 85) u108 108),(R u91 Z554 91)⟩,⟨Z1208,Z4928,Z1208,Z1208⟩,⟨(R (R Z2169 u98 98) u108 108),Z5580,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3052,(R Z6952 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z715,(R Z4174 u120 120),(R (R Z7758 u34 34) u98 98),Z715⟩,⟨(R u91 Z1389 91),Z5054,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R Z5812 u120 120),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3211,(R Z7046 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R (R Z7220 u85 85) u108 108),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),Z4388,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1542,(R Z5204 u120 120),Z1542,Z1542⟩,⟨(R u101 Z2729 101),(R (R Z6546 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3742,(R (R Z7502 u34 34) u98 98),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1111,Z4640,Z1111,Z1111⟩,⟨(R Z1817 u103 103),(R Z5393 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2926 57),(R Z6815 u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4054,(R (R Z7646 u34 34) u98 98),(R Z615 u108 108)⟩,⟨Z1232,Z4960,Z1232,Z1232⟩,⟨(R (R Z2245 u36 36) u48 48),(R Z5647 u120 120),(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨Z739,Z4204,Z7795,Z739⟩,⟨(R u91 Z1421 91),Z5079,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2563,(R Z5863 u120 120),Z2563,Z2563⟩,⟨Z3252,(R (R Z7085 u34 34) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3522,(R Z7275 u108 108),(R u65 Z117 65)⟩,⟨Z1008,Z4448,Z1008,Z1008⟩,⟨(R u27 Z1564 27),Z5252,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2775,Z6664,Z2775,Z2775⟩⟩,⟨⟨Z480,Z3780,(R (R Z7529 u34 34) u98 98),Z480⟩,⟨(R Z1143 u85 85),Z4698,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),Z5449,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2944 121),(R (R Z6846 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,Z4098,Z7683,Z666⟩,⟨Z1321,Z4996,Z1321,Z1321⟩,⟨Z2325,(R Z5702 u120 120),Z2325,Z2325⟩,⟨Z3166,(R (R Z6997 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4248,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1470,Z5100,Z1470,Z1470⟩,⟨(R Z2593 u98 98),(R Z6074 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3282,Z7112,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7139,(R u1 Z10 1)⟩,⟨Z904,Z4304,Z904,Z904⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2651,Z6230,Z2651,Z2651⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3598,Z7344,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1036,Z4512,Z1036,Z1036⟩,⟨(R u16 Z1626 16),Z5322,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2829,(R (R Z6738 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z508,Z3830,(R (R (R Z7588 u34 34) u85 85) u98 98),Z508⟩,⟨Z1194,Z4909,Z1194,Z1194⟩,⟨Z2118,(R Z5505 u120 120),Z2118,Z2118⟩,⟨(R u121 Z2980 121),(R (R Z6922 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4140,(R (R Z7739 u34 34) u98 98),(R u16 Z687 16)⟩,⟨(R u27 Z1374 27),Z5033,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u112 Z2409 112),Z5745,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3199,Z7028,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7171,(R u65 Z29 65)⟩,⟨Z926,(R Z4354 u120 120),Z926,Z926⟩,⟨Z1530,Z5182,Z1530,Z1530⟩,⟨Z2688,Z6488,Z2688,Z2688⟩⟩,⟨⟨Z343,Z3663,Z7384,Z343⟩,⟨Z1099,Z4598,Z1099,Z1099⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5358,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2866,Z6768,Z2866,Z2866⟩⟩,⟨⟨Z560,Z3874,(R Z7618 u85 85),Z560⟩,⟨(R u8 Z1213 8),Z4941,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2175,Z5596,Z2175,Z2175⟩,⟨Z3074,(R Z6959 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R Z719 u80 80),Z4180,(R (R Z7762 u34 34) u98 98),(R Z719 u80 80)⟩,⟨(R u91 Z1393 91),Z5059,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2511,Z5825,Z2511,Z2511⟩,⟨Z3225,Z7052,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7238 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),(R Z4406 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1546,Z5224,Z1546,Z1546⟩,⟨(R u101 Z2740 101),(R (R Z6554 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3747,(R (R Z7512 u34 34) u98 98),(R u1 Z417 1)⟩,⟨Z1115,(R Z4678 u120 120),Z1115,Z1115⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5406,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 Z2932 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,Z4064,(R (R Z7650 u34 34) u98 98),Z621⟩,⟨(R (R Z1250 u72 72) u120 120),Z4964,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),Z5651,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z6981,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z766,Z4212,(R Z7830 u108 108),Z766⟩,⟨(R u91 Z1425 91),Z5085,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2568,(R Z5871 u120 120),Z2568,Z2568⟩,⟨Z3262,Z7092,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,Z7289,(R u65 Z127 65)⟩,⟨Z1014,Z4464,Z1014,Z1014⟩,⟨(R u27 Z1572 27),Z5257,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2779,Z6714,Z2779,Z2779⟩⟩,⟨⟨Z485,Z3787,(R Z7546 u108 108),Z485⟩,⟨Z1147,(R Z4710 u120 120),Z1147,Z1147⟩,⟨(R u37 Z1914 37),(R Z5460 u120 120),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 Z2948 57),(R Z6888 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,(R Z4108 u120 120),(R (R Z7691 u34 34) u98 98),Z671⟩,⟨Z1331,Z5001,Z1331,Z1331⟩,⟨(R Z2352 u48 48),Z5717,(R Z2352 u48 48),(R Z2352 u48 48)⟩,⟨Z3174,(R Z7002 u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4256,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1495 u85 85),Z5107,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2613,Z6081,Z2613,Z2613⟩,⟨(R u112 Z3293 112),Z7116,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R Z7153 u108 108),(R u1 Z17 1)⟩,⟨Z909,Z4316,Z909,Z909⟩,⟨Z1516,Z5145,Z1516,Z1516⟩,⟨Z2658,Z6284,Z2658,Z2658⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3613,Z7350,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1040,Z4524,Z1040,Z1040⟩,⟨Z1641,Z5331,Z1641,Z1641⟩,⟨Z2845,Z6743,Z2845,Z2845⟩⟩,⟨⟨Z512,Z3837,(R (R (R Z7593 u34 34) u85 85) u98 98),Z512⟩,⟨(R Z1198 u85 85),Z4915,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2138 u34 34),Z5518,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6928,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4148,(R (R (R Z7750 u34 34) u98 98) u108 108),Z691⟩,⟨(R u91 Z1380 91),(R Z5043 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 Z2415 112),Z5750,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3203,Z7033,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,Z7182,(R u65 Z33 65)⟩,⟨Z930,Z4362,Z930,Z930⟩,⟨Z1534,(R Z5188 u120 120),Z1534,Z1534⟩,⟨Z2700,Z6510,Z2700,Z2700⟩⟩,⟨⟨(R Z352 u103 103),Z3670,Z7395,(R Z352 u103 103)⟩,⟨Z1103,Z4612,Z1103,Z1103⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2874,Z6775,Z2874,Z2874⟩⟩,⟨⟨Z580,Z3881,(R Z7625 u85 85),Z580⟩,⟨(R u8 Z1217 8),(R Z4948 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2219 u108 108),(R Z5604 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3091,(R Z6965 u85 85),Z3091,Z3091⟩⟩,⟨⟨Z724,Z4188,(R (R Z7766 u34 34) u98 98),Z724⟩,⟨(R u27 Z1397 27),Z5065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),(R Z5832 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,(R Z7061 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R (R Z7250 u34 34) u98 98) u108 108),Z88⟩,⟨(R u91 Z979 91),Z4414,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1550,Z5234,Z1550,Z1550⟩,⟨Z2762,(R (R Z6560 u34 34) u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3753,Z7519,(R u65 Z441 65)⟩,⟨Z1135,Z4685,Z1135,Z1135⟩,⟨(R u37 Z1880 37),(R Z5413 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2936 121),Z6837,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z643,Z4074,Z7658,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4985,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z5661,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z6986,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4230,Z7844,(R Z772 u80 80)⟩,⟨(R u91 Z1429 91),Z5089,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,(R (R Z5990 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3266,(R (R (R Z7097 u34 34) u85 85) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z141,Z3563,(R (R Z7310 u34 34) u98 98),Z141⟩,⟨Z1019,Z4480,Z1019,Z1019⟩,⟨(R u91 Z1586 91),Z5265,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,Z6719,Z2797,Z2797⟩⟩,⟨⟨Z491,Z3814,Z7554,Z491⟩,⟨Z1158,(R Z4718 u120 120),Z1158,Z1158⟩,⟨(R u37 Z1971 37),Z5473,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2952 57),Z6895,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4116,(R (R Z7695 u34 34) u98 98),(R u16 Z675 16)⟩,⟨Z1350,(R Z5008 u120 120),Z1350,Z1350⟩,⟨(R u112 Z2358 112),Z5723,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3181,Z7008,Z3181,Z3181⟩⟩,⟨⟨(R u1 Z849 1),Z4266,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨Z2627,Z6090,Z2627,Z2627⟩,⟨(R u112 Z3300 112),(R Z7121 u108 108),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7158,(R u65 Z21 65)⟩,⟨Z914,Z4324,Z914,Z914⟩,⟨Z1520,(R Z5161 u120 120),Z1520,Z1520⟩,⟨(R Z2668 u36 36),(R (R (R Z6410 u34 34) u85 85) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z294 u72 72),Z3619,(R (R Z7356 u34 34) u98 98),(R Z294 u72 72)⟩,⟨Z1065,(R Z4538 u120 120),Z1065,Z1065⟩,⟨(R Z1653 u80 80),Z5337,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6750,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R (R Z7598 u85 85) u108 108),(R u91 Z544 91)⟩,⟨Z1202,Z4919,Z1202,Z1202⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5538 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6946 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,Z4160,(R (R Z7754 u34 34) u98 98),Z705⟩,⟨(R u91 Z1384 91),Z5048,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),(R Z5803 u120 120),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3207,Z7039,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3446,(R (R Z7205 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z934,Z4372,Z934,Z934⟩,⟨Z1538,Z5192,Z1538,Z1538⟩,⟨(R u37 Z2710 37),(R (R Z6534 u34 34) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3726,(R (R (R Z7491 u34 34) u85 85) u98 98),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1107,Z4628,Z1107,Z1107⟩,⟨Z1791,Z5370,Z1791,Z1791⟩,⟨(R Z2884 u40 40),Z6803,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z605,Z3886,(R (R Z7633 u34 34) u98 98),Z605⟩,⟨(R u8 Z1221 8),Z4953,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2226,(R Z5639 u120 120),Z2226,Z2226⟩,⟨Z3100,(R (R Z6972 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u16 Z728 16),Z4196,Z7782,(R u16 Z728 16)⟩,⟨(R u27 Z1401 27),Z5073,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,Z5855,Z2541,Z2541⟩,⟨Z3245,Z7067,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3515,(R (R Z7254 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z989,Z4424,Z989,Z989⟩,⟨(R u27 Z1554 27),Z5244,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2768,(R (R Z6568 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z471,Z3757,(R (R Z7525 u34 34) u98 98),Z471⟩,⟨Z1139,Z4690,Z1139,Z1139⟩,⟨(R u37 Z1888 37),Z5431,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u121 Z2940 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,Z4087,(R Z7671 u108 108),Z656⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4989,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z5696,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),(R (R Z6992 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z776,(R Z4240 u120 120),Z7852,Z776⟩,⟨Z1455,Z5096,Z1455,Z1455⟩,⟨Z2589,(R (R Z6062 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3273,(R Z7104 u85 85),Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z175,Z3570,Z7332,Z175⟩,⟨Z1027,Z4496,Z1027,Z1027⟩,⟨(R u91 Z1596 91),Z5282,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2804 u102 102),Z6725,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z497,Z3821,(R (R (R Z7568 u34 34) u85 85) u98 98),Z497⟩,⟨Z1172,Z4726,Z1172,Z1172⟩,⟨(R u57 Z2067 57),Z5485,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2956 57),(R Z6910 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z679,Z4124,Z7719,Z679⟩,⟨Z1354,Z5021,Z1354,Z1354⟩,⟨(R u112 Z2371 112),Z5729,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3187,(R Z7019 u108 108),Z3187,Z3187⟩⟩,⟨⟨(R Z878 u85 85),Z4284,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨Z2641,(R (R Z6130 u34 34) u98 98),Z2641,Z2641⟩,⟨(R u112 Z3309 112),(R (R Z7128 u34 34) u98 98),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R (R Z7134 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z896,(R Z4298 u120 120),Z896,Z896⟩,⟨Z1509,Z5132,Z1509,Z1509⟩,⟨Z2647,(R (R Z6196 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R Z188 u72 72),Z3589,Z7340,(R Z188 u72 72)⟩,⟨Z1032,Z4506,Z1032,Z1032⟩,⟨(R u16 Z1620 16),Z5310,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2815,(R Z6735 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z504,Z3826,(R (R Z7581 u85 85) u108 108),Z504⟩,⟨Z1183,Z4905,Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z5502,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),(R Z6919 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4134,(R (R Z7736 u34 34) u98 98),(R u16 Z684 16)⟩,⟨(R u27 Z1363 27),Z5027,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2404 u48 48),Z5741,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3195,Z7025,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3395,Z7167,(R u65 Z26 65)⟩,⟨Z922,Z4346,Z922,Z922⟩,⟨Z1527,(R Z5179 u120 120),Z1527,Z1527⟩,⟨Z2682,(R Z6468 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u8 Z305 8),Z3647,(R (R Z7361 u34 34) u98 98),(R u8 Z305 8)⟩,⟨Z1096,Z4548,Z1096,Z1096⟩,⟨(R Z1658 u80 80),Z5350,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2861,Z6759,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R (R Z7614 u85 85) u108 108),(R u91 Z555 91)⟩,⟨(R u8 Z1209 8),Z4931,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2170,(R Z5583 u120 120),Z2170,Z2170⟩,⟨Z3066,Z6953,Z3066,Z3066⟩⟩,⟨⟨Z716,(R Z4175 u120 120),(R (R Z7759 u34 34) u98 98),Z716⟩,⟨(R u91 Z1390 91),Z5055,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),(R Z5813 u120 120),(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,⟨Z3213,Z7048,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3475,(R (R Z7228 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z4398,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1543,Z5206,Z1543,Z1543⟩,⟨(R u101 Z2732 101),(R (R Z6548 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3743,Z7506,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1112,Z4644,Z1112,Z1112⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5403,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u57 Z2929 57),(R (R Z6819 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4056,(R (R Z7647 u34 34) u98 98),(R (R Z616 u80 80) u108 108)⟩,⟨Z1238,Z4961,Z1238,Z1238⟩,⟨(R (R Z2248 u36 36) u48 48),(R Z5648 u120 120),(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨(R u57 Z3106 57),Z6978,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z761,Z4206,(R Z7819 u108 108),Z761⟩,⟨(R u91 Z1422 91),Z5082,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2564 u34 34),(R Z5865 u120 120),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3258,Z7086,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R Z7277 u108 108),(R u65 Z118 65)⟩,⟨Z1010,Z4452,Z1010,Z1010⟩,⟨(R u27 Z1565 27),(R Z5254 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2776,Z6706,Z2776,Z2776⟩⟩,⟨⟨Z481,Z3783,(R (R Z7530 u34 34) u98 98),Z481⟩,⟨(R Z1144 u85 85),Z4700,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),Z5452,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2945 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z668,Z4100,Z7685,Z668⟩,⟨Z1324,(R Z4998 u120 120),Z1324,Z1324⟩,⟨Z2329,(R Z5703 u120 120),Z2329,Z2329⟩,⟨Z3168,(R (R Z6998 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4250,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1473,Z5101,Z1473,Z1473⟩,⟨Z2594,(R Z6076 u108 108),Z2594,Z2594⟩,⟨(R Z3285 u48 48),Z7113,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7141,(R u1 Z12 1)⟩,⟨Z905,Z4308,Z905,Z905⟩,⟨Z1513,Z5139,Z1513,Z1513⟩,⟨Z2652,(R (R Z6254 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3602,(R Z7346 u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1037,Z4518,Z1037,Z1037⟩,⟨Z1628,(R Z5323 u120 120),Z1628,Z1628⟩,⟨Z2830,Z6739,Z2830,Z2830⟩⟩,⟨⟨Z509,Z3832,(R (R (R (R Z7590 u34 34) u85 85) u98 98) u108 108),Z509⟩,⟨(R Z1195 u85 85),Z4910,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2121,Z5507,Z2121,Z2121⟩,⟨(R u121 Z2981 121),(R Z6925 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z688,Z4142,(R (R Z7740 u34 34) u98 98),Z688⟩,⟨(R u27 Z1377 27),Z5034,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2411 112),(R Z5747 u120 120),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3200,Z7029,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7176,(R u65 Z30 65)⟩,⟨Z927,(R Z4356 u120 120),Z927,Z927⟩,⟨Z1531,(R Z5183 u120 120),Z1531,Z1531⟩,⟨(R u100 Z2689 100),(R (R Z6494 u34 34) u98 98),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3665,Z7388,(R (R Z348 u72 72) u103 103)⟩,⟨Z1100,Z4600,Z1100,Z1100⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5359 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2868,(R (R Z6769 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z565,Z3875,(R Z7619 u85 85),Z565⟩,⟨Z1214,Z4943,Z1214,Z1214⟩,⟨Z2179,Z5599,Z2179,Z2179⟩,⟨Z3075,(R Z6960 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z720 u80 80),Z4182,(R (R Z7763 u34 34) u98 98),(R Z720 u80 80)⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u121 Z2516 121),Z5827,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3231,Z7056,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R Z7241 u108 108),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),(R Z4408 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1547,Z5230,Z1547,Z1547⟩,⟨(R Z2748 u85 85),(R (R Z6556 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u1 Z424 1),Z3749,Z7513,(R u1 Z424 1)⟩,⟨Z1132,(R Z4680 u120 120),Z1132,Z1132⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5408 u120 120),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u121 Z2933 121),Z6830,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4066,(R (R Z7651 u34 34) u98 98),Z639⟩,⟨(R (R Z1251 u72 72) u120 120),Z4965,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),Z5652,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R (R Z6982 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z768,Z4218,Z7834,Z768⟩,⟨(R u91 Z1426 91),Z5086,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2571,Z5872,Z2571,Z2571⟩,⟨Z3263,Z7094,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7290,(R u65 Z129 65)⟩,⟨Z1015,Z4468,Z1015,Z1015⟩,⟨(R u91 Z1580 91),Z5262,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2784,Z6715,Z2784,Z2784⟩⟩,⟨⟨Z486,Z3793,(R Z7547 u108 108),Z486⟩,⟨Z1148,(R Z4712 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1915 37),Z5461,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u57 Z2949 57),Z6889,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4110,(R (R Z7692 u34 34) u98 98),(R u16 Z672 16)⟩,⟨Z1344,Z5003,Z1344,Z1344⟩,⟨(R Z2353 u48 48),Z5719,(R Z2353 u48 48),(R Z2353 u48 48)⟩,⟨Z3177,Z7003,Z3177,Z3177⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4258,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1496,Z5109,Z1496,Z1496⟩,⟨Z2616,Z6083,Z2616,Z2616⟩,⟨Z3294,Z7117,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7154 u108 108),(R u1 Z18 1)⟩,⟨Z910,Z4318,Z910,Z910⟩,⟨Z1517,Z5146,Z1517,Z1517⟩,⟨Z2660,(R (R Z6362 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3614,Z7351,Z247⟩,⟨Z1041,Z4530,Z1041,Z1041⟩,⟨Z1643,Z5332,Z1643,Z1643⟩,⟨Z2847,Z6744,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z522 27),Z3854,(R (R (R Z7594 u34 34) u85 85) u98 98),(R u27 Z522 27)⟩,⟨Z1199,Z4916,Z1199,Z1199⟩,⟨(R Z2141 u34 34),Z5526,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6929,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,Z4154,(R (R (R Z7751 u34 34) u98 98) u108 108),Z702⟩,⟨(R u91 Z1381 91),Z5044,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2418 112),Z5751,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3204,Z7034,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,Z7183,(R u65 Z34 65)⟩,⟨Z931,Z4364,Z931,Z931⟩,⟨Z1535,(R Z5189 u120 120),Z1535,Z1535⟩,⟨(R u37 Z2703 37),Z6512,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z354 8),Z3708,Z7396,(R u8 Z354 8)⟩,⟨Z1104,Z4616,Z1104,Z1104⟩,⟨(R Z1786 u36 36),Z5367,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2877,(R Z6793 u85 85),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z583 16),Z3882,(R Z7627 u85 85),(R u16 Z583 16)⟩,⟨(R u8 Z1218 8),Z4950,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2220 u108 108),Z5606,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3093,(R Z6967 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u16 Z725 16),Z4190,(R (R Z7767 u34 34) u98 98),(R u16 Z725 16)⟩,⟨(R u27 Z1398 27),Z5067,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),(R Z5834 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,Z7062,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3509,(R (R Z7251 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),Z4416,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1551,Z5236,Z1551,Z1551⟩,⟨Z2764,(R (R Z6562 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3754,Z7520,(R u65 Z450 65)⟩,⟨Z1136,Z4686,Z1136,Z1136⟩,⟨(R u37 Z1882 37),(R Z5414 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2937 121),Z6838,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,Z4076,(R Z7667 u108 108),Z645⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4986,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z5678,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z6988,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4232,Z7846,(R Z773 u80 80)⟩,⟨(R u91 Z1430 91),Z5090,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2582,(R (R Z5992 u34 34) u98 98),Z2582,Z2582⟩,⟨Z3268,(R (R Z7100 u85 85) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3564,(R Z7321 u85 85),(R u8 Z153 8)⟩,⟨Z1021,Z4484,Z1021,Z1021⟩,⟨(R u91 Z1590 91),Z5266,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6720,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z492,Z3816,Z7558,Z492⟩,⟨Z1160,(R Z4720 u120 120),Z1160,Z1160⟩,⟨(R u37 Z1972 37),Z5478,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2953 57),Z6898,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z676,Z4118,(R (R Z7696 u34 34) u98 98),Z676⟩,⟨Z1351,Z5009,Z1351,Z1351⟩,⟨(R u112 Z2359 112),Z5724,(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨Z3182,(R Z7016 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z859 65),Z4268,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1501,Z5113,Z1501,Z1501⟩,⟨Z2632,Z6096,Z2632,Z2632⟩,⟨(R u112 Z3302 112),Z7122,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7159,(R u65 Z22 65)⟩,⟨Z916,Z4326,Z916,Z916⟩,⟨Z1521,Z5162,Z1521,Z1521⟩,⟨Z2675,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3620,(R (R Z7357 u34 34) u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨Z1066,(R Z4540 u120 120),Z1066,Z1066⟩,⟨Z1654,Z5338,Z1654,Z1654⟩,⟨(R (R Z2856 u103 103) u120 120),Z6752,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R Z7599 u85 85),(R u91 Z546 91)⟩,⟨(R u8 Z1204 8),Z4922,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5539,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6947,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4166,(R (R Z7755 u34 34) u98 98),Z706⟩,⟨(R u91 Z1385 91),(R Z5051 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z5804,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3208,(R Z7040 u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3447,(R Z7208 u108 108),(R u1 Z38 1)⟩,⟨Z935,Z4376,Z935,Z935⟩,⟨Z1539,Z5194,Z1539,Z1539⟩,⟨(R u37 Z2716 37),(R (R Z6536 u34 34) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3727,(R (R Z7494 u85 85) u108 108),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1108,Z4632,Z1108,Z1108⟩,⟨(R u100 Z1799 100),Z5371,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2885 u40 40),(R (R (R Z6808 u34 34) u85 85) u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z612 u80 80),Z3891,Z7640,(R Z612 u80 80)⟩,⟨Z1223,Z4955,Z1223,Z1223⟩,⟨Z2227,Z5641,Z2227,Z2227⟩,⟨(R Z3101 u108 108),Z6973,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z731 16),Z4198,Z7784,(R u16 Z731 16)⟩,⟨(R u27 Z1402 27),Z5074,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2542,(R Z5857 u120 120),Z2542,Z2542⟩,⟨Z3246,(R Z7082 u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R (R Z7255 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1001,Z4428,Z1001,Z1001⟩,⟨(R u27 Z1558 27),Z5245,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2770,(R Z6576 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z472,Z3773,(R (R Z7526 u34 34) u98 98),Z472⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R u101 Z1898 101),Z5432,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2941 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4088,Z7673,Z657⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4990,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z5697,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R (R (R Z6994 u34 34) u98 98) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4242,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1456,Z5097,Z1456,Z1456⟩,⟨(R Z2590 u98 98),(R (R Z6063 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3275,(R (R Z7108 u34 34) u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3572,(R (R Z7333 u34 34) u98 98),(R u100 Z176 100)⟩,⟨Z1028,(R Z4498 u120 120),Z1028,Z1028⟩,⟨(R u91 Z1597 91),Z5283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6728,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z498,Z3822,(R (R Z7571 u85 85) u108 108),Z498⟩,⟨Z1173,Z4728,Z1173,Z1173⟩,⟨(R u121 Z2093 121),Z5487,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),Z6911,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z680,Z4126,Z7728,Z680⟩,⟨Z1355,Z5023,Z1355,Z1355⟩,⟨(R Z2380 u102 102),Z5730,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3188,(R Z7020 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨Z1505,Z5118,Z1505,Z1505⟩,⟨Z2642,(R (R Z6131 u34 34) u98 98),Z2642,Z2642⟩,⟨(R Z3312 u120 120),(R (R (R Z7130 u34 34) u98 98) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R (R Z7135 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z898,(R Z4300 u120 120),Z898,Z898⟩,⟨Z1510,(R Z5134 u120 120),Z1510,Z1510⟩,⟨Z2648,(R Z6206 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3591,Z7341,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1033,Z4508,Z1033,Z1033⟩,⟨Z1621,Z5313,Z1621,Z1621⟩,⟨Z2817,Z6736,Z2817,Z2817⟩⟩,⟨⟨Z506,Z3828,(R Z7584 u85 85),Z506⟩,⟨Z1184,Z4906,Z1184,Z1184⟩,⟨Z2112,(R Z5503 u120 120),Z2112,Z2112⟩,⟨(R u121 Z2978 121),Z6920,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4136,(R (R Z7737 u34 34) u98 98),(R u16 Z685 16)⟩,⟨(R u27 Z1364 27),Z5028,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2406 u48 48),(R Z5743 u120 120),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3197,Z7026,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z7168,(R u65 Z27 65)⟩,⟨Z924,Z4348,Z924,Z924⟩,⟨Z1528,Z5180,Z1528,Z1528⟩,⟨(R u100 Z2683 100),Z6480,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u8 Z308 8),Z3649,Z7366,(R u8 Z308 8)⟩,⟨Z1097,Z4550,Z1097,Z1097⟩,⟨Z1659,Z5352,Z1659,Z1659⟩,⟨Z2863,Z6760,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R (R Z7615 u85 85) u108 108),(R u91 Z557 91)⟩,⟨Z1210,Z4934,Z1210,Z1210⟩,⟨Z2171,Z5587,Z2171,Z2171⟩,⟨Z3069,Z6956,Z3069,Z3069⟩⟩,⟨⟨Z717,(R Z4176 u120 120),(R (R Z7760 u34 34) u98 98),Z717⟩,⟨(R u91 Z1391 91),Z5056,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2488,Z5814,Z2488,Z2488⟩,⟨Z3219,Z7049,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7231 u108 108),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z4400,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1544,Z5222,Z1544,Z1544⟩,⟨(R u101 Z2734 101),(R (R Z6550 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3745,Z7509,(R (R u8 Z376 8) u40 40)⟩,⟨Z1113,Z4648,Z1113,Z1113⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5404 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2930 121),(R Z6822 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4060,(R (R Z7648 u34 34) u98 98),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1248 u72 72),(R Z4962 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2249 u36 36) u48 48),(R Z5649 u120 120),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨(R u57 Z3112 57),Z6979,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z764,Z4208,(R Z7823 u108 108),Z764⟩,⟨(R u91 Z1423 91),Z5083,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2565 u34 34),(R Z5869 u120 120),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3259,(R Z7088 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3525,Z7279,(R u65 Z125 65)⟩,⟨Z1011,(R Z4456 u120 120),Z1011,Z1011⟩,⟨(R u27 Z1566 27),Z5255,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2777,Z6707,Z2777,Z2777⟩⟩,⟨⟨Z482,Z3784,(R Z7532 u108 108),Z482⟩,⟨(R Z1145 u85 85),Z4704,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5456,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2946,Z6882,Z2946,Z2946⟩⟩,⟨⟨Z669,Z4104,(R (R Z7688 u34 34) u98 98),Z669⟩,⟨Z1329,Z4999,Z1329,Z1329⟩,⟨Z2348,Z5705,Z2348,Z2348⟩,⟨Z3172,(R (R Z6999 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z789 16),Z4252,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1483,Z5103,Z1483,Z1483⟩,⟨Z2600,Z6078,Z2600,Z2600⟩,⟨(R Z3287 u48 48),Z7114,(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,Z7142,(R u1 Z15 1)⟩,⟨Z906,Z4312,Z906,Z906⟩,⟨Z1514,Z5140,Z1514,Z1514⟩,⟨Z2654,(R (R Z6256 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3603,Z7347,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1038,Z4520,Z1038,Z1038⟩,⟨Z1634,Z5328,Z1634,Z1634⟩,⟨Z2831,(R Z6741 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z510,Z3833,(R (R (R Z7591 u34 34) u85 85) u98 98),Z510⟩,⟨(R Z1196 u85 85),Z4912,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2129,Z5508,Z2129,Z2129⟩,⟨(R u121 Z2982 121),Z6926,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z689,Z4144,(R (R (R Z7748 u34 34) u98 98) u108 108),Z689⟩,⟨(R u91 Z1378 91),Z5035,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2412 112),(R Z5748 u120 120),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3201,Z7030,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R (R Z7178 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z928,Z4358,Z928,Z928⟩,⟨Z1532,Z5184,Z1532,Z1532⟩,⟨(R u100 Z2693 100),(R (R Z6496 u34 34) u98 98),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3666,Z7389,(R (R Z349 u72 72) u103 103)⟩,⟨Z1101,Z4604,Z1101,Z1101⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5361,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2870,Z6773,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z576 16),Z3879,(R Z7623 u85 85),(R u16 Z576 16)⟩,⟨(R u8 Z1215 8),Z4946,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2193,Z5600,Z2193,Z2193⟩,⟨Z3076,(R (R (R Z6961 u34 34) u85 85) u98 98),Z3076,Z3076⟩⟩,⟨⟨(R Z721 u80 80),Z4184,(R (R Z7764 u34 34) u98 98),(R Z721 u80 80)⟩,⟨(R u27 Z1395 27),Z5061,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2519 121),(R Z5828 u120 120),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3232,Z7057,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7242,(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z4410,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1548,(R Z5231 u120 120),Z1548,Z1548⟩,⟨Z2753,(R (R Z6557 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3750,(R Z7515 u108 108),(R u65 Z434 65)⟩,⟨Z1133,Z4682,Z1133,Z1133⟩,⟨(R u37 Z1875 37),Z5409,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2934 121),Z6833,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,Z4068,Z7654,Z640⟩,⟨(R (R Z1252 u72 72) u120 120),Z4980,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),(R Z5659 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),Z6983,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z770,Z4220,Z7838,Z770⟩,⟨(R u91 Z1427 91),Z5087,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2574,Z5986,Z2574,Z2574⟩,⟨Z3264,(R Z7095 u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,Z7291,(R u65 Z130 65)⟩,⟨Z1016,Z4470,Z1016,Z1016⟩,⟨(R u91 Z1584 91),Z5263,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2786,Z6717,Z2786,Z2786⟩⟩,⟨⟨Z488,Z3810,(R Z7549 u108 108),Z488⟩,⟨Z1151,(R Z4714 u120 120),Z1151,Z1151⟩,⟨(R u37 Z1969 37),Z5462,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2950 57),(R (R Z6891 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4112,(R (R Z7693 u34 34) u98 98),(R u16 Z673 16)⟩,⟨Z1345,Z5004,Z1345,Z1345⟩,⟨(R Z2355 u48 48),(R Z5721 u120 120),(R Z2355 u48 48),(R Z2355 u48 48)⟩,⟨Z3178,Z7005,Z3178,Z3178⟩⟩,⟨⟨Z830,Z4260,Z830,Z830⟩,⟨(R Z1498 u85 85),Z5110,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2621,Z6084,Z2621,Z2621⟩,⟨(R u112 Z3296 112),(R (R Z7118 u34 34) u98 98),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7155 u108 108),(R u65 Z19 65)⟩,⟨Z911,Z4320,Z911,Z911⟩,⟨Z1518,Z5157,Z1518,Z1518⟩,⟨Z2662,(R (R Z6363 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z261 8),Z3615,(R (R Z7353 u34 34) u98 98),(R u8 Z261 8)⟩,⟨Z1044,Z4532,Z1044,Z1044⟩,⟨Z1647,Z5334,Z1647,Z1647⟩,⟨Z2850,Z6747,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R (R (R Z7595 u34 34) u85 85) u98 98),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),(R Z4917 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2150,Z5534,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6930,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z703,Z4156,(R (R (R Z7752 u34 34) u98 98) u108 108),Z703⟩,⟨(R u91 Z1382 91),Z5045,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,Z5752,Z2420,Z2420⟩,⟨Z3205,Z7035,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3443,Z7186,Z35⟩,⟨Z932,Z4366,Z932,Z932⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨(R u37 Z2706 37),Z6520,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3716,(R Z7489 u85 85),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨(R Z1787 u36 36),Z5368,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2880 u40 40),Z6795,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z589,Z3883,(R Z7628 u85 85),Z589⟩,⟨Z1219,Z4951,Z1219,Z1219⟩,⟨(R Z2221 u108 108),(R Z5621 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3096,(R Z6968 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u16 Z726 16),Z4192,(R (R Z7768 u34 34) u98 98),(R u16 Z726 16)⟩,⟨(R u27 Z1399 27),(R Z5069 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2532 121),(R Z5853 u120 120),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3239,Z7063,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R (R Z7252 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z4418,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1552,Z5241,Z1552,Z1552⟩,⟨Z2765,(R (R Z6564 u34 34) u98 98),Z2765,Z2765⟩⟩,⟨⟨Z455,Z3755,(R (R Z7522 u34 34) u98 98),Z455⟩,⟨Z1137,Z4687,Z1137,Z1137⟩,⟨(R u37 Z1883 37),Z5420,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2938 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z647,Z4078,(R Z7669 u108 108),Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4987 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z5693,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z6990,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4236,Z7847,(R Z774 u80 80)⟩,⟨Z1446,Z5091,Z1446,Z1446⟩,⟨Z2585,Z6060,Z2585,Z2585⟩,⟨Z3269,(R Z7101 u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3566,(R (R (R Z7322 u34 34) u85 85) u98 98),(R u8 Z158 8)⟩,⟨Z1022,Z4490,Z1022,Z1022⟩,⟨(R u91 Z1591 91),Z5267,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6721 u34 34) u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z495,Z3817,Z7565,Z495⟩,⟨Z1164,Z4722,Z1164,Z1164⟩,⟨(R u37 Z1973 37),Z5480,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2954 57),Z6906,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z677,Z4120,(R Z7698 u108 108),Z677⟩,⟨Z1352,Z5010,Z1352,Z1352⟩,⟨(R u112 Z2367 112),Z5726,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3184,(R Z7017 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z866 65),Z4272,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1502,Z5114,Z1502,Z1502⟩,⟨Z2633,Z6100,Z2633,Z2633⟩,⟨Z3303,Z7124,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z7160,(R u65 Z23 65)⟩,⟨Z918,Z4328,Z918,Z918⟩,⟨Z1524,Z5163,Z1524,Z1524⟩,⟨(R u100 Z2676 100),(R (R Z6424 u85 85) u108 108),(R u100 Z2676 100),(R u100 Z2676 100)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3642,(R (R Z7358 u34 34) u98 98),(R (R Z296 u72 72) u102 102)⟩,⟨Z1067,Z4542,Z1067,Z1067⟩,⟨(R Z1655 u80 80),Z5339,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6753,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R Z7601 u85 85),(R u91 Z548 91)⟩,⟨Z1205,Z4924,Z1205,Z1205⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5562 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6948,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4168,(R (R Z7756 u34 34) u98 98),Z707⟩,⟨(R u91 Z1387 91),(R Z5052 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2464 112),Z5805,(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨Z3209,Z7041,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3449,Z7209,(R u1 Z40 1)⟩,⟨Z936,Z4378,Z936,Z936⟩,⟨Z1540,Z5196,Z1540,Z1540⟩,⟨(R u37 Z2719 37),(R (R (R Z6542 u34 34) u98 98) u108 108),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3729,(R Z7495 u85 85),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1109,(R Z4634 u120 120),Z1109,Z1109⟩,⟨(R u100 Z1801 100),Z5388,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u57 Z2915 57),(R Z6812 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4050,(R (R Z7643 u34 34) u98 98),(R (R Z613 u80 80) u108 108)⟩,⟨Z1228,Z4957,Z1228,Z1228⟩,⟨Z2233,Z5642,Z2233,Z2233⟩,⟨(R Z3102 u108 108),(R Z6975 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z732 16),Z4200,Z7786,(R u16 Z732 16)⟩,⟨(R u27 Z1403 27),Z5076,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2554,(R Z5858 u120 120),Z2554,Z2554⟩,⟨Z3247,Z7083,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R (R Z7256 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1002,Z4436,Z1002,Z1002⟩,⟨(R u27 Z1559 27),Z5246,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2771,Z6596,Z2771,Z2771⟩⟩,⟨⟨Z475,Z3775,(R (R Z7527 u34 34) u98 98),Z475⟩,⟨Z1141,(R Z4694 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z5441,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2942 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4089,Z7679,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4993,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),(R Z5698 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R (R Z6995 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4244,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1461,(R Z5098 u120 120),Z1461,Z1461⟩,⟨(R Z2591 u98 98),(R (R Z6064 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3277,Z7109,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3574,(R Z7336 u108 108),(R u100 Z182 100)⟩,⟨Z1029,(R Z4500 u120 120),Z1029,Z1029⟩,⟨(R u91 Z1598 91),Z5286,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,Z6731,Z2806,Z2806⟩⟩,⟨⟨Z499,Z3823,(R Z7572 u85 85),Z499⟩,⟨Z1180,Z4730,Z1180,Z1180⟩,⟨(R u121 Z2096 121),(R Z5495 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),Z6913,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z681,Z4128,Z7729,Z681⟩,⟨Z1356,Z5024,Z1356,Z1356⟩,⟨Z2382,Z5738,Z2382,Z2382⟩,⟨Z3192,(R Z7021 u108 108),Z3192,Z3192⟩⟩,⟨⟨Z887,Z4292,Z887,Z887⟩,⟨Z1506,(R Z5123 u120 120),Z1506,Z1506⟩,⟨Z2644,(R (R Z6132 u34 34) u98 98),Z2644,Z2644⟩,⟨Z3321,(R (R Z7131 u34 34) u98 98),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40176 ok40176)
