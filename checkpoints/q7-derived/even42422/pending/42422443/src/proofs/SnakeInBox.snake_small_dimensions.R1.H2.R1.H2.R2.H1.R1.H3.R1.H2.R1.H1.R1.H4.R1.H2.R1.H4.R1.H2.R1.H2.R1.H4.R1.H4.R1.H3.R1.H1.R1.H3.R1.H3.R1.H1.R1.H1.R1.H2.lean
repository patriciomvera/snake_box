import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s40452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113643749955258445950812216) (lf 7305649320498383061004) (lf 57349)) (node (lf 125906229469349) (lf 3309929) (lf 8707863110767084290118) (lf 125906229469349)) (node (lf 106115557171361) (lf 900822184887795740) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099679) (lf 1112467182681440268) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 113260302033030) (lf 69827243663455) (lf 846754801177296910) (lf 113260302033030)) (node (lf 61026049777679) (lf 107214866432028) (lf 61026049777679) (lf 61026049777679)) (node (lf 127556839325892) (lf 1035920280117411880) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307766132963) (lf 1112519965414375528) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10330428900450345598996) (lf 3227925) (lf 1153002877057957908) (lf 10330428900450345598996)) (node (lf 466967) (lf 963877534721294388) (lf 466967) (lf 466967)) (node (lf 6510223439) (lf 1144037459110920236) (lf 6510223439) (lf 6510223439)) (node (lf 136904835899561) (lf 96767761055776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 122606352326807) (lf 3547567) (lf 8707755005684329529380) (lf 122606352326807)) (node (lf 68723570860077) (lf 810731499300290584) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526963769417) (lf 9150611991234194735176) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248886961) (lf 14898937936) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 1335429) (lf 16980599003) (lf 8560172032700990390284) (lf 1335429)) (node (lf 15503532199) (lf 3391859) (lf 1062977062656868432) (lf 15503532199)) (node (lf 680003) (lf 1035937872303685660) (lf 680003) (lf 680003)) (node (lf 70925010329681) (lf 98415820800014) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1812111379) (lf 70927023808577) (lf 1071934784022380558) (lf 1812111379)) (node (lf 16040583343) (lf 878304192522305566) (lf 16040583343) (lf 16040583343)) (node (lf 876635) (lf 8486403086197690269736) (lf 876635) (lf 876635)) (node (lf 9003074085041039229124) (lf 130851279847436) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 85232590957988797898440714) (lf 3391773) (lf 8117450182627737239578) (lf 85232590957988797898440714)) (node (lf 1368215) (lf 900827140743299136) (lf 1368215) (lf 1368215)) (node (lf 51133264076821) (lf 7084387492795500675124) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943843) (lf 11006509092) (lf 16040943843) (lf 16040943843))) (node (node (lf 18144022470681) (lf 3293515) (lf 8560172052492199690288) (lf 18144022470681)) (node (lf 106115557187765) (lf 9371846792941266337816) (lf 106115557187765) (lf 106115557187765)) (node (lf 6107586587) (lf 9372081019704308629600) (lf 6107586587) (lf 6107586587)) (node (lf 2007219) (lf 127558247841886) (lf 2007219) (lf 2007219)))) (node (node (node (lf 10000375941) (lf 68727329366109) (lf 8560280119092047478796) (lf 10000375941)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377182341) (lf 1117018059967332380) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212065) (lf 1112511164489383968) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 83418980840616371454885892) (lf 17249067233) (lf 8117261028144852451348) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 1008913530189774888) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436448781) (lf 900818886352863276) (lf 5436448781) (lf 5436448781)) (node (lf 128108608413863) (lf 130851414065166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 33537051025421) (lf 3522857) (lf 8117450185926272122912) (lf 33537051025421)) (node (lf 12416622761) (lf 1117002671837872200) (lf 12416622761) (lf 12416622761)) (node (lf 9003002017000365523092) (lf 9371846811632964010042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980484325) (lf 129754184122416) (lf 16980484325) (lf 16980484325))) (node (node (lf 123705863954585) (lf 3277145) (lf 891816085681651772) (lf 123705863954585)) (node (lf 8523341883) (lf 783718697226534940) (lf 8523341883) (lf 8523341883)) (node (lf 53332555767837) (lf 16577151002) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131061) (lf 8707502790911056789516) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 891803995751956615) (lf 141304224719037) (lf 720654011073822734) (lf 891803995751956615)) (node (lf 15704998050) (lf 878307490654584856) (lf 15704998050) (lf 15704998050)) (node (lf 8486466157489772093634) (lf 1144001175226777630) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139264549) (lf 135802840088644) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5838725143) (lf 3227907) (lf 8117360107336654782484) (lf 5838725143)) (node (lf 93091568025198314593337364) (lf 136352529055788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376005711) (lf 963880277192015916) (lf 6376005711) (lf 6376005711)) (node (lf 57731139051561) (lf 140747421515796) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85837127663781805736230924) (lf 3506487) (lf 8707854082677108604960) (lf 85837127663781805736230924)) (node (lf 138001528627387) (lf 1026943873429831776) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332287348821) (lf 8486403099391829803072) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114718415) (lf 120959433146436) (lf 17114718415) (lf 17114718415))) (node (node (lf 1351717) (lf 3440993) (lf 1071964470836330564) (lf 1351717)) (node (lf 35738221944865) (lf 123151745122332) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135030266232520916) (lf 1466448) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16443416757) (lf 7231817308207136849932) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548869) (lf 1153058410315284712) (lf 6936768482219049484300) (lf 548869)) (node (lf 1026919682362613922) (lf 3260781) (lf 9445795924111591833670) (lf 1026919682362613922)) (node (lf 106115288670369) (lf 1035930175722176540) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161194654) (lf 1112477078286237708) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 2214715405) (lf 141304358887615) (lf 8117450176030667472910) (lf 2214715405)) (node (lf 91277957943850287122137102) (lf 117660831105052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15570903238) (lf 7896017203845363302440) (lf 15570903238) (lf 15570903238)) (node (lf 130307497681061) (lf 87970325725196) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 101715631349909) (lf 3375385) (lf 720660608143589402) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 1116999922052169780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150867) (lf 1117019159478976556) (lf 14430150867) (lf 14430150867)) (node (lf 136904835670185) (lf 10738073632) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87421577519247) (lf 3260741) (lf 1044925280483409956) (lf 87421577519247)) (node (lf 68723839311925) (lf 963853888912588824) (lf 68723839311925) (lf 68723839311925)) (node (lf 103972048137830297584173128) (lf 9372062992111659581512) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140753462198448) (lf 17180917840) (lf 140753462198448) (lf 140753462198448)))) (node (node (node (lf 1597575) (lf 17114816699) (lf 8191246158425383026700) (lf 1597575)) (node (lf 15503581351) (lf 3252619) (lf 1153043558988234840) (lf 15503581351)) (node (lf 1728707) (lf 1008922871206674460) (lf 1728707) (lf 1728707)) (node (lf 70925010313305) (lf 1112496870032703508) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 10403094675) (lf 70926889394241) (lf 1152999578523074574) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 1026927928028200990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794253) (lf 9298113868637915480104) (lf 1794253) (lf 1794253)) (node (lf 9003074083391570215076) (lf 87970459942926) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 102265185853586) (lf 3473695) (lf 1153006175592775706) (lf 102265185853586)) (node (lf 1515577) (lf 1008913531800387648) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 127554355527716) (lf 2056427) (lf 2056427))) (node (node (lf 4362346527) (lf 3244369) (lf 1062946276331094064) (lf 4362346527)) (node (lf 105565801365684) (lf 9150593950447406153752) (lf 105565801365684) (lf 105565801365684)) (node (lf 16846135515) (lf 9298276031209849946212) (lf 16846135515) (lf 16846135515)) (node (lf 2023603) (lf 129757942218856) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221666949) (lf 114852675792889672658288700) (lf 6051198666989325418510) (lf 13221666949)) (node (lf 128105521160357) (lf 3359103) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670170696942895236) (lf 1135043453861691420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668512) (lf 882803945067020336) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 99516071190661) (lf 141304224751841) (lf 7231844334202947633172) (lf 99516071190661)) (node (lf 105564995961000) (lf 1135014319756378152) (lf 105564995961000) (lf 105564995961000)) (node (lf 7315628109) (lf 900822184887795756) (lf 7315628109) (lf 7315628109)) (node (lf 9076843046387410583718) (lf 90169885884436) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 33537319477269) (lf 3440943) (lf 8117459193125526880288) (lf 33537319477269)) (node (lf 12953526425) (lf 963886881576763476) (lf 12953526425) (lf 12953526425)) (node (lf 52232775721031) (lf 9150539925943575281722) (lf 52232775721031) (lf 52232775721031)) (node (lf 1957999) (lf 108864268189756) (lf 1957999) (lf 1957999))) (node (node (lf 123156108132504) (lf 3244381) (lf 8781541995173441486908) (lf 123156108132504)) (node (lf 12953575611) (lf 1008898681950502940) (lf 12953575611) (lf 12953575611)) (node (lf 105180088500219139439820828) (lf 16577200160) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7852564565) (lf 6051198665889813790732) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1155085) (lf 139104664527069) (lf 6936714440123032567822) (lf 1155085)) (node (lf 59926672416805) (lf 1008913529116033048) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 9297996769550045495326) (lf 1646665) (lf 1646665)) (node (lf 59930430971973) (lf 1112519962998456388) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10268893319) (lf 3383707) (lf 882786896731209748) (lf 10268893319)) (node (lf 101716973625493) (lf 900827139535339566) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449731143) (lf 1117002666804314156) (lf 7449731143) (lf 7449731143)) (node (lf 13282196222757367775272) (lf 103364428267546) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 52229017165851) (lf 3440955) (lf 8117360116132747804708) (lf 52229017165851)) (node (lf 12819325083) (lf 1144037459110920259) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348809) (lf 9298167925027583557696) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773452463) (lf 130855037943876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 55528357437477) (lf 3195235) (lf 990900775847329862) (lf 55528357437477)) (node (lf 96716463925156082222497824) (lf 138546786959388) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911)) (node (lf 974935) (lf 8117261023746805940236) (lf 974935) (lf 974935))))) (node (node (node (node (lf 548871) (lf 1153058410315186360) (lf 8707655913298387664908) (lf 548871)) (node (lf 1026919682362613892) (lf 3211631) (lf 130849266401360) (lf 1026919682362613892)) (node (lf 7121298999747529801888) (lf 954868679756480540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 1112492471449255948) (lf 1843297) (lf 1843297))) (node (node (lf 5436088335) (lf 9445881521099733975230) (lf 891790797451083790) (lf 5436088335)) (node (lf 11879702671) (lf 136352529055772) (lf 11879702671) (lf 11879702671)) (node (lf 745549) (lf 8264979106917989695528) (lf 745549) (lf 745549)) (node (lf 130307766132901) (lf 107761535320076) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 101165338640532) (lf 3490073) (lf 6936714446720102334490) (lf 101165338640532)) (node (lf 1515671) (lf 900827140340645946) (lf 1515671) (lf 1515671)) (node (lf 14430134419) (lf 1144052852273938476) (lf 14430134419) (lf 14430134419)) (node (lf 7315742819) (lf 127554087092256) (lf 7315742819) (lf 7315742819))) (node (node (lf 122608365592719) (lf 3211591) (lf 8707854084876131860516) (lf 122608365592719)) (node (lf 33538661785629) (lf 7379508360984463310872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1794139) (lf 9298185950421209350228) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 15838576728) (lf 958563) (lf 958563)))) (node (node (node (lf 873787397950718084) (lf 70926889607277) (lf 990868890010124300) (lf 873787397950718084)) (node (lf 57727649128485) (lf 3449251) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 1144030862041055260) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 70925010313249) (lf 1071955127940530202) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7748434236364146507923) (lf 14167680482238152835136) (lf 8707908115977032499214) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 107213658357800) (lf 3288719405) (lf 3288719405)) (node (lf 1925327) (lf 9298185926231953539112) (lf 1925327) (lf 1925327)) (node (lf 61029942616135) (lf 107761669537806) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 981886983952621714) (lf 3326241) (lf 8560280126788628873242) (lf 981886983952621714)) (node (lf 8120639541) (lf 1135014321366990912) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 8486403092794760036404) (lf 134705007206597) (lf 134705007206597)) (node (lf 13429788191944845590604) (lf 103365904662576) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 6509830173) (lf 3391829) (lf 8707854091473201627184) (lf 6509830173)) (node (lf 138551351550132) (lf 954849988058529820) (lf 138551351550132) (lf 138551351550132)) (node (lf 14967070875) (lf 9396215820) (lf 14967070875) (lf 14967070875)) (node (lf 1859795) (lf 140753327095916) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4764852231) (lf 141304224768237) (lf 8117234003248553295886) (lf 4764852231)) (node (lf 1044931881915957412) (lf 3539327) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 56630687899719) (lf 7822176178857304195102) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023779) (lf 882808893070671932) (lf 15504023779) (lf 15504023779))) (node (node (lf 954846693886673028) (lf 141304224555201) (lf 8707583860102396117012) (lf 954846693886673028)) (node (lf 1532083) (lf 107215269134380) (lf 1532083) (lf 1532083)) (node (lf 15906480325) (lf 1116994970222805036) (lf 15906480325) (lf 15906480325)) (node (lf 66527500755045) (lf 108861583835156) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 51131384602653) (lf 3424565) (lf 1044923081460154400) (lf 51131384602653)) (node (lf 16711622809) (lf 1117009268907638868) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13503516619794991923246) (lf 122058407919676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 123158188531864) (lf 3162463) (lf 891820483728162884) (lf 123158188531864)) (node (lf 12819325103) (lf 1134999473395925020) (lf 12819325103) (lf 12819325103)) (node (lf 105181121531399715324264476) (lf 16577331248) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114405) (lf 666609716033650700) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13691363460) (lf 9445872513900345131228) (lf 8560027918612425900046) (lf 13691363460)) (node (lf 33538124849165) (lf 1144021517937393688) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 9150539910550412492830) (lf 48933703852103) (lf 48933703852103)) (node (lf 64328745918533) (lf 1062958375723958342) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10671546503) (lf 3260685) (lf 8191246162823429537812) (lf 10671546503)) (node (lf 134702322458773) (lf 1026927929101942830) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449731087) (lf 1026937269984591916) (lf 7449731087) (lf 7449731087)) (node (lf 128108608659625) (lf 10335485978) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 86440483642843358226989070) (lf 3277117) (lf 8707709969688055742500) (lf 86440483642843358226989070)) (node (lf 35738222026805) (lf 1135032463510175844) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106505241) (lf 8265105225299742343240) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248936173) (lf 120959567364166) (lf 17248936173) (lf 17248936173))) (node (node (lf 88255274414894044227608610) (lf 3457381) (lf 990900775847395398) (lf 88255274414894044227608610)) (node (lf 96718788228421268019740704) (lf 1008901980485435420) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 69825364418591) (lf 16577708126) (lf 69825364418591) (lf 69825364418591)) (node (lf 2023639) (lf 6936696424625011425292) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 548899) (lf 8389615675) (lf 8117414146134136815628) (lf 548899)) (node (lf 6912598055) (lf 3309935) (lf 1153042459476590672) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 954873077803057180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690051105) (lf 1112510063635562508) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 5436219405) (lf 70927023841401) (lf 78071231807502) (lf 5436219405)) (node (lf 131403519221903) (lf 878294296917508126) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 9371783751342576058408) (lf 876623) (lf 876623)) (node (lf 134706081079493) (lf 120955675049996) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 32437673631771) (lf 3244315) (lf 7231970438291049119770) (lf 32437673631771)) (node (lf 1466519) (lf 1026927929907249210) (lf 1466519) (lf 1466519)) (node (lf 48933972369429) (lf 8265096203806836424750) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040960235) (lf 96768029491236) (lf 16040960235) (lf 16040960235))) (node (node (lf 8191210140627843104910) (lf 3162443) (lf 7305793455477668479024) (lf 8191210140627843104910)) (node (lf 95507501207548606221221916) (lf 8265042148516679974936) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241869851) (lf 9298185957018279116896) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 127558113624156) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 70926889558109) (lf 1071933684510752780) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 3187075) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125907840344261) (lf 1117015860944044060) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194929471084095537184) (lf 98417028759584) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 46732801155093) (lf 141304359002337) (lf 7231817312605183361044) (lf 46732801155093)) (node (lf 35737416605737) (lf 878307491728326696) (lf 35737416605737) (lf 35737416605737)) (node (lf 1053962173398220994) (lf 9371981909726180720680) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 108203214782563847118569510) (lf 120955809267726) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 51129505521691) (lf 3326245) (lf 7305757417884556427296) (lf 51129505521691)) (node (lf 3825541145) (lf 1008916274136809539) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269653364932) (lf 9372062981116543303732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 110016824868412175078228012) (lf 11811881008) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 53330676293657) (lf 3473751) (lf 8560172059089269456956) (lf 53330676293657)) (node (lf 4362592287) (lf 1116979577059786780) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 9530433550) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 7231763265011608305676) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208351879) (lf 139105067180221) (lf 693632413309550606) (lf 11208351879)) (node (lf 12550791331) (lf 107212584484888) (lf 12550791331) (lf 12550791331)) (node (lf 98531217785703672605851654) (lf 963857187447603230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 891820490371940420) (lf 15504007331) (lf 15504007331))) (node (node (lf 954862087250813060) (lf 17248821441) (lf 8117306064141126238228) (lf 954862087250813060)) (node (lf 31339638464533) (lf 117660831105068) (lf 31339638464533) (lf 31339638464533)) (node (lf 15906480269) (lf 1116998268757737516) (lf 15906480269) (lf 15906480269)) (node (lf 66527500754985) (lf 122055723565076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 51131384569869) (lf 3359031) (lf 990879885126467616) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 1026938375871692886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951382) (lf 9298276008120105762874) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114718443) (lf 140750105870396) (lf 17114718443) (lf 17114718443))) (node (node (lf 1351843) (lf 3293535) (lf 990899676335702084) (lf 1351843)) (node (lf 17114325167) (lf 102258474057756) (lf 17114325167) (lf 17114325167)) (node (lf 123709890928845) (lf 16577495108) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549845) (lf 8707529812508821061644) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1171471) (lf 9335178535360133824700) (lf 8117360104038119899150) (lf 1171471)) (node (lf 11068316686594672459788) (lf 4496654364) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729796874309) (lf 810740295393443880) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304280612) (lf 135804584968280) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1253401) (lf 3326223) (lf 1062930883168305172) (lf 1253401)) (node (lf 9002839869819446395028) (lf 878304193998700596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040845519) (lf 1144031961552699436) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915945) (lf 129752707727386) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88521357615247) (lf 3408193) (lf 8707745998485074772004) (lf 88521357615247)) (node (lf 33539064504365) (lf 1144040762276560998) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287332377) (lf 9150593976835685220424) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248936113) (lf 130855172161606) (lf 17248936113) (lf 17248936113))) (node (node (lf 99517145063587) (lf 3457383) (lf 8191345269503022563398) (lf 99517145063587)) (node (lf 141300197744829) (lf 837768490630152220) (lf 141300197744829) (lf 141300197744829)) (node (lf 105785658228184424395685918) (lf 16577822828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926621024345) (lf 8560009903114404757516) (lf 70926621024345) (lf 70926621024345)))))) (node (node (node (node (node (lf 90117) (lf 113643491687329514818043960) (lf 738667310071709708) (lf 90117)) (node (lf 125905424130181) (lf 3178861) (lf 8781650087062056714310) (lf 125905424130181)) (node (lf 106115557105825) (lf 954865381221548060) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699579551) (lf 1112470481216372748) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 113261375774854) (lf 115457138711704186634747966) (lf 8117414147233648443406) (lf 113261375774854)) (node (lf 61027123585039) (lf 107215269134364) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490503876) (lf 1116985074618040360) (lf 13490503876) (lf 13490503876)) (node (lf 128108474425541) (lf 78074720927756) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 84628054252200188107210772) (lf 3277077) (lf 8560280123490093989908) (lf 84628054252200188107210772)) (node (lf 516135) (lf 1008913530995081268) (lf 516135) (lf 516135)) (node (lf 6510223433) (lf 1035953265466703916) (lf 6510223433) (lf 6510223433)) (node (lf 16712016073) (lf 103364830920736) (lf 16712016073) (lf 16712016073))) (node (node (lf 105014166282383) (lf 3178821) (lf 90165859713060) (lf 105014166282383)) (node (lf 68723570860061) (lf 864774695634042904) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287234073) (lf 9371972920119112007752) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753462198504) (lf 15570108496) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 1597573) (lf 16980598971) (lf 8707745985290935238668) (lf 1597573)) (node (lf 11745419427) (lf 3424627) (lf 1071986461069115472) (lf 11745419427)) (node (lf 811075) (lf 1117002666804314140) (lf 811075) (lf 811075)) (node (lf 53332689952801) (lf 135799216144398) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5570207763) (lf 70927023611969) (lf 1152999578523009038) (lf 5570207763)) (node (lf 16040452239) (lf 878307491057238046) (lf 16040452239) (lf 16040452239)) (node (lf 99740291233317385855844362) (lf 9150485872852442087464) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9003074085041039229092) (lf 140746884644876) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 85232590957989897410068490) (lf 3490077) (lf 8191246166121964421146) (lf 85232590957989897410068490)) (node (lf 2023591) (lf 954870336271843392) (lf 2023591) (lf 2023591)) (node (lf 48933972254741) (lf 8264979113515059462196) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846282987) (lf 11006574628) (lf 16846282987) (lf 16846282987))) (node (node (lf 2214846493) (lf 3342667) (lf 8707746005082144538672) (lf 2214846493)) (node (lf 139101174472891) (lf 8265096191712208519192) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584825608357357961242) (lf 9150621013826612281444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 129757271130206) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074117765) (lf 68727329366077) (lf 8707854071681992327180) (lf 11074117765)) (node (lf 128104984289447) (lf 3441021) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 1135032458745249820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345490593) (lf 1112496871106445348) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 83418980840616371656237060) (lf 17249067201) (lf 8559982885914686996500) (lf 83418980840616371656237060)) (node (lf 11879702697) (lf 1026927928699289640) (lf 11879702697) (lf 11879702697)) (node (lf 6241755205) (lf 1135006070465789996) (lf 6241755205) (lf 6241755205)) (node (lf 131407143297191) (lf 140747018862606) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 51129237069837) (lf 3457325) (lf 8191237162221244547104) (lf 51129237069837)) (node (lf 12416622745) (lf 1135017070347386952) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653250196) (lf 8265096210403906191418) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 15906676941) (lf 130853695766576) (lf 15906676941) (lf 15906676941))) (node (node (lf 123708011454623) (lf 3490139) (lf 8117459208518689669180) (lf 123708011454623)) (node (lf 4228243487) (lf 837761893560287260) (lf 4228243487) (lf 4228243487)) (node (lf 68725987057693) (lf 10737836064) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 8781289767206029213708) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 106507) (lf 141304224653533) (lf 720654011610693646) (lf 106507)) (node (lf 128655344124066) (lf 900827138058944536) (lf 128655344124066) (lf 128655344124066)) (node (lf 7896134315035445444742) (lf 7822257243650597011486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162520101) (lf 1112511166905303108) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 7231970434992514236436) (lf 84023517438318590189256710)) (node (lf 93091568007182266614972436) (lf 138551552344108) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7449747535) (lf 1008916274136809516) (lf 7449747535) (lf 7449747535)) (node (lf 66527500509225) (lf 87971265249306) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302559) (lf 3522871) (lf 6936768495413189017636) (lf 1302559)) (node (lf 12685107355) (lf 1035951072684589152) (lf 12685107355) (lf 12685107355)) (node (lf 48934106603593) (lf 9150485886046581620800) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114718383) (lf 122058944790596) (lf 17114718383) (lf 17114718383))) (node (node (lf 29140078338083) (lf 3490145) (lf 1062957271447437380) (lf 29140078338083)) (node (lf 70922862567473) (lf 125351036813340) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135030266232520908) (lf 974928) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 991351) (lf 7305604284502109274124) (lf 991351) (lf 991351))))) (node (node (node (node (lf 90119) (lf 9445854497302812360888) (lf 7231916387398939181068) (lf 90119)) (node (lf 1026913085091496068) (lf 3309933) (lf 120952453791824) (lf 1026913085091496068)) (node (lf 141300197695665) (lf 1116994970222805020) (lf 141300197695665) (lf 141300197695665)) (node (lf 9371954918371161129118) (lf 806234502648332300) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3288457229) (lf 141304358756543) (lf 8560172033800502018062) (lf 3288457229)) (node (lf 11142328850567594819598) (lf 123151745310748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15570903236) (lf 8486313014205142695976) (lf 15570903236) (lf 15570903236)) (node (lf 125909316706469) (lf 90169349013516) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 828750302635278484) (lf 3408153) (lf 720660608680460314) (lf 828750302635278484)) (node (lf 1515699) (lf 1135014320561684532) (lf 1515699) (lf 1515699)) (node (lf 14698586323) (lf 1144040757645852716) (lf 14698586323) (lf 14698586323)) (node (lf 9150634525732254580904) (lf 10738139168) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 105014032031887) (lf 3293509) (lf 1062939679261327396) (lf 105014032031887)) (node (lf 35738221912093) (lf 1008889885857382424) (lf 35738221912093) (lf 35738221912093)) (node (lf 103971162662587912732344344) (lf 9372081006510169096264) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753462165680) (lf 14764703832) (lf 140753462165680) (lf 140753462165680)))) (node (node (node (lf 1335443) (lf 16846119099) (lf 8707754992490189996044) (lf 1335443)) (node (lf 15503515783) (lf 3375481) (lf 9445732885811436437596) (lf 15503515783)) (node (lf 1859779) (lf 1026937269984591900) (lf 1859779) (lf 1859779)) (node (lf 53332555800609) (lf 1112492472388780058) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 14161191059) (lf 70926620958785) (lf 8707854072781503954958) (lf 14161191059)) (node (lf 1450033) (lf 1116999920575774750) (lf 1450033) (lf 1450033)) (node (lf 1925325) (lf 9298167911833444024360) (lf 1925325) (lf 1925325)) (node (lf 9003074085041038983332) (lf 90169483231246) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 119857371898002) (lf 3490079) (lf 990876586591584282) (lf 119857371898002)) (node (lf 4362543157) (lf 1026927930309902400) (lf 4362543157) (lf 4362543157)) (node (lf 121510330785989) (lf 9298023803242437673012) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613))) (node (node (lf 6509830175) (lf 3260753) (lf 1071953475720052784) (lf 6509830175)) (node (lf 1135012671898730676) (lf 756691601501437980) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 14832853147) (lf 9372063007504822370404) (lf 14832853147) (lf 14832853147)) (node (lf 2056419) (lf 130857453863016) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13221798021) (lf 114852675792889672121417788) (lf 6936642382528994508814) (lf 13221798021)) (node (lf 128105521225897) (lf 3383707) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172895966150788) (lf 1144050653250650140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652128) (lf 1112496871911751728) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 117110136316053) (lf 141304224751809) (lf 720657309608706068) (lf 117110136316053)) (node (lf 434227) (lf 1144021519011135528) (lf 434227) (lf 434227)) (node (lf 6241755149) (lf 954865381221548076) (lf 6241755149) (lf 6241755149)) (node (lf 9076870068535266164902) (lf 96766955749396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 51129505521685) (lf 3457327) (lf 8707755003485306273824) (lf 51129505521685)) (node (lf 16711688377) (lf 1008922877850550356) (lf 16711688377) (lf 16711688377)) (node (lf 52232775720983) (lf 9298113878533520130106) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438324327) (lf 12617121852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1008911880453079192) (lf 3277149) (lf 9445624781828193304636) (lf 1008911880453079192)) (node (lf 12953575599) (lf 1026913080728420380) (lf 12953575599) (lf 12953575599)) (node (lf 105181121531399715726983196) (lf 12013830180) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 7852564533) (lf 6493920523659648335884) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 3020136461) (lf 139104664527037) (lf 7231862345302922264590) (lf 3020136461)) (node (lf 33538393350157) (lf 1026927927625547800) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453701) (lf 9371783745845017919518) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930430971941) (lf 108863664291910) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14429659287) (lf 3178765) (lf 8117450179329202356244) (lf 14429659287)) (node (lf 103915996881045) (lf 954870335063883822) (lf 103915996881045) (lf 103915996881045)) (node (lf 5302181903) (lf 1135017065582231596) (lf 5302181903) (lf 5302181903)) (node (lf 13282196222757233557544) (lf 107762474844186) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 52229017165839) (lf 3506491) (lf 8707655926492527198244) (lf 52229017165839)) (node (lf 16845856923) (lf 1144037463741677664) (lf 16845856923) (lf 16845856923)) (node (lf 66526963769431) (lf 8265096218100487585864) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773255855) (lf 140750642741316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 55528894308389) (lf 3375461) (lf 999907975236288582) (lf 55528894308389)) (node (lf 96718788228421268288241712) (lf 139646432804892) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69825498701911) (lf 14898937907) (lf 69825498701911) (lf 69825498701911)) (node (lf 2040055) (lf 8191048000041778364428) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 7231970430594467725324) (lf 155659)) (node (lf 1368103) (lf 3244399) (lf 140746079010896) (lf 1368103)) (node (lf 9445602264933595545776) (lf 963875879145439260) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690051161) (lf 1112496869495832588) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 5436219407) (lf 9445881518900173848766) (lf 8117459183229922230286) (lf 5436219407)) (node (lf 16040468655) (lf 138546787147804) (lf 16040468655) (lf 16040468655)) (node (lf 876621) (lf 8412553059507934543912) (lf 876621) (lf 876621)) (node (lf 134705812644037) (lf 108861046964236) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 101165808427158) (lf 3522841) (lf 7305649328194964455450) (lf 101165808427158)) (node (lf 2023609) (lf 954870335869190202) (lf 2023609) (lf 2023609)) (node (lf 8043744303020015894674) (lf 7896107279136445759534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255283307) (lf 129753110380576) (lf 8255283307) (lf 8255283307))) (node (node (lf 7010483411371519295630) (lf 3227975) (lf 8781695104366632828964) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 7822284261949826400280) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376104027) (lf 9372081013107238862932) (lf 6376104027) (lf 6376104027)) (node (lf 958515) (lf 15972810840) (lf 958515) (lf 958515)))) (node (node (node (lf 1089541) (lf 68727732019293) (lf 999876089399083020) (lf 1089541)) (node (lf 10920724719606218145828) (lf 3473785) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 97926090784102505085681668) (lf 1008923970718318620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 70925010280529) (lf 1112519960179884058) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1220629) (lf 14167680481138641207360) (lf 5903651739295679725588) (lf 1220629)) (node (lf 35737416622121) (lf 878297596123529256) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 9371972902526925963304) (lf 1794243) (lf 1794243)) (node (lf 61029808365639) (lf 108861181181966) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 18143888236565) (lf 3195173) (lf 6936714450018637217824) (lf 18143888236565)) (node (lf 4362543145) (lf 1144021520621748288) (lf 4362543145) (lf 4362543145)) (node (lf 121510330671253) (lf 9371846808334429126708) (lf 121510330671253) (lf 121510330671253)) (node (lf 13429788191944845590572) (lf 107763951239216) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 53330676293661) (lf 3359063) (lf 8781695110963702595632) (lf 53330676293661)) (node (lf 1564735) (lf 963857187447488540) (lf 1564735) (lf 1564735)) (node (lf 14698569883) (lf 16577036300) (lf 14698569883) (lf 14698569883)) (node (lf 1859763) (lf 140753461313646) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4764917767) (lf 141304224768221) (lf 9445399576558056931342) (lf 4764917767)) (node (lf 1044936279962468516) (lf 3211649) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 56630687948871) (lf 9150341752166807830558) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 1112496872717058108) (lf 15772459235) (lf 15772459235))) (node (node (lf 954862087250813074) (lf 17249018081) (lf 6493992585651732906004) (lf 954862087250813074)) (node (lf 1466531) (lf 109955995164716) (lf 1466531) (lf 1466531)) (node (lf 13758931085) (lf 1135009369000722476) (lf 13758931085) (lf 13758931085)) (node (lf 57731273498697) (lf 9932767252) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 33537050976269) (lf 3473717) (lf 1062937480238071840) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 1135023667417153620) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 122609976631495) (lf 8486529196882861523002) (lf 122609976631495) (lf 122609976631495)) (node (lf 13503584176538449985582) (lf 127555966140476) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1335331) (lf 3211615) (lf 891820484265033796) (lf 1335331)) (node (lf 12819325087) (lf 1144006672784883740) (lf 12819325087) (lf 12819325087)) (node (lf 123709890978005) (lf 12617932860) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114389) (lf 666609716570521612) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13691363460) (lf 9445872513900345131196) (lf 8707601871202370748430) (lf 13691363460)) (node (lf 59927477723173) (lf 86865915133980) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 9298113863140357341214) (lf 57729796874311) (lf 57729796874311)) (node (lf 64328745918501) (lf 1112518863621029958) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 14429708439) (lf 3293453) (lf 81369766690836) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 1116999921649516590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966972615) (lf 1117009263874179116) (lf 14966972615) (lf 14966972615)) (node (lf 16712016103) (lf 120956614574106) (lf 16712016103) (lf 16712016103))) (node (node (lf 86441664369572614550798358) (lf 3309885) (lf 882795692287361060) (lf 86441664369572614550798358)) (node (lf 35738222026797) (lf 1144039662764933220) (lf 35738222026797) (lf 35738222026797)) (node (lf 66526426882073) (lf 9150548940839411433544) (lf 66526426882073) (lf 66526426882073)) (node (lf 16040960177) (lf 122059079008326) (lf 16040960177) (lf 16040960177))) (node (node (lf 88255274378863047984037892) (lf 3539301) (lf 1044943972181147718) (lf 88255274378863047984037892)) (node (lf 96718788228420168508112928) (lf 1026916379263352860) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 105785658228184424664186958) (lf 15570722920) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2039929) (lf 7231844329804901122060) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833403) (lf 8560136003903971360780) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 3342703) (lf 1062971565098647632) (lf 11342766243)) (node (lf 9445602263833815416992) (lf 963880277192015900) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690018385) (lf 1112511163147206668) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5436219425) (lf 70927023841377) (lf 990869989521752078) (lf 5436219425)) (node (lf 11745419407) (lf 107212987269150) (lf 11745419407) (lf 11745419407)) (node (lf 647179) (lf 8486367057400671240232) (lf 647179) (lf 647179)) (node (lf 134706081079461) (lf 122055186694156) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 85231410240267290920763402) (lf 3277083) (lf 8117414153830718210074) (lf 85231410240267290920763402)) (node (lf 1564839) (lf 1116999922454822970) (lf 1564839) (lf 1564839)) (node (lf 51132995625029) (lf 9298113871936450363438) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906726115) (lf 103365099356196) (lf 15906726115) (lf 15906726115))) (node (node (lf 8191210140627843072142) (lf 3195211) (lf 882802289357127728) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 8412616101106624823320) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6376087635) (lf 9298194964217533874272) (lf 6376087635) (lf 6376087635)) (node (lf 2056437) (lf 129757136912476) (lf 2056437) (lf 2056437)))) (node (node (node (lf 2483200005) (lf 70926889492573) (lf 990868890010189836) (lf 2483200005)) (node (lf 10920940896786848227366) (lf 3219847) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 112713432342661) (lf 1135030259721961500) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929471083827036192) (lf 135800424103968) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 46732801187861) (lf 141304359002305) (lf 7305604288900155785236) (lf 46732801187861)) (node (lf 3288703017) (lf 900827139132686376) (lf 3288703017) (lf 3288703017)) (node (lf 5436448837) (lf 900815587817930796) (lf 5436448837) (lf 5436448837)) (node (lf 131407277777123) (lf 122055320911886) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 15944730714125) (lf 3375401) (lf 8117414157129253093408) (lf 15944730714125)) (node (lf 8120639529) (lf 1008916280780783688) (lf 8120639529) (lf 8120639529)) (node (lf 990909030104334484) (lf 9372080995515052818484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13429788191944442740780) (lf 120958090969136) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 6510092321) (lf 3490135) (lf 8707746011679214305340) (lf 6510092321)) (node (lf 8523358271) (lf 1134993975837704220) (lf 8523358271) (lf 8523358271)) (node (lf 68725987057755) (lf 16577052686) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389599349) (lf 7305550241306580729868) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 13355835527) (lf 139105067049149) (lf 693632413846421518) (lf 13355835527)) (node (lf 12483674274) (lf 878294296514854936) (lf 12483674274) (lf 12483674274)) (node (lf 113812943986823) (lf 1008893184392396830) (lf 113812943986823) (lf 113812943986823)) (node (lf 8634112179769926238370) (lf 1112497972765573188) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 7231916391796985692180) (lf 1237015)) (node (lf 33538661720085) (lf 123158389325868) (lf 33538661720085) (lf 33538661720085)) (node (lf 1062970472097415308) (lf 1135012667535654956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 57731273269289) (lf 127553281785876) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 85835946946058649289785356) (lf 3408183) (lf 999887084515426336) (lf 85835946946058649289785356)) (node (lf 11585104751532957909018) (lf 1117010368419266646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108003719927611542) (lf 7896107289032050409536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16040943791) (lf 108864805060676) (lf 16040943791) (lf 16040943791))) (node (node (lf 15235063971) (lf 3318163) (lf 999906875724660804) (lf 15235063971)) (node (lf 17114325151) (lf 105557411594268) (lf 17114325151) (lf 17114325151)) (node (lf 139103322218709) (lf 13289021510) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 5903651734897633214476) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 3154370575) (lf 9445872510601273245884) (lf 8707655914397899292686) (lf 3154370575)) (node (lf 11068532865974057410572) (lf 13086588956) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 57730333745221) (lf 900812289283031080) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598382910851810972958756) (lf 1112518865097424988) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 48929945346069) (lf 3408145) (lf 1071938082557263892) (lf 48929945346069)) (node (lf 9002857884217955877012) (lf 878307492533633076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972559) (lf 1026943867054456876) (lf 14966972559) (lf 14966972559)) (node (lf 16712016101) (lf 130852219371546) (lf 16712016101) (lf 16712016101))) (node (node (lf 105014166282395) (lf 3440961) (lf 8781532974780047196196) (lf 105014166282395)) (node (lf 33539064504349) (lf 1135043458626453624) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526426865737) (lf 9298167929425630068808) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248919785) (lf 140750776959046) (lf 17248919785) (lf 17248919785))) (node (node (lf 125905424130211) (lf 3539303) (lf 8707854103567829532742) (lf 125905424130211)) (node (lf 106115691323553) (lf 864790088797028380) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862871) (lf 15973376110) (lf 140202833862871) (lf 140202833862871)) (node (lf 66527500640313) (lf 6493992581253686394892) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 155653) (lf 113643749955258445145505848) (lf 738667310608580620) (lf 155653)) (node (lf 125906229436549) (lf 3195245) (lf 8707908146763358076998) (lf 125906229436549)) (node (lf 141300197728433) (lf 1008908577555300380) (lf 141300197728433) (lf 141300197728433)) (node (lf 9371954918371161194702) (lf 806229005090111500) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 113261375897743) (lf 115457138711704186634616894) (lf 8560136005003482988558) (lf 113261375897743)) (node (lf 11142112670088899641358) (lf 109964249595932) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 127556839325892) (lf 8412499016312405999656) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108474425509) (lf 81373255860236) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10330573028833030774806) (lf 3326229) (lf 8707854076080038838292) (lf 10330573028833030774806)) (node (lf 516119) (lf 1026927929504596020) (lf 516119) (lf 516119)) (node (lf 12396644407632502292552) (lf 1117018059967332396) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16712016041) (lf 107762877497376) (lf 16712016041) (lf 16712016041))) (node (node (lf 122606352326799) (lf 3195205) (lf 990882084149657636) (lf 122606352326799)) (node (lf 35738221977645) (lf 900803493189877784) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526963769369) (lf 9150620998433449492552) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153052362330144944) (lf 15838576720) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1204359) (lf 17114816747) (lf 891789697402585100) (lf 1204359)) (node (lf 15503515811) (lf 3506547) (lf 999920069864292440) (lf 15503515811)) (node (lf 1614019) (lf 1135017065582231580) (lf 1614019) (lf 1614019)) (node (lf 70925010329633) (lf 1153057303823384590) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1812127763) (lf 70926889590881) (lf 990869989521817614) (lf 1812127763)) (node (lf 131403384938639) (lf 900827138461597726) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695949) (lf 9371846801737359360040) (lf 1695949) (lf 1695949)) (node (lf 8707908163813707907236) (lf 81373390077966) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 102815008776339) (lf 3359007) (lf 990876586591518746) (lf 102815008776339)) (node (lf 2023575) (lf 963877535526600768) (lf 2023575) (lf 2023575)) (node (lf 64327672045637) (lf 9297996781644673400884) (lf 64327672045637) (lf 64327672045637)) (node (lf 1958123) (lf 120957285662756) (lf 1958123) (lf 1958123))) (node (node (lf 35736342749213) (lf 3178833) (lf 891809489148756016) (lf 35736342749213)) (node (lf 139100906021045) (lf 8265105198911463276568) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967087323) (lf 9298194966416557129828) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 130856782774366) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221601413) (lf 68726792364093) (lf 8707863078881247084556) (lf 13221601413)) (node (lf 101716705222821) (lf 3506557) (lf 101716705222821) (lf 101716705222821)) (node (lf 7822338331541218279556) (lf 1117019159478976540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474209) (lf 891802890870874148) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 99516071190675) (lf 141304358772929) (lf 6051252713483388846100) (lf 99516071190675)) (node (lf 12953460911) (lf 1035935127954047016) (lf 12953460911) (lf 12953460911)) (node (lf 7315497029) (lf 1144013269854748716) (lf 7315497029) (lf 7315497029)) (node (lf 9076870068535266394310) (lf 84672327663636) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 51131384569883) (lf 3359023) (lf 8707745996286051516448) (lf 51131384569883)) (node (lf 16711622837) (lf 1144024269602144328) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 8412670162993851039802) (lf 1761367) (lf 1761367)) (node (lf 139104127590605) (lf 140749300564016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 123708011454617) (lf 3178845) (lf 8191246184813662093372) (lf 123708011454617)) (node (lf 8523341871) (lf 900812289282998300) (lf 8523341871) (lf 8523341871)) (node (lf 68725718556701) (lf 12013797408) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566549) (lf 5682263784414951669772) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 122891) (lf 141304224653501) (lf 8117288046444081840142) (lf 122891)) (node (lf 33538393350181) (lf 954870333587488792) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 7896044219945569435678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531981545509) (lf 1044942877702815812) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10268893331) (lf 3514795) (lf 8117414150532183326740) (lf 10268893331)) (node (lf 103916265447589) (lf 139651063988268) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465167) (lf 1026930672914726956) (lf 5436465167) (lf 5436465167)) (node (lf 13282196222757368004680) (lf 90170288537626) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 18144022454287) (lf 3359035) (lf 7231916400593078714404) (lf 18144022454287)) (node (lf 16845873339) (lf 1117015865977405536) (lf 16845873339) (lf 16845873339)) (node (lf 66526426882133) (lf 9371846814931498893376) (lf 66526426882133) (lf 66526426882133)) (node (lf 131407411994799) (lf 127556503011396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 55528894275619) (lf 3514795) (lf 1153029265337024580) (lf 55528894275619)) (node (lf 70922862567457) (lf 126450682658844) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135028616763703500) (lf 2023504) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 1040503) (lf 693631313797922828) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 155655) (lf 1153058410315284664) (lf 792710505600253964) (lf 155655)) (node (lf 8412526037914533249156) (lf 3342701) (lf 122052099637328) (lf 8412526037914533249156)) (node (lf 141300197695649) (lf 1135009369000722460) (lf 141300197695649) (lf 141300197695649)) (node (lf 9371954918370892693662) (lf 1112479277309526028) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5435940877) (lf 9445881521099734106334) (lf 8707745986390446866446) (lf 5435940877)) (node (lf 11879702695) (lf 123158389325852) (lf 11879702695) (lf 11879702695)) (node (lf 647245) (lf 9150395800859894513704) (lf 647245) (lf 647245)) (node (lf 134706081112293) (lf 96766418878476) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 87971199107220) (lf 3424537) (lf 8117288053041151606810) (lf 87971199107220)) (node (lf 1564857) (lf 1144021519816441908) (lf 1564857) (lf 1564857)) (node (lf 14295916691) (lf 1135043453861691436) (lf 14295916691) (lf 14295916691)) (node (lf 1925227) (lf 120957017227296) (lf 1925227) (lf 1925227))) (node (node (lf 122606218076303) (lf 3342661) (lf 1071946878650286116) (lf 122606218076303)) (node (lf 68723839311917) (lf 7379454317788934766616) (lf 68723839311917) (lf 68723839311917)) (node (lf 103972048137830297584074776) (lf 8412724220483030745172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140753327947952) (lf 14898937944) (lf 140753327947952) (lf 140753327947952)))) (node (node (node (lf 1597587) (lf 9372081034554964132026) (lf 8781541968785162420236) (lf 1597587)) (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1117009263874179100) (lf 1613893) (lf 1613893)) (node (lf 70925010313297) (lf 135800021450778) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 10403111059) (lf 14167680482238421467232) (lf 9445723835731228196878) (lf 10403111059)) (node (lf 26941189365801) (lf 1135014319085289502) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695939) (lf 8486529186987256873000) (lf 1695939) (lf 1695939)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455))) (node (node (lf 119859250970779) (lf 3211553) (lf 999883785980543002) (lf 119859250970779)) (node (lf 3825639465) (lf 1035935129564659776) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785941) (lf 8265042163909842763828) (lf 121510330785941) (lf 121510330785941)) (node (lf 68726792478821) (lf 130852890460196) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 35736342732825) (lf 3293521) (lf 990888681219489840) (lf 35736342732825)) (node (lf 138551351550138) (lf 86864371630108) (lf 138551351550138) (lf 138551351550138)) (node (lf 14967070931) (lf 9395658764) (lf 14967070931) (lf 14967070931)) (node (lf 2056403) (lf 140753058660456) (lf 2056403) (lf 2056403)))) (node (node (node (lf 882795696851353733) (lf 114852565098911132447113276) (lf 7231790287708884205582) (lf 882795696851353733)) (node (lf 828759099802173604) (lf 3408255) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 1144052852273938460) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 135801497845808) (lf 6913040483) (lf 6913040483))) (node (node (lf 117110136283269) (lf 17249050849) (lf 8117288049742616723476) (lf 117110136283269)) (node (lf 483379) (lf 107214061027372) (lf 483379) (lf 483379)) (node (lf 7315496973) (lf 1008908577555300396) (lf 7315496973) (lf 7315496973)) (node (lf 9076870067985174806694) (lf 103364025614356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 33537319477261) (lf 3375413) (lf 990879885126402080) (lf 33537319477261)) (node (lf 12416524441) (lf 1026937276360065108) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 9371900854828492554298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438291503) (lf 12617187388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 123158188531870) (lf 3293533) (lf 990895278289256508) (lf 123158188531870)) (node (lf 12953575583) (lf 1035920280117379100) (lf 12953575583) (lf 12953575583)) (node (lf 105181121531399715726917660) (lf 16577232932) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 7852433461) (lf 6936642381429482881036) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 81000834017453136196747268) (lf 139104664395965) (lf 738668409583337486) (lf 81000834017453136196747268)) (node (lf 59927477755949) (lf 1116999920173121560) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933166964805) (lf 8265006123018195828766) (lf 48933166964805) (lf 48933166964805)) (node (lf 64328477483045) (lf 990900781685899334) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 10671546515) (lf 3195149) (lf 891794095449096212) (lf 10671546515)) (node (lf 134702859460773) (lf 963877534318641198) (lf 134702859460773) (lf 134702859460773)) (node (lf 7449862223) (lf 1144024264971190316) (lf 7449862223) (lf 7449862223)) (node (lf 15638257893) (lf 108861986488346) (lf 15638257893) (lf 15638257893))) (node (node (lf 52228882915351) (lf 3522875) (lf 7231970443788607258660) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 1035953271707844708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348761) (lf 8412670170690432434248) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372022478413690945710) (lf 13288210502) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 55528894341157) (lf 3391845) (lf 1062958370958999622) (lf 55528894341157)) (node (lf 96718788228421268288241696) (lf 837765192095219740) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089207) (lf 8559982881516640485388) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 286739) (lf 8523849851) (lf 7305757406889440149516) (lf 286739)) (node (lf 3154452519) (lf 3260783) (lf 999920069864292432) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 1035933474257109020) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690051153) (lf 98415686582284) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 3288604685) (lf 9408965512754617893054) (lf 8191246159524894654478) (lf 3288604685)) (node (lf 97318524477583) (lf 138551552344092) (lf 97318524477583) (lf 97318524477583)) (node (lf 647235) (lf 9150422822457658785832) (lf 647235) (lf 647235)) (node (lf 134705812644005) (lf 9395896332) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 101165808427156) (lf 3162395) (lf 738675006653104154) (lf 101165808427156)) (node (lf 1564851) (lf 963877535123947578) (lf 1564851) (lf 1564851)) (node (lf 1744981) (lf 8412616113201252728878) (lf 1744981) (lf 1744981)) (node (lf 7449960547) (lf 130852622024736) (lf 7449960547) (lf 7449960547))) (node (node (lf 8191075032088930599054) (lf 3260743) (lf 7231970450385677025328) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 7822320290746845429784) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869907) (lf 9150593984532266614870) (lf 6241869907) (lf 6241869907)) (node (lf 679987) (lf 17180917848) (lf 679987) (lf 679987)))) (node (node (node (lf 1409392645) (lf 68727731888189) (lf 1044912086343876620) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 97926681079912863791333380) (lf 1144031961552699420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1112485875721568288) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 29139004497941) (lf 141304359002361) (lf 6493947549655459119124) (lf 29139004497941)) (node (lf 3288719401) (lf 878300894658461736) (lf 3288719401) (lf 3288719401)) (node (lf 1925315) (lf 9150620980841263448104) (lf 1925315) (lf 1925315)) (node (lf 108203214782563847118798886) (lf 9530114062) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 18143888236557) (lf 3227941) (lf 792721500716531744) (lf 18143888236557)) (node (lf 4362543129) (lf 954873085252239432) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206549) (lf 9298167918430513791028) (lf 134705007206549) (lf 134705007206549)) (node (lf 13429720636300764741676) (lf 108863462883376) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 4362346521) (lf 3408215) (lf 7305793462074738245692) (lf 4362346521)) (node (lf 4362592315) (lf 1008893184392282140) (lf 4362592315) (lf 4362592315)) (node (lf 16846119067) (lf 9529876494) (lf 16846119067) (lf 16846119067)) (node (lf 1728691) (lf 5682236762817187397644) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4765048839) (lf 141304224768189) (lf 6936669404126758780942) (lf 4765048839)) (node (lf 1044936280432255142) (lf 3277185) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 98531217821735768226848834) (lf 900806791724892190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369789603) (lf 1112497972228702268) (lf 15369789603) (lf 15369789603))) (node (node (lf 7822230218758660702340) (lf 17249018049) (lf 7231862348601457147924) (lf 7822230218758660702340)) (node (lf 1466515) (lf 109964249595948) (lf 1466515) (lf 1466515)) (node (lf 15906611405) (lf 900825483422728236) (lf 15906611405) (lf 15906611405)) (node (lf 57731273498665) (lf 9932832788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 51129237020685) (lf 3506485) (lf 1071944679627030560) (lf 51129237020685)) (node (lf 1531963) (lf 1144030866671910996) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9150611983537613340730) (lf 122609976533143) (lf 122609976533143)) (node (lf 13503584176538181550126) (lf 129754989428796) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2617548835) (lf 3244383) (lf 9445624786226239815748) (lf 2617548835)) (node (lf 17114325179) (lf 95660598984732) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218715) (lf 16577429564) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 8117234002149041668108) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1671309) (lf 9445872513900345000124) (lf 7231916388498450808846) (lf 1671309)) (node (lf 59926403915789) (lf 107212987154460) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 9298167906335885885470) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162274341) (lf 129754385449040) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14429642887) (lf 3326221) (lf 990873288056635412) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 1135014320159031342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040714439) (lf 1135023662652096556) (lf 16040714439) (lf 16040714439)) (node (lf 15638257865) (lf 122056126218266) (lf 15638257865) (lf 15638257865))) (node (node (lf 86441664369572614550765582) (lf 3350935) (lf 8117450188125295378468) (lf 86441664369572614550765582)) (node (lf 35738222026781) (lf 1117019164512288870) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332287332425) (lf 9371909869724328706120) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248936169) (lf 127556637229126) (lf 17248936169) (lf 17248936169))) (node (node (lf 88255274414894044026257412) (lf 3359079) (lf 1071965570348023878) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 1116988373152940060) (lf 106115691421873) (lf 106115691421873)) (node (lf 105784551419033653416149022) (lf 16577790056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926621122649) (lf 720652911562194956) (lf 70926621122649) (lf 70926621122649))))) (node (node (node (node (lf 1106053) (lf 17114833147) (lf 882782498147827724) (lf 1106053)) (node (lf 11745435815) (lf 3482023) (lf 1071978764487606352) (lf 11745435815)) (node (lf 565315) (lf 1008916274136809500) (lf 565315) (lf 565315)) (node (lf 70925010329689) (lf 1112518859728715788) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 1225005489071439884) (lf 70927023841345) (lf 999877188910710798) (lf 1225005489071439884)) (node (lf 16040452263) (lf 878297595452440606) (lf 16040452263) (lf 16040452263)) (node (lf 745539) (lf 7896107275837910876200) (lf 745539) (lf 745539)) (node (lf 130307497435301) (lf 127552744914956) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 85232590831888008332066826) (lf 3293467) (lf 8560136011600552755226) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 1135014320964337722) (lf 1564823) (lf 1564823)) (node (lf 51133264076869) (lf 9298167915131978907694) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603))) (node (node (lf 8191210140077751713934) (lf 3244363) (lf 882802289893998640) (lf 8191210140077751713934)) (node (lf 95509714816837451367415836) (lf 8486403077401597247512) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8255168603) (lf 9298276029010826690656) (lf 8255168603) (lf 8255168603)) (node (lf 2007267) (lf 130856648556636) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4630683653) (lf 70926889492541) (lf 999876089399148556) (lf 4630683653)) (node (lf 10920940896786848227364) (lf 3375485) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125908377215173) (lf 1144037459110920220) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194929469984315408416) (lf 135800424169504) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 83417800140907063963435012) (lf 17249067257) (lf 693635711844433940) (lf 83417800140907063963435012)) (node (lf 4362477613) (lf 954870334661230632) (lf 4362477613) (lf 4362477613)) (node (lf 6241787981) (lf 837768490630152236) (lf 6241787981) (lf 6241787981)) (node (lf 128108608643271) (lf 127552879132686) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 33537051025429) (lf 3408169) (lf 8560136014899087638560) (lf 33537051025429)) (node (lf 8120639513) (lf 1026930679290298440) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269653364884) (lf 8265006138411358617658) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980484331) (lf 122057602613296) (lf 16980484331) (lf 16980484331))) (node (node (lf 87046201075363972919820312) (lf 3211609) (lf 8781532987974186729532) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 1144001175226662940) (lf 4228341807) (lf 4228341807)) (node (lf 51133398294557) (lf 12013699092) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121131109) (lf 639588118269378572) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13355901063) (lf 141304224719085) (lf 8117261024846317568014) (lf 13355901063)) (node (lf 15704899746) (lf 878300893584719896) (lf 15704899746) (lf 15704899746)) (node (lf 118210990497927) (lf 1116979577059901470) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 135802840023108) (lf 1876069) (lf 1876069))) (node (node (lf 2080579607) (lf 3162371) (lf 792714903646765076) (lf 2080579607)) (node (lf 64324987297813) (lf 125357412614188) (lf 64324987297813) (lf 64324987297813)) (node (lf 1695823) (lf 1144019866924613676) (lf 1695823) (lf 1695823)) (node (lf 66527500738633) (lf 129752305074196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85837127663781805736280084) (lf 3424567) (lf 8191345248612301635616) (lf 85837127663781805736280084)) (node (lf 12819341499) (lf 1135024766928781398) (lf 12819341499) (lf 12819341499)) (node (lf 1108007568553853078) (lf 8265042170506912530496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114718439) (lf 13153992772) (lf 17114718439) (lf 17114718439))) (node (node (lf 1368227) (lf 3342687) (lf 1044942872669454404) (lf 1368227)) (node (lf 1581121) (lf 109955994976284) (lf 1581121) (lf 1581121)) (node (lf 9298167940976811344076) (lf 16577511494) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547861) (lf 6493947545257412608012) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 81605370723245044522893318) (lf 2089087) (lf 7231970431693979353102) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 107214061027356) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 1008898681950535720) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678058756990325784612) (lf 1112519964743286878) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 48930482233365) (lf 3178773) (lf 1153002877057892372) (lf 48930482233365)) (node (lf 516153) (lf 900827139937992756) (lf 516153) (lf 516153)) (node (lf 16040714383) (lf 1117015860944044076) (lf 16040714383) (lf 16040714383)) (node (lf 15638241481) (lf 140747824168986) (lf 15638241481) (lf 15638241481))) (node (node (lf 122606352326811) (lf 3473729) (lf 891802891542118436) (lf 122606352326811)) (node (lf 68723570860085) (lf 1144050657881211000) (lf 68723570860085) (lf 68723570860085)) (node (lf 48933972287513) (lf 9371954905720602493000) (lf 48933972287513) (lf 48933972287513)) (node (lf 15906709681) (lf 720976) (lf 15906709681) (lf 15906709681))) (node (node (lf 125906229436579) (lf 3178857) (lf 8781641079862801956934) (lf 125906229436579)) (node (lf 141300197744817) (lf 1144013269854748700) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162911) (lf 16577839214) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950943320) (lf 6936714439023520940044) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))))) (node (node (node (node (node (lf 286725) (lf 141303956185273) (lf 8117306059743079727116) (lf 286725)) (node (lf 810740302977712260) (lf 3244397) (lf 8781713137456840015942) (lf 810740302977712260)) (node (lf 141300197728417) (lf 1026922976333217820) (lf 141300197728417) (lf 141300197728417)) (node (lf 8265145767599913156766) (lf 1112473779751305228) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927837191354310790) (lf 141304358887647) (lf 882783597659455502) (lf 927837191354310790)) (node (lf 11142328850567662002214) (lf 116561319460892) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 127556839325892) (lf 7379508369780556333096) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497681093) (lf 84671790792716) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 88520954929301) (lf 3293463) (lf 6936696432321592819738) (lf 88520954929301)) (node (lf 319511) (lf 1035935128759353396) (lf 319511) (lf 319511)) (node (lf 5839167571) (lf 1135032458745249836) (lf 5839167571) (lf 5839167571)) (node (lf 15638012073) (lf 108862389141536) (lf 15638012073) (lf 15638012073))) (node (node (lf 122608365609119) (lf 3227973) (lf 999889283538616356) (lf 122608365609119)) (node (lf 35738221977629) (lf 954846689523630104) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526426767385) (lf 9371981927318366765128) (lf 66526426767385) (lf 66526426767385)) (node (lf 130857723297968) (lf 15972810832) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 1335431) (lf 17114816731) (lf 8117459182130410602508) (lf 1335431)) (node (lf 11745419399) (lf 3539315) (lf 1153042459476590680) (lf 11745419399)) (node (lf 1630403) (lf 1144024264971190300) (lf 1630403) (lf 1630403)) (node (lf 53332555800657) (lf 882803943187972116) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10134659219) (lf 70926889590849) (lf 999877188910776334) (lf 10134659219)) (node (lf 131404458745999) (lf 954870333990141982) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679555) (lf 8265096200508301541416) (lf 1679555) (lf 1679555)) (node (lf 9003056068993060733092) (lf 84671925010446) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 120409073901723) (lf 3440927) (lf 1071941381092147226) (lf 120409073901723)) (node (lf 9076653869361316282518) (lf 1008911876090257472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51132995510293) (lf 7822284277342989189172) (lf 51132995510293) (lf 51132995510293)) (node (lf 1925347) (lf 122056797306916) (lf 1925347) (lf 1925347))) (node (node (lf 35736342749209) (lf 3211601) (lf 999895880608383024) (lf 35736342749209)) (node (lf 139101174472885) (lf 9150548914451132366872) (lf 139101174472885) (lf 139101174472885)) (node (lf 14832853203) (lf 9371981942711529554020) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 140752387571806) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11074183301) (lf 114852675792889672658419772) (lf 5682263785514463297550) (lf 11074183301)) (node (lf 128104984289445) (lf 3539325) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 1135033558256893980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668572) (lf 891811143516471332) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 117110136283283) (lf 17249050873) (lf 6936696429023057936404) (lf 117110136283283)) (node (lf 12953460905) (lf 1116999921246863400) (lf 12953460905) (lf 12953460905)) (node (lf 5167947789) (lf 864793387331960876) (lf 5167947789) (lf 5167947789)) (node (lf 9076870068535266394278) (lf 87970862596116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 18143888187405) (lf 3408175) (lf 891800693055733792) (lf 18143888187405)) (node (lf 12953526441) (lf 963886874261880899) (lf 12953526441) (lf 12953526441)) (node (lf 52232775721043) (lf 8486457139288823463994) (lf 52232775721043) (lf 52232775721043)) (node (lf 1135037413930598604) (lf 107764756545596) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 105563922088088) (lf 3195229) (lf 8707755018878469062716) (lf 105563922088088)) (node (lf 8523341855) (lf 954855485616750620) (lf 8523341855) (lf 8523341855)) (node (lf 105181121531399715726983244) (lf 10738393120) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389566517) (lf 5903624713299868942348) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 221195) (lf 141304224522429) (lf 6493992582353198022670) (lf 221195)) (node (lf 26941055082509) (lf 963877532842246168) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 8264979101420431556638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 64328745951333) (lf 1112516664463523908) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 10671562903) (lf 3547567) (lf 882786896194338836) (lf 10671562903)) (node (lf 103916265447573) (lf 878307492130979886) (lf 103916265447573) (lf 103916265447573)) (node (lf 6375989319) (lf 1035937872303685676) (lf 6375989319) (lf 6375989319)) (node (lf 13282128667113555558440) (lf 96767358402586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 34636831121435) (lf 3391803) (lf 792723699739787300) (lf 34636831121435)) (node (lf 138001394393243) (lf 1135030264486920288) (lf 138001394393243) (lf 138001394393243)) (node (lf 48934106603545) (lf 9150593972437638709312) (lf 48934106603545) (lf 48934106603545)) (node (lf 140203773485231) (lf 129755526299716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29140078370853) (lf 3539297) (lf 8707854102468317904964) (lf 29140078370853)) (node (lf 70922862469153) (lf 136347495268380) (lf 70922862469153) (lf 70922862469153)) (node (lf 1135030266232471756) (lf 1466456) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 974951) (lf 693631314334793740) (lf 974951) (lf 974951))))) (node (node (node (node (lf 286727) (lf 1121531563521933496) (lf 8560081960708442816524) (lf 286727)) (node (lf 1026919682161262724) (lf 3162479) (lf 129749620555856) (lf 1026919682161262724)) (node (lf 141300197630113) (lf 1144016568389681180) (lf 141300197630113) (lf 141300197630113)) (node (lf 9371950412022486253726) (lf 1112485874379390988) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3288604687) (lf 9445881521099734106302) (lf 891790796914212878) (lf 3288604687)) (node (lf 12819243183) (lf 125357412614172) (lf 12819243183) (lf 12819243183)) (node (lf 630851) (lf 7822257249148155150376) (lf 630851) (lf 630851)) (node (lf 130307766132933) (lf 103363488743436) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 828750302635278484) (lf 3473689) (lf 8560009910810986151962) (lf 828750302635278484)) (node (lf 1515687) (lf 878307492936286266) (lf 1515687) (lf 1515687)) (node (lf 14698602707) (lf 1144050653250650156) (lf 14698602707) (lf 14698602707)) (node (lf 7449976939) (lf 122056528871456) (lf 7449976939) (lf 7449976939))) (node (node (lf 122606218043535) (lf 3162439) (lf 1062939679261392932) (lf 122606218043535)) (node (lf 68723839311901) (lf 7084360455804573614104) (lf 68723839311901) (lf 68723839311901)) (node (lf 103972048137830297449857048) (lf 9298167936022699835476) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1007733) (lf 15570108504) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1597603) (lf 2072701) (lf 9445624755439914237964) (lf 1597603)) (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 1135023662652096540) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555735073) (lf 1112510064575086618) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14161240211) (lf 14167680482238421270592) (lf 8781650056275731136526) (lf 14161240211)) (node (lf 35737416622125) (lf 1144021518340046878) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794255) (lf 9150611973642008690728) (lf 1794255) (lf 1794255)) (node (lf 61029942616163) (lf 103363622961166) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 119859250946194) (lf 3277089) (lf 8191345245313766752282) (lf 119859250946194)) (node (lf 3825639449) (lf 1116999922857476160) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 8412616116499787612212) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792429613) (lf 140748495257636) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 4362346525) (lf 3342673) (lf 1062946276331159600) (lf 4362346525)) (node (lf 138551150198964) (lf 837756396002066460) (lf 138551150198964) (lf 138551150198964)) (node (lf 16846151899) (lf 12013633548) (lf 16846151899) (lf 16846151899)) (node (lf 2056371) (lf 130857722298476) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 114852675792886373586534460) (lf 666610815545278478) (lf 1105927)) (node (lf 8560118009301034123428) (lf 3441023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 56630151028807) (lf 6862945487022662680606) (lf 56630151028807) (lf 56630151028807)) (node (lf 106993846205060452603936802) (lf 1112510066051481648) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 810731505810817156) (lf 17249050817) (lf 8560009907512451268628) (lf 810731505810817156)) (node (lf 1482931) (lf 107214463729708) (lf 1482931) (lf 1482931)) (node (lf 14832738501) (lf 1026922976333217836) (lf 14832738501) (lf 14832738501)) (node (lf 1908841) (lf 107762072190996) (lf 1908841) (lf 1908841))) (node (node (lf 51129505521677) (lf 3391797) (lf 999887084515360800) (lf 51129505521677)) (node (lf 16711622825) (lf 1035944475614822484) (lf 16711622825) (lf 16711622825)) (node (lf 103367511405016791359471638) (lf 9371909862027747311674) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13503584176538450182222) (lf 120958896275516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1008911880453079192) (lf 3342685) (lf 8781695117560772362300) (lf 1008911880453079192)) (node (lf 17114341567) (lf 1116985074618007580) (lf 17114341567) (lf 17114341567)) (node (lf 105181121517887267174711324) (lf 12013928496) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980582645) (lf 7231790286609372577804) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1155204) (lf 139104127525053) (lf 738668410120208398) (lf 1155204)) (node (lf 59926672416781) (lf 1135014318682636312) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 9371846796239801221150) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139018789) (lf 1112510067527876678) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14429642899) (lf 3244301) (lf 8117459186528457113620) (lf 14429642899)) (node (lf 134702859460757) (lf 1008913530592428078) (lf 134702859460757) (lf 134702859460757)) (node (lf 6375989263) (lf 1008922871206674476) (lf 6375989263) (lf 6375989263)) (node (lf 128108608659657) (lf 10335420442) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 52228882915343) (lf 3178813) (lf 7305757420083579682852) (lf 52228882915343)) (node (lf 1548349) (lf 1117018065000661092) (lf 1548349) (lf 1548349)) (node (lf 66526426882121) (lf 9371900862525073948744) (lf 66526426882121) (lf 66526426882121)) (node (lf 16040960233) (lf 13288276038) (lf 16040960233) (lf 16040960233))) (node (node (lf 88253503491431971867082756) (lf 3424613) (lf 1071965570347958342) (lf 88253503491431971867082756)) (node (lf 96718788228421268288176160) (lf 954858784151683100) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 69825498701855) (lf 14899142750) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023655) (lf 6493974566855176880140) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548883) (lf 8389615707) (lf 846753701665669132) (lf 548883)) (node (lf 6912548903) (lf 3285391) (lf 1071977664975962192) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 1116998268757737500) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70925010329693) (lf 135799081926668) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 5436088333) (lf 2105473) (lf 8707754993589701623822) (lf 5436088333)) (node (lf 105015240155279) (lf 139651063988252) (lf 105015240155279) (lf 105015240155279)) (node (lf 745551) (lf 9297996775047603634216) (lf 745551) (lf 745551)) (node (lf 128108474179749) (lf 9395961868) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1269787) (lf 3195163) (lf 8117360110635189665818) (lf 1269787)) (node (lf 1466535) (lf 1008913531397734458) (lf 1466535) (lf 1466535)) (node (lf 51133264076883) (lf 9371846805035894243374) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255299691) (lf 140748226822176) (lf 8255299691) (lf 8255299691))) (node (node (lf 8191210140627843104918) (lf 3293511) (lf 8707709976285125509168) (lf 8191210140627843104918)) (node (lf 68723570745373) (lf 7896107267041817853976) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255152219) (lf 9298167937122211463254) (lf 8255152219) (lf 8255152219)) (node (lf 111830139851395718072385586) (lf 122060555403356) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 2483134469) (lf 70926889558125) (lf 1062926485121794060) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 3539321) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 97926681115943859833552900) (lf 1026943867054456860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 70925010280481) (lf 1112492472791433248) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 46731190542357) (lf 17249067261) (lf 6936669407425293664276) (lf 46731190542357)) (node (lf 4362477615) (lf 878304193193394216) (lf 4362477615) (lf 4362477615)) (node (lf 1925339) (lf 9298194933431208296488) (lf 1925339) (lf 1925339)) (node (lf 108203214755541699262988326) (lf 9530179598) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 33537319477275) (lf 3309861) (lf 8117360113933724549152) (lf 33537319477275)) (node (lf 8120705081) (lf 963880284506996808) (lf 8120705081) (lf 8120705081)) (node (lf 134704470204565) (lf 9298185932829023305780) (lf 134704470204565) (lf 134704470204565)) (node (lf 13429788191944845393964) (lf 11811815472) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 6509830169) (lf 3424599) (lf 8117450201319434911804) (lf 6509830169)) (node (lf 4362592303) (lf 1026907583170199580) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675162) (lf 12013649934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9224480056518695862450) (lf 6936615359831718608908) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 10134610055) (lf 139105067180253) (lf 7231817309306648477710) (lf 10134610055)) (node (lf 1044936280432255140) (lf 3309953) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 98530627489893313900199942) (lf 954849988058644510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 1112510066856788028) (lf 15772475619) (lf 15772475619))) (node (node (lf 954862087049461892) (lf 141303956119745) (lf 738671708118220820) (lf 954862087049461892)) (node (lf 1482805) (lf 116561319460908) (lf 1482805) (lf 1482805)) (node (lf 14832738445) (lf 1026926274868150316) (lf 14832738445) (lf 14832738445)) (node (lf 66527500755017) (lf 120956211920916) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 51131384569877) (lf 3522869) (lf 1153009474127659040) (lf 51131384569877)) (node (lf 11585104751533025091634) (lf 1008923977362178134) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1108007568553951430) (lf 9298194943326812946490) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16040943847) (lf 130854501072956) (lf 16040943847) (lf 16040943847))) (node (node (lf 11208532131) (lf 3277151) (lf 107758045757508) (lf 11208532131)) (node (lf 12819226783) (lf 98959536521244) (lf 12819226783) (lf 12819226783)) (node (lf 139103053766869) (lf 13154803780) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549861) (lf 8559955859918876213260) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13691363460) (lf 9445872513899808129212) (lf 792711605111881742) (lf 13691363460)) (node (lf 59927477723149) (lf 107213658325020) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933703852101) (lf 9298275992726942973982) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304280644) (lf 135805658841168) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7895918115861830975622) (lf 3162383) (lf 999880487445594132) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 1144021519413788718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13893165199) (lf 1008923970718318636) (lf 13893165199) (lf 13893165199)) (node (lf 15638257833) (lf 127553684439066) (lf 15638257833) (lf 15638257833))) (node (node (lf 88521357615255) (lf 3375425) (lf 8191237164420267802660) (lf 88521357615255)) (node (lf 68723839311931) (lf 1135033563021803622) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526963769429) (lf 8412724213885960978504) (lf 66526963769429) (lf 66526963769429)) (node (lf 16040927409) (lf 129755660517446) (lf 16040927409) (lf 16040927409))) (node (node (lf 88255274414894044227608580) (lf 3408231) (lf 1153030364848652358) (lf 88255274414894044227608580)) (node (lf 106115691421857) (lf 1135002771930857500) (lf 106115691421857) (lf 106115691421857)) (node (lf 105785658228184424664121374) (lf 15839158380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 66528306077785) (lf 8117288045344570212364) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1204357) (lf 16980599019) (lf 8117450174931155845132) (lf 1204357)) (node (lf 11342766215) (lf 3359091) (lf 1153043558988234832) (lf 11342766215)) (node (lf 581699) (lf 1026930672914726940) (lf 581699) (lf 581699)) (node (lf 53332690018337) (lf 1112485874513608718) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1204243) (lf 70927023808609) (lf 1062927584633421838) (lf 1204243)) (node (lf 12819226767) (lf 878300893987373086) (lf 12819226767) (lf 12819226767)) (node (lf 876611) (lf 8412616109902717845544) (lf 876611) (lf 876611)) (node (lf 134705543946405) (lf 129751768203276) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 85232590957989897477251082) (lf 3326235) (lf 882790194729222170) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 1144021520219095098) (lf 2023615) (lf 2023615)) (node (lf 64327672078421) (lf 9150611976940543574062) (lf 64327672078421) (lf 64327672078421)) (node (lf 1941739) (lf 108862657576996) (lf 1941739) (lf 1941739))) (node (node (lf 1318945) (lf 3260747) (lf 8117450194722365145136) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 9150485864056349065240) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376087579) (lf 9372063005305799114848) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 140752253354076) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630814725) (lf 70926889361469) (lf 8191345237617185357836) (lf 4630814725)) (node (lf 97318121824421) (lf 3391869) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 1035953265466703900) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490653) (lf 1112510064977739808) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 83418980732527781374738436) (lf 141304358969537) (lf 693635712381304852) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 963877533915988008) (lf 4362477609) (lf 4362477609)) (node (lf 7315529805) (lf 864790088797028396) (lf 7315529805) (lf 7315529805)) (node (lf 131407277777095) (lf 129751902421006) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 51129237069845) (lf 3457321) (lf 882793493264105504) (lf 51129237069845)) (node (lf 12953526453) (lf 1035937878545055816) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 9298023806540972556346) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104127639781) (lf 127555160834096) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 106113677910169) (lf 3227993) (lf 9445615774628938547260) (lf 106113677910169)) (node (lf 4228341791) (lf 92361929850908) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057749) (lf 12013748250) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131093) (lf 8117206980551277395980) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13356032135) (lf 141304224719069) (lf 9445426598155821203470) (lf 13356032135)) (node (lf 15704998062) (lf 878304192119652376) (lf 15704998062) (lf 15704998062)) (node (lf 127007083520135) (lf 1134993975837818910) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731139264581) (lf 107764152729668) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5838675991) (lf 3195139) (lf 792714904183635988) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 126456924258348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465223) (lf 954873077803057196) (lf 5436465223) (lf 5436465223)) (node (lf 66527500738601) (lf 130851816718356) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85837127663781805736280076) (lf 3473719) (lf 8560280130087163756576) (lf 85837127663781805736280076)) (node (lf 105016045559963) (lf 1144031966183538774) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 8412616123096857378880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16040911023) (lf 13154058308) (lf 16040911023) (lf 16040911023))) (node (node (lf 1859747) (lf 3375457) (lf 1062957271447371844) (lf 1859747)) (node (lf 70922862583841) (lf 116553870049308) (lf 70922862583841) (lf 70922862583841)) (node (lf 1008927827197329612) (lf 655411) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16443547829) (lf 6936669403027247153164) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 95668115988614) (lf 70927023726687) (lf 7305757407988951777294) (lf 95668115988614)) (node (lf 26941189316623) (lf 107214463729692) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 1026913080728453160) (lf 128106595147973) (lf 128106595147973)) (node (lf 107598678076773038304034852) (lf 1071984266676387944) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 48932092846101) (lf 3195157) (lf 990873288056700948) (lf 48932092846101)) (node (lf 466983) (lf 954870335466537012) (lf 466983) (lf 466983)) (node (lf 1071978770998018190) (lf 1135030259721961516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15638241449) (lf 90170691190816) (lf 15638241449) (lf 15638241449))) (node (node (lf 88521357582479) (lf 3522881) (lf 8560181053094384680996) (lf 88521357582479)) (node (lf 33539064438813) (lf 1144052856904466556) (lf 33539064438813) (lf 33539064438813)) (node (lf 66526426865689) (lf 8486529204579442917448) (lf 66526426865689) (lf 66526426865689)) (node (lf 17248919729) (lf 14764703824) (lf 17248919729) (lf 17248919729))) (node (node (lf 99517145063557) (lf 3228009) (lf 9445723866517553774662) (lf 99517145063557)) (node (lf 141300197744801) (lf 864793387331960860) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862815) (lf 17181335680) (lf 140202833862815) (lf 140202833862815)) (node (lf 113643749955258445950943288) (lf 7231862344203410636812) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))))))
set_option maxRecDepth 524288 in
private def p40452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156a9cbd37d003a02029caca0924da17329c9c5a50c1546062d2888723014e462d291818c7e182a8b7d16f212e09b483f516fa302471c8e48269271e45ba8c0c26504da4604903938f85464e3639292aea717138c2728499091a3ddc39b8a09142e272c280809901363c1c75984dd092e12340408085004a007402c80571d263de46ed8f491bba4df41538f71064e171c2e681570a2a3b4408480d0a7131f644395387815221ea9c2c72504c54e0e05493818b6204aa9bfd1cb110e47229bdc499091a48049bd91c4a6fb135c038537b84da1cda3acc7590f114de63f887ed0c1d4dde25484a526eb1fc43f68604a6e70c5c3d986c69403280421a53718532020a48dca1712354dbe0ec8262a6db221c305485590aa21843db536b83b2082a9b4c73726cf1d844e6536587fe1034193536385aa0b4c0185361a49a1cda912d2250c4e18d48ae5225a44a18bc8ad535f8c4e3e329aec76311b5487e0c28606a4334d7490c861b0c4e48aa90cd35d2432184c90f535d8c3a18cc3149214a6b7136403b53598092133c2998444a4d31354934535782fe060c1935355842e48b29a9c4cd006a01b492687348ec3276c505460d80961122304c60d095e18223acc7610eb212e29a8c0ef0ab14b4e3f683d525a522463f68890a26f0d3c12a4fef9fde050c89b534f86220c340ce534d8c82178a4d1c9a309454d2e4c289a6a69323d44ba89aea68f0f3c209480d8fd620322a1c7eb0a854d163f58703251520463f58810a5ef14542ee4a49a5ee29229a1ca3b140949863f59260a5ab4b54170534186a2498299bc705266d4cfe1e788c308310d66166811906b14cf61668358a67725dc99cca4b14914cde3f5834f10154cd62cf816f02394cce18e8418a663028408e498594762612997c98f14054cb608e8709a49e23aa2a1c7090a854cae07993298a12156a993c8f512ea2632992c9d1147226924bfc97f1302291a4a8ca3112a14c8e05c82e092cb292c4b253219d224c7e0468eb0a63b050c85c531b8dee4c5298cc1431dc54c5e1a08254a62b08843645313863a042a988c6810f6d4c3e05a8a1f943e0b82986c7eb0e02202a985c7d70e8221c2971c7e306624b8a984c7eb069e1f3c382880aa5cf1f5c97353078dfe083a982c347079e0b1c20953038196177a4d9c7e30f7e490440192f713654c061db83e8a4ab0c2492a893aa5ff1f6c17c495782ae3fa2473c8e712ad0b8616582e0a5fb1fb440e888c936329044d852fb842a4bb297cc2cf074e0cfc3ed82f6a5ef292c51552ed86761f8c976493f943a24fa97ac97b145f28c451752f3870a4b92978c8e514690bee16782faa5df02e476452ed8476200c975c93f143a28ca974c2cf067e0bda973c74110e54b9619d87e305961f040f392e390060b7c966c94f1459066604b92cc832b065418e8198a5c304fc7ed50b7a16e050c87252df8fb621d296ec8e712fd4b6e0468ed2921b28c448649f9943a27e296cc7eb0faa0d144054a1f9216040a474c8e9143e1e5a485c94f12154b5e32886c8a5ab25e44a7ca41129d4b4e414889092b323a44ac830893eb292c4fa50b3829e42ca968c7af064d4b3e3ef82f8a59b023475452cb88d6376a964cf371e6a11ac7994911828604d486648e591ca2442963cf2108d63c72962c2d10fda20a43db42f5859e0bd217cc2cf05f14b0e1de92c190320d5e1668356a57f023474652bd9d36023475d52bb9d2a022c79b52b9949626ca95bc81d111d4ad60468eb2a5673a54748846b1d254ac638f92af83b20972956c0e502214aae4c48903942e240a43dc5ab02550bce16782f290ef21ec3cd8876a5531fc407585090ab14a063f587d1250149ee3ec88788d570edc1f8830924aa25da352c7eb24f519663f782250cb21b1a20dc79b0f5a14f208ac6a50f3a1aaa086c1150622043220bc41b061a105a953c5330bbd4a96054812aa547011403852a18fba1a82462c8c5079e224294fc34d04a94a769468110a5370d24205c1bf02250ff620583fd064d28064c586e711c7238c500529989b24a5e0218072a52b281c949ca29130d4a4618d84128aa31fa42a8528f89ae4a360208070a5170d2c40849bd930a28ec4de528985122526184894914622572232c42708c94a1e3f58542a50b011426980728a870d3c408453b8a761e7c2a152838f361eb429c494b943a252a12bc2210d950946128830f04ad4a061a7880ea4ff032c29f527d86a2204293dc351101d49e611486510d8d49de3e88808a4eb13143348734a4e70cfc20a52718b9a49be478926d942e272a935c41d098a19d401f8434a4d31c7c25c5267931624de4ed8936a4cb0d7c0bd8128a4c721a43db52618f9e203292fc291010549761a6824ea4b72904510498f9472263a92cc2df24af0c244a6925594962562929c02f004e1afc23252518d62339a91fc3db103a48fa47bca3911ed493e51c8914a49b282c4ed88f2a49707cc924c8ef126b28a449a52478cd61cd2180c301060a0fb2922c5bf0f8a21224f1c9e513c5490e1da82cd06e60d5a920c5070a9948fe3f685ff1172224291ec7ef04420c9a101c3d510520db20fdc1fb040600c291dc34d01d604423b4c7ed0ed248e611486cca46f0884363523586560b2c0f6838505bd48ce0758558a463092c1218326a45f0174233522d8c9a1ad23fec7e30ff9) (ReplayFast.packedGroup 6 0x388472a8495130e282c15584171cea0f842d2861109d213ac26f84dd0932123413684532142428c84c883d0e6e281451d892d14a622cc39185fd0eb20524947904e8eb31c8c0b18611037a1d5e2b98c128e471c8c09b814920b24e1c827472389ae39b2229ce55092a261c5058e750c22137c2298723031a3ef2391c149026e09b41f085a51caa137c26e8499091a4de4391883d0e6e281451d8a53115e21f4307928f206a21ec05780ad0ab51c8e87e93872251114e72a8495130e282c15584171cea0f842d284d709ba1e2439185fd1506304c25c84530eae3052391c3e10b4a0aac20b84d726f22a0c25c87590eb61c8c307808700ae156c3cf850910e6179273ac4df1e11282e72a84950c7e44e224ace5509d6139c26f82ab092a105c4c384d71416427483085a507c239d409b81490bc6177c82c904f0fb202a44398823025d39d627384df09d642742d284e92142135c26e8e6d8e4a2a0c25c4a0b89ce137c7c08a0b1c43137c7c24a0b8b4a261c26b84e909be137424c848d04da282c73687371406282451c8a17122a25c47108163031a39d47ded28f206939d61f084d709ba0e6c1aa928f219613a426f9127266243ea710c60b010a02047108f869cdb137c41e8f88941709b44c384e909be137424c848d22ae455441e8737140628e448a8e6d02c60634884928f141539b62d284d70c1602140408e218ece39b24c3c4df1e12137c87844959caa13a427584e709be137424a8e752436427c91191530b4a46040c8818d012a40dc26b91e910a60db486544959caa13a427584e709be137424c848d04da125439b8a03141228e450b891512e2261c26b8fbd1c46388484e90a120c21694443918107c218140b180f32736413c0a49331073641641aa812f0bc600b4057885f23f53ef67de91389f773eec3db513989be139c7c04fbd89ae123424c826d0e6e282450b8971140628e448a84e909be13742d28fbd07c23e1c44391810c0a06340c787f1273640d41cd835521970a8c9c55035826e052485e4fbd89d2137c26e8e3b22aa46040b1818d031e44249cd8a0ba19604f499849879caa13ac26f898714163ef24c3c4e709be261a505ce5504da123424c84950e6e40d426f84dd2302058c0c68a0b21e3025474a4a0b9fea44240a08a0aa06b13a426f9034892b395427484eb09ce137c26e882f092a135c89c8495105e395427384df1f02135c27484df09ba47a47c34495905e395427484eb09ce137c26e849521e244e6711909d2142169499450f19caa125441784e909ce137c4c384dd23d240d68789038892b13ac26f84951f7b3ef404a9060892b139c26f8495130f40cc04a914e892b133c13684e909be137424d8499092e125424691391fea40e480e918102c606343ba8fe5206a04dc237866924ea280c5038a39145224544c3811d000a10d289cc4cf04da13a426f84dd21e246040c68775012a44fc8849151028247e2878c09522a9405631585c89cdb00a425c4e559cda471c87891c109c2471480a91c31076472c72a86432271425e2e4907f938e269a72ace6d2382138c27091c5238e43c480a91c310764dfc8e584e520fe472472a84dd2272061484b80810c1216b49cc5207831a4e0a900ca051476269a80ace6d2382139483f84e3239213749bd9014a273026c89c51e9a302063c8f450159cda470404c901491ff28ec47f51ff81f2073a8fec0e7253547e624d8499091a00e493a924d00d9452e3f8932aa2931fc4079855a920328a448049e1945e278284ac9151472260a4dbca31136d424e9bc8607010214249cc502983b208327ddc42b0e4e12e2739c7291ce31c9c3db4e6f83be00c2736cf6d21e2137427284e309c23eec81491491cda026c84a4e6da12620bc0c280850102016402b8e6d108a39cc738920722964822736c1851cda39bc8fe91ff22974d941538643110e236c0e78351064d45268fc8845240142568a5884522913eee27084e51f7643c441784dd09ae4e7c81691eb212a4dee9bd937c926325d44985329a302221c2ee932b0c0947ee81384b8a3d3169431f88870bba1814815c7f12651409e39187210f6d3eee8788fbb204e02648155097830a4db2849c83d107e47ea815d1ed108a47a2814d097108a424a813d02b108a409a7ddd0f1274e3eec8179028a69b098c0138086a05f20bc816c5a526993eee7dd90299eda13848144fbba74e3db47dd809920553eee272902d01323eea816d0f1107a138c25484dd030a0264817936d205947be10682e9064d47ae90191ef09da47aa901c4e309c2480a9dac6290b8d4ece01684b8a76316c409653af83be098a9b6c64326d94a9e26792a6a75b10ac3db53ab8e4a12e29d2d3a500e14ea630b85cc9417126c24b848d1406282c51c89db122a23cc08e800500d943c68788f6ca74f3c1c04a8e92a74b12a409553318936125c99853a3a746047a9bdc01d273945be0ec8206a247285c4b848f592ea23d2878c4e51d6645bc0b184e109c64e7c0c28179240647149bd9123140628e448a90f12053026481450f189ba126c24b93a3023e051409e91f9251e43c29d1c35505461c9413193a1804e020a9cfc09b1e0d4e761518082a737221c2d284d70c7e177c9cd8604925f285c49749c79476271a9cdc52d0ab54e2e3928263005e12e28b7c4e509c645bc9c5539980ae)) (q (ReplayFast.packedGroup 6 0x292e35f8464948313dc02d8080947f0d5451dc4fd116528e627d9092940310745004a3180c64d4a514c0352411289e3e092e2936715944d94a2589f24db2511c067266928763f39354922304ec4884a178fc249fa507c7e724591ade3f386b68d731f9c35c46b58fce1ad2219c41d086510de20e8436886310742184435883a10d21adc2cd06b515363f4854c93ff1fa492048018fc62002402c7e310091ffe3f187fe90071f8c401454f8fd2153a442c7e51109220e3f288828247019c091411b80ce046a090c0670241047e033811e88ab107c22a4459883e116208ec06702390b7e16582de85c70b2c171407d80ca01f222bc41f08ad01b6031806c93cb279481a49ef89f6294a4f2c4df2405260627c918092db26044b6494193022502489c9811225266e518899a920f28c44834975946227ba49cc9751271247e4ba891e920b25d448248f992ea23e2327ca3b0c9d258651d8960803728ec00d4933947624ca2d1c9e50b4526ee4f289ba9247279449149f1943a27c24a1ca1d1285114e520845293db290451f49e9948227b24b3ca4112cd24865208920928b292c4a24925949624924edc9db14ad25ce4ed897293a3285c52a49c1942e2702470ca2911c1270e51489fe937f28a44df49939452264a4aeca3912b9237651c88dc934328e4507499f947227423cbca270f2d267651287969337288c3cb464f93d2193a2d1c9c30b45128e4cf84a29333267425149619336128a4afc9a1094525764cc84a286132584184495b92be0c22483c95d0611237e4ad830881c7241c071401b91be006a470c8e10035237646e801aa20f131488353058fd64d0296bc8d526894ade3f79314a5471fbc98d529b8a224d42945c7ed256d4a061a7930c8c1b1094306527d8fde4b5a93cc8c3260923163f688c4a4ef1fac93b525b8fd64a2a929c7ef24f1095e3f7825688cf109c2334461884e1182917c427245d22363f6888c912b1fb444a488f8fda223a289c4290a25203e3f5880e90171fac40548098fd62022222c4250889224e3f6889281630b5405842f7859e0bda91cc7ef24711b363f786cc8d8b1fbc36252358f9648d291bc7ef246d1b1e3f786c68d971fbc3654463884e118a32dc42b0cb5110e2128442889710942254449884a1122223c425088d493627a9252a4671fc491945578fe2155a2afc7f10abd15663f885588abb1fc42ae51e9884a47a2152c4fd05491ea63d49372a44710949ac521f918e4c22380c701250148761488179010a12c4957521b80b613dc92f52178ea617dc90aca1513af285c4eb520980c604ec050932d00d947e6193810905d2033a8f5c247041547a602584cf0a621a7c22551cb89ea12e2827c5a9209d47260ec8030a38f195401851c58a92128c22b899b147626428e1c4a5095e177a8e0c295064d28664ed8a18a37f1a0c34987b6a36f133c8abc4250912111a8aac29103b2096c95784b10e52454e1b68084a2a321fc3a9514f89f61694320921ea29b13f49b8513fa1421e0a89cc70f0ea544a6013825aa24f1ac4372510989ae01d2883c43521fb4a5439a50f1899e4a8a865c08d1e954286392909d8526097284dc8450b994186184879724b6256a108c249064d0826108802104110a9602c82a50105417619f8349019d41660c48326a09f169c3db5035a3d6139c274921c92c70c244c08962922f28ec48b4feb8e4e4eba7edc1790e45294e2d8818d14a53ef673a8ff11fbe04e480c4e759cea04d40a7911a9ceb44ec0a1910691db28ec4764e6d885212e272ac4250096111a710d1b7107646fa60acc15028a055c8234c15a0a204f482e420385a2080a609cb291666227c59749cb9396285c4c44a53925604aa510ca21207e05147f54a21828205648974a0b82f24e1a413c82711212816422873689370a7c193436d85a20f4c1b64497892e053409b81511fd1125e24b8159028a3f6a24bcff702824432246c499092e1234422849a930f1fac93e46318c6217324b8c2d106d924b6392825c8737395427584df07363ad2364c1d904c1156e3f8855a87370e6c72a84e709be1b240c28f80922b07340e4834908251d6632081cc8d9339543ac84e909be3e1a26ec5090f6d0e6e72a84df07363d2a24dd3950e6d114e51087968737395427384df0932125c24684530736485490d914f108a054413687371412285c4e585cd0c5648321cdce5509be3e142298e5509d6137c24c8497091a09b424d839b213621140a88a04873724b426f818d073604dc0a8912487370f8413684df09ba126424b848d130e245439b8a09142e25c44e5839b1efe173431883551f12379444382a30e4a1b224c3c26d09d2137c24c8497091a485c42287371412285c4e585cd0c564842496c26d09d6137c24c8497091a261c496909b108a281639b8a09142e272c2e6862b21311b263b682630eea077c0ee86c8930f04dc0a48151224a4e0c87a492d89ba0f8413684e909be12642468f87130e1cdc5048a1712e224b24c3c4df122b21147bf475b804e082a24dc26d08a6395427484eb09be137424d8499092e12348a6906122aa211439b8a03147224543ad8163031a44240a293a2925b0e6c1aa88b29257009404048b385461c949a6475b9caa137c26e84eb20c213a439191548eb31374391c2a3010912564f2892a88a7125450586491caa) (q (ReplayFast.packedGroup 6 0x1d0e40f8821097110e63a186fd08721a82a85c6d1141d54267418ead01323ad2153c2a703060212a83c425099e12e2a82c4d70bbd22e640e88b910e1540e3e08802aa03206c99e54ff879225c29fac05b27e9220e40a8882a9fb22dc1ec8763251553ee3ed882312e20c341e892b105e953e644e83bb07d953de3cd879f0bf6156418e8890a9eb1d7444954f38aca27fa6c2c5771001328e05c8102994336146518ca10da2327a6c2cd850dbe1b646bf4d859b0a1b546c054f1914e0cdc40092f507d953be40e8890a753164c9d454ed8b4a13e425c51eb8096076434b91eaa36f012c8db548d883e5232a75c6150a0953a612e84af2741455690e9154a9cf208c13054e583b212dc2d585a9255e09841478970a9c73c0c0488eae912b0f6c44a54e18c5a1412a6fc82f0bb916ee2dd8730a9bb177c2f38591105e536e4ae8a030e6d51ee49f8952927b51ec9524795846a24f433c454d8f2a1532a57c5a5295d53662d585de927b27a449e54d7896e177aa6ac63f110d534e38e871b26a714dc9a954d18b5604ba443c4f9110d533e25194cda4da171aa65c17d2549532634792e2a98f013ca6154c588ae51dc2b680bea98713ec0c28080a98306140e654bf80961a5c22554bd84fa0212a5dc71d0e3614c429587b691f323e44d754b992ba269249cc9391419523682c870f291952de43185dca36f1a748db54b58b66144aa59c5052963264c4d454af89f6181aa56c59912c14f5605093d4a957061490454a993521412a53c08d1d1d522e213948aa94b13cc232419b8b62066aa0ac7252829528e0538326a6634cc44af54a1905e1d1aa4fc2690e1e524ca395267a4ce07caa4ec04126b5063e0c78080a9370a44039808309565266013825ca92f16bc39484b8a92b16bc2d69478a9271d844af549189f60202a47c03f0cea10daa46c9931331522e27a91faa7a3130c9e88432a913130c29393eb27a3272c9e8548786621ffa883c669220d52163638466a907131421954818bc6177c3ec881f0f6d515e0509456a8ff20a4a3ec3d5111d51ee1e9812ea7d700f49f554798d0e1a643db54778aea158422b54758d2e083280ac51d202951ce33a946ca8e323d4036546f81e61572a36c70f0e6926f621989bd0b154dfe2cc94570c32493c9bf546b89da25728e0c0812382020aa22c34305ed4aae2919445255610caa13d42700d951a648289ce89370a6c24d5467831e064419351c187ae4702a32c5110ab54f4630c93d0a8c702a4097546181ae0624a1e545f815651762a98512a8b7207c439545983fa00c2a2bc16928ab167c08e54538cb2119aa28c057289f0164193544d809612a42da85b32682112a82cc4e92629062e0c590589363509425c45298a0e153429489b11369512e4ac893b047551162919444a893017c1935447814202faa22c0fd017d510e26a88690a6a1792a20c1df0cb550fea0187b6a87b0d0c089543b84ba098410e83d10551292e27a8a4aa87309740108076a86f136403a54058faa5012a1ac16f145150ce2a49428a8630a3412e542f819e1f84068542d90460db2a15c6450bc550a627486b108a9509e9938434a84b1c7438d87b6a81f1354a075423819e03443f082f4a8431f7c17d541f814204ec511541d8a92115aa0dc42527f64b8a931c4d50972178c38e9262a833413c3db871d0971505e36e8bcea82b0a8c131541392c2274aa08c42509a212e2a07c74710c61e2aa06c6c70f621562a05c05d23f150262da836b025d036626880d8a80f076c35e865aa80b0d1440654038156144aa00c02b0415036634e8e5481a7036400f80d2a7ff16a42d58970a7fb1c7c12e53fb89a21a1c34c843d209e179439f84b8a7f316cc3db4e6d90d2215c8278e6d0f6d4fde0bc92a4a6e305e49b892a4a75f04ec9d753eb89864faa9fac4f701054fce2918432a7e311bc9f653ef89fa4e729f6c66f08694fae2938432a7d30d043f082f6a7cf012c34e844aa7cb0f544148894a6231a3498853e38ca21b1a9f0c6b10912339a9efc08100ae0c9a9eec5090ab14f6e3be86a6a7b3246c25153d785224ac29eac59f1346247c08e53d38b3204829e8c5930b914e6e2c9939aa79f10cc4c78982a79b0f444b853cb8bea275c4ca53c983be1eda9e3c4d10d321d1c3ec844aa78b1ba40f486e4a7871d1c3ec8874a78316942799268a77f145405f537b807a4dea443c8870c094ef6050813f02394eee415836ca7730c9c9dbc0ed01e200c29d7c0a102394e9e020806ea7474284010806ea73f260c2cc895ca737184c2e45399807607dc060865d0a2a112a9cac0b100614e2e12e825f03a60d54470891902414e0e021806ea6ff27142e4537b8e6a4a5499a46bb83b61aea9b9c7ad0ab54dc6257829101094db628e8432a6b3075c01853558b32047a9a9c52f0f6d29464b68a50a6a3055401a806ca69b01242255345804209729a0c68b0d3e1eda512c5b114494cd62938436a3f3011c8fc533194321d42995d24f0b324cac08e532da49e1664090932b802e2572994c5992637028409053158d621162986c4590ea24c2650c8996a5c7133c0248533089549fe23f9222a483167c514522d820e042419346bb8d0a1aec32d52098532480e27e8084a30312c412e509389ee016c0435035804e098a52bc0a901a129562d385a90d161eda529c72504bd) (ReplayFast.packedGroup 6 0x4c4e4f48a2ca57f4ecc0975171a62610528b5d2cd05c542c6267844aa11b011c06a802b041941ee3838250a0e713aca9e507197062fec05c8c10a0d7133c2214feb8bb61f644384d958bfe0f6c4494cc7998e41ac838866920e5331e663866f0cea42c2663d08d0cd6422a661c55b294a1562483c7e3067a03744834cbfa68232f6025844a93670e2c1c8837f1a4114a629488b317ae0dc45ed48b38a520dd41bd8cbe8e13028401a81210e1201b239dc55908cd14a65ec8cbd070e331a1ffc3ff19b6330c1b88cd287ff0ffc663837d197d0ffe1bb838919790a862f6852881e303c4433885f0b5216ac2d284b707fe0a848b88325063e067407888cf03990a764a5897c849b03844d940f18e76169c25485e111664a3429f84a9116617840788071003a169495484af2aee16ac2d48d95252e39bc7e0957100424e143af84670ef20a74126873b0fba120caaf877520f53f0620383b09cdf032c73748b38bc255dc25b88b3080e236c9ae87ed2b12388e3f083b091671dd4abb85ab0b5255c43bc8a530ebe03c4a7481bf0bc21cec25788b30b4a4aa424584611c465554a8492bf01163f02711c4af0b4a4aa4245846120f536562f095770e7603c42d385a5095e0c4c0848349069a48cc46d935d0ee21dd43ae848b08c236543ce92a12abe561a6cac73b0b4e14fcabc957e8e7745acabb80f1096e388c2eb85310e7611046ca83130692413c46d875d28813656711873b088255dc2eb85330a6245ac07885a90b5612dc088832501ce413ca20875f1fd655c420381cc8e77388c29985310bae55dc0788d9526ba1034088832522e21cea6cace230a6212dc6ca9589a2e20972444ced31f0a222477755878b4a41eaac2c45123e54a2610c92889c47388c2f0557f8b5612dc2578feb04061db239dc4b301cb03a407280308e671ccc249873a9c4745ac42f877510c655e42d385a90b56169425b84a9095e56142258e2326820c9418f8d95119e0a8cabf55858b5216ac25b802105430a8412e4e238d46077c32888b70eda0a8613082a112e138067118e010126385a711c08b0132388aac1c5330092035a8b5c7a105a245ac15182931b6e37840498dceab0337cc23c8dd6aaff06740e6557daaa63d72abdc29d05420c9aabcc8670bc155deabb80f106a21dd4407557790be1f4c2f055758442094aab9c91b135555c610194ff11b555b6ab682ab1d2a024ca84556f898a19a423c8434aadb0aac0459508aaa34c9c03652bfaa124afc79b552d90320efc515896506ad53a69ae8a52a57740740498fb8a45f03bc01851a9aa12465e95f92baa2e30b4c0ef904ea2d736547f55163a932020a078c0f12a5a55427e0ce9b1d263a5474b861b1f8141ee2448f831f423dd47c7861b2aae3f062a48d709b2b12dc25787ef0fda1db21ffc2a3096e53a2078c5ab0b4a07249a783ff1b2a4eec2038867076203c42f081ff019a39be3f082f89b2b0ffc2d285ab03924d3c25b826104be07640ee82930eea093a6b9cd7320223f0404990369ae735cc8d4808d20f535ce04c808b213d2ea613b827522c52e965d2919704e245aa5d2c26b04ce45c21ffcba907fe07242d585a5096e12bc07893bb04c2097c16981df0542067419280f3209e217c5d285e10a621f4c3af922f09062e5c3858f8e81e316ac2d284b3080e219c1d883ad0bc20b3c3f083d3033a0c9407880ed1cde413a5d4c5ab039212dc01082612a5a4eea5d3ceb101263cca5d2c85f0fba17825cbcba5172e2e9c5cc856b173d2e9e2b9856d1af12e5e5d28d71172e16146b94ba5975236545d28581174d36562c385831b292ea62b4856f0ae22ea21ffc5a50b56072425b83ff0bc2219c42f93bb2ade55b24efd33913bd55be18f83d71fd50ffe1ff81d08d570acc10a86aa9113133451443ff911207242d485ab0b4a12dc20383ff29fe55b60ce8319064a413c0ef8260a57f024c95f50878116421aab5c1411dcd22262eb81c90b56169425785310fba1f4ca9693bb111210341ff840f033a294c3af80f306421b3c917848104aa557a444c5ab27761b3c2d284af11b622243ae87630ef206749c28311064203cc0ec824f245e122caaf555388fa554aab4c4e10c361412ab3c03d2a415596137826904da3ff2a43c7c1290d558e4b28a3caac311cc23a846f23ad557eaaa8ca0aabb0174232555b808e033aaacc0a7019d555e2388f8eaaab5554aab84751ef9555e7b6955588e611f47b74feba70a3fac169904eaaa711e423991d2aaa316a42d584af054655449dd8a52aaa3072ca7f88b2aa9f1c3c271895caa9b058c2a285f8aa9709bc39b55498286166408e554784c209741e8829d064d179e2c984e112c117862f084a90bcd551693685d0aa8721fc2fb4a1b91ea286aaa0c34d04a54d86266936100d954fe2a4953d80a2115aa9dc65904b954e6161825caa6f4ca4060837d0b9d54d642285cea77b16649de55338e3e0982a98c521273554be4e585ceaa5b101c0e8552b923e273aa94c8eb00d9549e084840903a1549621989cb0b91548e1878110aa4312ec219551f85ce033aa8ec4ab0952546e1b1812f2a3300ac1305517815254561b1812eaa27081c10595118df64b62a87c7bd0ff954362358f7c93cf08a436349138dc6161c97648c5903a17ec462463b820a18ec48989e6844700c49b18223064d)))) (q (q (ReplayFast.packedGroup 6 0x1412b4dc4d510de40b2b4cc13b023545462769150ad2f11bc21a563f8a46559aad7c2eb0411499e01f9266aa9713a4b1f497f913a25fa9bdc2772b5d1aae19986aaa55700f4955532d89924dea995c06726594bf6033932a9473290451c476ba5fa1daa4d9c4cd2a9522ce4d988b2a86b167ca1a470982761c22aa7c4bf2a9d58a627194e0a6ff04e49bf52cd86624b32ae0c7c32c5154fe09c95c09117190c44544eb89d654faaabc4732aad5436236950c975309bc5d440f18c8a03c26c2c7bf1b094fc601f93f0a8e71314a39464f8846193a99ac03d2669289e1658a26a7670f349d955718ac255c2b0fc3312c3d44b61e0912caaf31914abc548f898a523aa7dc3a529f5540e1989502aa030f04a8042a789fa0a9a9a8c4cb26a128960be8a24a65304fc9944a1d8daa287287ec4c521fa10d2b0ec3a72c395a5638f86c891932324982553d808a54f2a20c727288139be1a18e6ead2703ac81546bb8e421aea94dc7f125354a063e8928085db1edc176820e972716ac5c9569188de41629e0c42727815a3e2d585e2ad1b21bcb39568b8b2617d2b44c3632a3204a2b43d3250bed499605492650806545c1b184b72c7209841d4825f02ee009c01082e7044559ee023967aad0b0d8cb1c56838a3a11b4ace56818fbe1a8291bc29329351bc632886f1246d59fe916951eacfb169432085deab73011cadc567b85d64d64916955aacf31a5c3065677920a26bab3ac5a928f151ce1349472ace716ac2f256718976138c9f8966fa6961412a44c14b291159b60be9380acd70d74147825aacd31c7c1ae825eaccf00dc13a806caccb1a44105566386a22032b30c6b1140140562619014acbf14842e4565d89e612e2b2dc46b24d5596609584af0101595e2769330acab013ca0e565389aa177ab28c0c50061593e4748a3d1091593625c93ad88524eb2a2bc13328ad592e2e6870d294159263e98808a3f7109429585d323f5591e20f859309ce2572b22c5ff1121590e0249156a99716c4a6556418d1e111a9f3c5930b9d4eee26893e6824f049c9dd5267a4ce10d2b1fc06500a211d4a46563d8a12155aa35c59328d5441e20e9106ac7711cc82c53b3837e4eca966d61f259a521aacfc6152a9e2714acf5639815204a29acc42700be4d62a0ec4e7283958de0aa81531e9d58d635384d10d451dae44992d3079e0eb23b3c7670ed612e2a7cc293271925fe40a897f29f158ce40c8848ac631f2c17048478f86211a7dec4971f7955c62f69570ac5f1f840659444ac5b1ef436f962b86761ffab14c39303da0b7a423c72f10320e04423560187825802b13c0df0205589610a8234ac471f1c170497f92fe211ab10c705250d587e3e082deac3b0cfcb0dc7db05e95866465834b24c1585e2c2955f8f82557ab0ac7cf1011584e40c933cac230f64449560f902a2212b06c0150241582e4f68a2cac1349240fa54f18f7653c2b03c6410395581643385e2a25b206c442416b82d644b2b01c3410fbe080417c5601903617bc442480f8faa203aaffc0a1018157f61a282f6901f0d1440755fb868a1f5417a515ba24623c2853c7ad111d418e8ad906302d2429a8adc16f02ca456aafcc4cd00d93f9e09f8fe693334a4c4cc55f7811a3ada9a3c42708524d7245fc34b117e4d1aafac179274a01c401284a5010148563e986a49117222c0c3860a8eab1d5490a85f2a37746ec1359022a6274c4c3ff55f390da1edaaf4c5ab2bd157c6193849b06ba096aaf7c2030c1157b602d8030abd70b941248206abd30d8c096551daa3a01d2af3c4b50ed957960b18084abc70d0c17955e18a120352ad9c05b135a56cc50c84a10e9d577e1b4825a8bcf12f42f355dd80a24162aedc4ab04c1576683f85ccabaf1bf408a55d5896a00c2ae9c29927e95746138806ca97352e428255cf81524a942d9887b285e14e406855cd9146358a3adc01d0eb5572e013865908c9572643f8d9eab8f194436255c590fe1fe46c455c384b600ac09741cf81f218440e755c18b32059408f55bf826200ac12d55bd88060742addc0ad02ee04aaadcc2eb040d56de02d8a4a8d371a6c34487b6ab6b1fcc96c86e90dca08bc32e8208a42f0204041816304fa485aad9c4f7135a269450c899f0bee17cc0b18545010e119c13e86ad0ea956c620384030f1556be422870f26c156b6258825eab57024475f4233867208caad4c2cd077e258aad3c34301960442ad2c1d723f1568e32686b6a9370d8c12f52bf8b6a0d9c95f534585224d14039801d004246040415345852212942559345293556862cc8139023918660a886192b3f164c264909aab3b131c01c8432ab3707641b18260ab33135425b873d0bc9565e4178730ab2b076412d55938102073c02b805926c956464c587610e61563e0798558ab1b1bb4929558b82f22902ac4c7d90a79561e0c28a40a62f082c1078221262d52de2d2863f296d395623f8e54aaff1694934557789ae4a5a651c32f194555c607089feaabf0cc4400544980ba5122a9ec4d30889529611a920fa5d6200a838c1d9041d349ea3d82e2971f41c45c780b71a4d478e36f92eca397472c7c284771ecd472e90794a523c5349e05a8d26971f2e3c5c14b93884e472a5c0c2db17012e3e5c780bb172554263269060a9d3016c27b8462a94b11dc7c853b3869210529aec0eb0ab5) (q (ReplayFast.packedGroup 6 0x4eac7b68483085215242ab8b36adb74a3cb6d54399efa4e3c790926b131249b415197111dde50e4b9b8f7ea8731c94a1c57299f023bbcb9496daaf1309b442294daaefb5ccc74a576b879e224a9cec4fd009e4e72b99c3e12ed65df4bc4978d2e65168e2d1899cae6712ec20e8f011e861c3cbc58f3d2e66269c4d289851e725e3c79d946b0a3a000ca41578fa4d655dc78c578b89c612ecbc78f3b2f22269cbc55791930a3ce4b1f928f1d955e3e27184bb083a18bc28289a7134a2614baf93eb1dce481c765578dae265df478097891e6a137c9c7978d1e315d2e2a4974aaf1b49ac94989a909765e2e79c86350a095516aa28988af135df47a05787a8821eda35fc46308ce1afc245578589161192bc1c1630bed5e06255825caeff197487e508d8a2a4232bbec09b1e264e0c77f97510e1a1c3c78a9163854613f48b1575f80ce5d7abbdc6151e1d5de63878736aeef010c9b5472d894226144e384310e5a171abbac13902415dce0278082aed75dac746577193f228cabb7c4b101055db603396d8aed7026c74449f788a627dc50e57698c221412bb3c8e914555d96a8e8f4aaec70634520574b81fa5d2a955c0a102664aaabb0c005249e5682bafc5992a9d5d7603386270b324e569ca8504aeb71c3cba8575993161d8439953d580ce4f52933c67524cd5d5e1c492ccaeab19d4b9d57538b32553c5015751807e19d413490fcae9f1ffc9758238ae9b0b3c169820cae9700f429189bcae9300fc9f657478a8a000422b57458e1e5b5aba1c0e7064d5d060ec95b8ae7f00c4053849a824b020c25684b109f600c4131807f01db03b4092418b83164e1ab9ed34b24d55cee38790fcae7355a49a5963eae6f166409c90148c47188c91257358a2a10c2b99c4e10c461412b98c35502455cae0158206adef0634af443e187c246946f2846b1bb9469627b96f687c346946f091a507c25cbab88c2a309fa5c260c68084ad8f09b450246f1885e173a1f0d709234a0f844c587610de25b1c7c28f3708d256dcb8d56c7808611a427b805b08c6109c0ec803101de4a6c28896c72e211bc68d283e113161d8479b8f850de25c4cb8dcf2128e63e1a378c4f708d2016c232842d0de25c2674a91a588d65c248d257158b325caab84c47707c2262c50c846900b613dc23286ad2e1256dcb8a8f1301363d02b8ad71b1e86138c387971487c30f846f08dcf228f026c6e243e187c2451cb97d50d1ed9536e38794daa873135ca1c572d802a0302b95c1390b915ca6033859f27b15c86033859f293f1074a4f571d85ae030a98bc1d9262d4e56aa789a48423090410851a5a2be026c79a514788d611dc1f091a50136451a98bc36304b50f8698b97211d2a016c1f08469085a472c27b84630aa61554b6397111efa4e547908f7f0a3a523ab88c05b084e010c0ec971d0062126c058824905d2081a9cac5530aaa016c21393951e42523c947910ca72b010c0ec928f27290f867c283e11e6d4da63b0873887c33e0427b846900b6119435684630a8a56dc7c3870f1e120f849b4827d212603ccb889724a6d313b43a88a1513ae3df4777861f171f05a42cf85f487c33c2438784c52a3a3d2c13683e126d2020407985590f3e143c284951d1efe135c2ef928f0bca4a5c324810d05f63b4c4688b8eae4f019c2cf93d928ad5c96276870f098a10747908eef28e65b5c50153698c3221149b457238b5604b2b6bc0672dad5c8623b8f3908ee5c6ab8fc36307595c7695784ab252d5c6e04d8f0aae23016c213804303b25c4401857198cea09a439a5717a90212e2b8ac75104fa4fd298bd70d2e261e1a378c04303b24e3c98b86510de21a843ef8206ae270a8c9fa570988f25c22b88d09304b604961e98125032d5c36b86970f9f0611bc7b6570d88f211ac7ba5709ae12026c79f4b9389ae2e4ab85c9a114055c26784945988f23c42886ced30a463df2859c5ab28c5244648890b3028e055488650b3922242cc8605401840a516273ac01f2801125e03484971ce95c1e937806c831f015c0c757058b32050c2e657039ef618847b957018fda1fc40c2860eadff0bacb7ec40307615bee02c91c0adf3016c520817f23815bde3f787f100b6119aaccc179025944ee26a95990e8d431e89d815902aa431a89dd13b02a64332b7ac14102a63b12b79c4e32de318cc28256ef82a6148c993c06d264e10cab76c5990b263bd2b75d3eb212a4ef2b74c4e309be3de2b73c6150c5a3e9ab72c403081e3d62b71c4df09c23dcab70d3eb264e4d42b6fcf170c5a3c328afc46b1e0d433e8af8155219d506626a9418adbb138c28256db9da63bbca2b8f80adb31384b6bc59f12b95b567be847b1f055aae12296aaada7167c0b4811eada31c7c148825ead9f1c7c148949aad9b0b3c16883aead970b54168812eaab703b4073955aad9313ecb63c18d0101456e036915b073124ae0bc892b10f55b16054804705d6035a9fcc5b527f14f3613093cd04b95b0e10794fb0e8d5a2638f9688ad8300ac09456bf808e0bac83856bd89525aee25b8746ad7305ec9ac91f8ad6f1fe42c756b589f6061404256b3804600bc10356b18ab6183ab57c4fb010d5ab643f8d86ad570b9410456a9894a12c43a356a78fbe0bd2b52c79b0f561a9a9efd35727bd5a8e3f880f3064d5a8691681c6ad3f0e8c130569d935a) (ReplayFast.packedGroup 6 0x5f2c0c287228eb343dc7be83e104de5f2c87b84c7007210743ac89b32e5e3e1c27b870f28da280c5039293086e14747bf958712563e04bb28eee936709bc2638039086a262c8d58f868eb30f8413797cb21ee1d644d9972f00b613dcbdf49b384de131c01c8ed327e6263447a97c300d91d6687b80470eb211a4b97842700b613dc23189b3253647224d9d0f72e5e561cbe54759a1ee1d647c3429f808e076414f47598cba0f84be590f7193a1d645208047098e00e4216841d1f023db42a489b31dde282cae78f7f01f2147430989bc93671c3c137976511d601b40a096bf1e951d661f097cb21ee561ca6584fb04de131c01c94c3031e37846f28eef1eda009402c89b300da05040a191f91e963dfc1fb87589367532c777870f098e018c20e88f311d623bc3b0937f252626cc2cc959d105e3dfc28a8d138c82178264ec6690cba43dc7c197cb02fe06140c18047193a109c02d91a526c608448144c9daf9605fc0c290f7085a120c2ae8f81193a15247b64c9d82fe060c3c48de11bca084464e82bf056a356c689829b26c95f3609d97652a515f2e87b97bb07c157d623495f4af930d8c85957c790ce1922be2c70f24e959863349660ad2f131c01c86692d2d5986263803908de5982a9ac5270b2654d2be1c15302763d2cb2b8eeeaf83055441d936091135ad44448084af7f530c04088899f02058c0bc88890b3e3bbabdec4e72dad5eee04a8f08af7310ac0ed8030af6b19d433491888b3b1c5c2ce895caf6708a436549df910a277c31c57a989c65ed22d1c5a12c9d028e05180a10b455e8e495813b1dcd5e5e3568750ae4b025c78056598e520972b2bc1792e41484619f8326a1ef02641f0472d82c628a21f0c42d083a0f8439690f708d25e5c8c1921123965cbc7c384c500b613dcac3846527ea1c3c356827d1f02483477755f5ae5e016c52596d4a41b019c2cf9656a34f3e1cb928f80a1ef43dc39683e12f2e3bbc8c1d6592be943de39683e100ce5e5cbdc801d00860104a6197b3098a48448d39183241a43dc9f9898b0ec25c6a906c4a10b3e5d448c3518380ce460c2cf920ca4235ea4bdc5183898a460c90697a324215ee60379796af671cb47c2576589da5b5a814d02905d25d929f9c03d27e55ec60558538af2f1cb474a51ab8ec251b28d3c4c5083a469c8b391ab09da5e5a87bc4c521ee435c87d97a389da527ab9ec4fb030a021ab90d59b06c64cc625b812c8e5b0f84396973d08ee3ce42358477097610b4bd997b12662010cb2c91cb1de25e8c7c98f8d2e423c8a998c47708d65ec4bd98469097610b420e95f523963dbc77897a31f263e3402d84f727ea1194033859f0e1e09f43569330af6f5d6ca9593bcaf6b1c3c3a857b388d611e423b84691f1e56dc7b757b1ab0e3dbabd7d3670e655e5e033859f0e1e5e5abd5d3eb13965d6abd0c1631481596600e801f02f25962baec081004a033c19f81c6aeb71664293813f0b915cf61f0872d09761074bd597af2f465d6c7a18f392eba007402194c31e325cf479e575dabea4df4773975d1e755d6ebd597af097601bc00e80430082530cbd0975b2ad2269c4c2926b2c7e3b22badcf932eb63c8abd7d7ab09765e8c7c897af003a0104a618edd2e723e8abd7c4bb26fa3e6c313851d0a0a269c4c29521007e4e0c79557ada6965482bd5c06f2f5300749f7573dae7a55a2bd3d2010a095e9615196b4af47138c27096e92b0e3e92bd0cf272eb63e92bcfc7f10fda1822bcec2a5054e13f4167833f27bd1cb6396979b88ee3a5a396c72d1d195e6635886e6abd305e4af45797933249aa14fc29f053600c4053832704220ba48145795908a05142e6579193e219e2396c4bb07c23a7c74b872d1d325e44745926b2ea24a4c38789a91d4255a415196b51d351cb625d841d0c4e1474bc98e9b2986016c74984df0a0a269c4d289850e5a58fca908e850006532c4ae85991d0d5e4e28e862709761074ab489a7130a1cb4a9080030bcd5e4674b8daf1b6612ecbc88025009e015c02c805b1d26137cbc98991132626144d4963f2ad214147428e9b0c6613ec2d28ea3111647e2bc9d41d08ae3a6c2a2914eaf233a5c25d841d2f223a145058e8700ce530c74d95690b3e2694aa793ef1d415e4625d963f252626a4ab494c31d3553ae27094eaaf1f22ec945578d82f221eabc5c9a92ad15df6b1782f70fb61782bb2c42709ee4fd4520818326ae088c114929b08cd093e10e824eae670f2c2094619a6ae29021f0c3e12e661864bbe5737898a10d4b88d2950e715b6e28a9482ab431c3ca3553d18c22181a9bfc70f09d22572903c70f09d2258230cc41d1f0a3c2479b84c51efa18647c3870f240e3e04276861f2b423dfc2c9851d27a2000c00294cf26fe2114b6d53d1a7a204e40a896dbaeca3bbaad0cf370c325b6c7c3543991b2105a903c6191f0e1c3c7be84c51e121074a1c8003000a00f476992071dde4a3c7bf81390b3240544e2924f12ba5684274816314823db2a1cc6191f0e3df4784842d2db63dfc28e9483131249b4a1c85991dde481c769810d0a7603f45c3c14b170d5b6e38797512aee3c82a1cd015029604e47698b93a40e3bba30cc4fd1efa3c2421694391f024e3c790926b13062624927926d17263dfc2c98619202a3d2c09c951d1ddd2e4e3928f7d1f02135cb6d85ab1726))) (q (ReplayFast.packedGroup 6 0x331c21a92931352262c3b081150806421439a87332f7e12844178cd7075a22a41aa836320a61c2482f4c9d8b76389464e906984ea09dc8344e258b76222401c84c70e5610b46638435252626a44c58761022a100c395908519ae1cccbdf8783105e184445490a1075a5bf4b6691ab1c4a07741ae82e7064d5efe39a84990a095ed6015802101ad5e8e0ec92af04b612ac1d285e4ae3b09d4a54571b859e0b441d456ef9e4614747925267845e499ab70c5931ea15b6e05491f8ad733b4cb708f7ead0700e426396eeacab4decad08ed2abff1c3cad055f58cea5d6493555a1907a054c9b050498072131c4c688f500da262c3b081532092414c9b1c675107a1cca9a4d3490a09358e32e936a9113222413a8d6326c652a60468f20a6c7358c84288889ac7222413b85bb0072131c1239363011a3d2c20182c90eee09f4ba08f8926f63df48868ed31f0e4fcc278898b13121d8450c890322a244e47c0806b2952197437d86fd0e62227444c8d62a95339d4104966d05ae57fc777536391123ad42dd84c729523b0c75b8ea52c7e53e49b154a9848e09dcba08eaea1ef011c9b54889911243dc04680391e4219d4b9d87771f0d43de44485bb1d6a327601c84c71d863aac75b867524d618cc87e9293093252a2444c5bb111243dc04695f492c3054c0364889848e16ec01c84c71112258464e81071f1237849bd8f7d1bca1ddc87e8f870cba56bc7a5883d2aa2338439b8eef1efe280ca6595a1131e3e042758f6c993b222402382470b7600e42638f8926f643f432e95af1e96554441e8eef0e6e295c64e8a0692c33ad4444c08d12c2091c2dd877711123adaafac039098e3e249bd910d1da6520c4c5898d0ec223d439b806d105e20f409d90cb1dde100cb8f55e18b5656ecad050f7a1ee3ad2ad0c0470b564a9405496b8aaa320f40a09360a1ef43dc04689618b761ddc75b95512b42554428e84c700c61074af081c11d863b0475c870f09c65bcc3209387134e3aec753859f12c1554601c84c72aa2520aaf0c4c70a2a14747618eb91d821784b79882f2b9f269c9a19778ab43148c75250f7811a091c2dd84c70eee3adc44490f72aa33b0c9b1cec1252647264d496f29113131c7618ec12de6269c9a189852ef2222441e82eb1d5d43de26393f31d4916ee3c085bb21ee5b5401c84c72f6a10d44c587610ef23e0c79093631f0d43de8e485bb0f025b543bc8039098e018c20e8f830cd210d44c589830ec24dec87b8f8721fa1cc42788277105e25747a595511efe51ac2cc8f811dde55ae0be83632761554620795792dfa56f48d595a6a73b11ec7be51aba35607429bdc70f29f23e1a9b1c2752f8947fe13a906ca39316ec75a51ab81ce07322ddc08d0f0216ec3bc91ab210b09d475545bb8b7619143c091c9007253e48d58277210a26244818eaf2af2219cade806b0a2a5bfcb7e80f92e3a3a92842d56f2906421428a95788b771e042dd91c988f23af22ddc78129f2472475c8ec1252626a44c587611306131c031841d1d7a19a42dd51c9807255bc75e45bb8e1e5b742dd954ea35700e475e866908f25cec76051a78a925a2a87bc6430c8a3e1c7c095a11efd426623b8eb6a1234fe4098508fa1224264236908ea12311dc2359090a11b05f4b904607894a181a814cf4b2e823b4a6adc039098e5a0c0ac955099c305649bd4c9da5265b6a4d9c22704451d6602d84628e473e2c2368f708c6320ec31846bf8fca1f9c3a743e1a6965b7214fc6bf1e821afc79c86bf07c21c8c14f8759193a11dc26380392e4a3b2c78c963f2dc219d44c68f3b2e7623d47a1806d09fa5e8a3acc29f0e461afc1f0875919c24e3c4d989892526240c4d48ecb1ab6138c7a14d5b8a4609dc23b84c7007201ac7988f432cae5bcc77395690a0a3d140508f3d0c22101c05f818523fd338639183e10d7e0a7c23b84c700723b2cb1f898d252623d44d4806d2ad204ec79e89ef1dcd26ce23b963f1d950a7e35f83e1053e26cc64ec2751e3126ce1f086bf0e460a7cb92847700723c6433a926b2e76260c7a1898f2e2637446e782a7054a48b427e93df1e6a4fbc00e804f2eba50744d9429f8d7e0f8414f82771e625d04b5f938f0dfe1e1a4d9c1851e7922262638039086a567432e908c853f1afc6e78dd10e4611dc1f08039271e3d0c444870f00b643f4883865d053e3cfa444c7230d7e1d6479a84df08ee0f84263803900c610747a1870f21fa1974b5f8f311112260c4c6895d11ea164403693f72ad5222635f8f430e1e1c8c79a847707c200e4ace96830a2a3cec5058ee702824d8441787890c8a17823acc72307c21afcb92429f884e0a7c9fa47239e6e1afe87b8f852f9643dc1f086bf1efa1c8c137910d1e42523c4c587612e360a8c27e88888e471c8c02d93ef1e4219d426380392e36281c94984370a3a3dfcac38a0b234d1c8eb978f6d1e4219d493589b31306263c15193ef2d6a013ca0e8f808d7f43dc7be90f70eb20f8413797cb0e461afc64e805b09fa5efa64ed5f509fa131c7c08ed31eda4fcc4c1898f2caa5efa35fc0470e461d6427e97cb21ee10b46f08de5054a0a9c9ef922d06220ba464e805b0d7e4a6caf08558993b1d641f090f72f961c8c1528de11bca13f415393df06223e04afa826f085a120c7b6855d0a9233824dec98f273a5072391c75909fa) (q (ReplayFast.packedGroup 6 0x360214ec3b7042a0ccc144829d07e11abe2dd86710f023eca338ce45086e48349fa80390d5e38c438785bb033e0aac21689e5090a103c740836f2f96335465d8257076e0fbc67390fd12f61d343388a2f19da22f467483370ffd3a0621b9155007239fe66b973a9c8b10dc9068e45048e5f3a722c5bb0d5e391273ec6751b9539de0ac81412249391638780390f0243f433a8f2e9c631c3c88349e58e1e00e487e86691f591abe2dd84370072131c13a82770d5e4834a518f2d13ca19a421a8df5930610dc2638063083a5ad48aa92af273a076490e84b10e1a08fc122966b04b6020c168805727be38c473b96d91cf9279673f8e81239e4abc9ce81d9096208fc122966b27bd1abe3578437241a4fd42dd827504ee528c21684852d6a1cac01c84c703b24554957939d2cd6096c2588727045e08fc12282d127ca4f7c3cc86a11bea19a45008d150e9a360a357c437241a4fd4b5a89e50b7609d413b94a30e1e1cac01c84c700c610747948669086a3c9c4c589830f061d8450c88e328d616744ae840f1c4a1afc2cd82c9045e2804b3086eb0d5e39143dd964ea9475b941648781048e3cba906c291086d16ee21b85bb0e56225c9968782a22b20f4bbc506f8e921e0a3acc33b294916ee8378759086e44542dd971b08d256dcb975115ae36561cb3d506fa0de091ca51508d8cba10d494a8e24a0df1d6421b906f211a1ddc41d95f51e59423641d8039098e018c20e870f2e765de433a936114061d840a1946b135a3c9cb1489ef222941be3ac82751e4620ec01c84c70c521474a41806b2a891d668468469086e1d64adb971a8eb342342348897086e131c20e906f2cf65c6cb97887f09ee29049fa805b0eb2119438784ed02c605e413e85450d5a45449068a151dde275c31085f8ae5f3e1c23b8f92ae375434b9784771edd59ee7c084771f1941beac3906f0e4542363bb967b211a10dc01c971b21fa1c3414892aeae3710b421b967b0cba5f0c123908d2e36120cbe297cfa2aa5f2e20182c8af8b225c14b82c50412224c66a940519da228467457c3848e1d6ca61567b8eee59eabdfd6f326964fcab3dd08d086e131cbdf8897086e00e4387973b0cea5c6cb3d89e51e4e3c84263841d0c4214147918f25134e26944c2976527e63b945058ec8af7f3cb433a926b13164a4c3b089a92eb23e947c386212f7d5d6614896b4ae37486c21b567ba0de3c92b2ac31b0d99423621b908d048e4e72aa8c6210a09528e21b939da3264552837c64120dd423621b908d265b453493ac0272141464e20190a785220b22846c2751e5a3c9421684372436120c13b8275112e42343208f1b1e4e1dac43f806b184d423621684372436120c13b8275112e41bc7938f211e36188443f876b1af941bea61914f030a169427d96b500ae156c3058297214d41b633a8669232538ce791846d1e3d38c67188e33064d344e33a932c91130eb497f83a88b7b13bc4ae45bb89da49d22bac83b2ef110deb8d84372daa222221bc7772e363e1cb8d88892daa00e4263906f0e1e16ecb8d8f8920da197439a8a0d11ea01b420e80631d6a13c4501895d140e4a4c21b85bd14122744387906f111216ec01c84c71a2615d47a5506da0da091cb8d906f111200e40ec820b2a1a3db4023908d2caa3d2a836d06d2e363e1c33a906f111216ec01c84c700c6107438787351406281c506929311ea523c0368eb509e225742de8d131f123d2c01c84c720de1c3c33a8735140e4a4ca478a0913a222242bac83d2aa23df48868eef0af615d4a6588ad10fe3e02689c515083a3df46f2910d1efe15ec2ba8cc71dde5d947c086411a2656f49828cfca0db2224a54906ca0df2224837847927394996b3d8245047e528a837c27520de1ddca7c8f28a0df09dc83792651e955c763ef9444a4cb41bc444847704ee3d32837d06f24ca5b367c1808d1d794e7e93685cea4cf09f48a85265a4ca2224b8d972f211b0764b3588890b76131c031841d1d6a3e1c6f28de126f644347698f891efa13c49cf92671efe20ec3149275299e3e042cc908d1ddd499e93381d92cd6100c23484c7083a5b347c093d91dde16acacd8363096204bc94d8462a7b3018c2cf93d9283d5c6e44495f788ee57dab66d71b09e6119423186c10aa6155419382e52d560ec434a885b0f6d4e7e00e95eb289149d641d870f098e018c20e86170b2651aca678a03085e3892933c68523fd41be444906f2daa11dc7c7506fa0de499644482751e4211dc79151ff8d7a5102837c2472e8141b6836847720dd428e9bd9274a10b5d6421a4df3a73e4faa64ecdf51be60c9a444cc9d111216ec39594f90f05420611f828d0591414e2bf88029c4b1c3c3984c9d8b7632740468f890b76222464e8039098e0234b8e905319ae10d44c587611c49417e0468f829c4b38943995053a0a6131cb8e808d08063c8414990a10592074c93350538e561e0a824c5930b8d335e33a86691e51331ea8b84b324c9327666b8c9d0072131c395842d1112331c21a898b0ec216ec83487332146389641e8f4a99af3274395842d1112331c08a91ff0072131c21a898b0ec222242dd840319ae1ccc41796fd25b2341445390a2993b00e4263872b085a22246638435252626a44c587610b763274712906920925efc7ac86332101389664e85bb111200e4263872b085a) (ReplayFast.packedGroup 6 0x377c6f184e9021a3df407e96d31e962e242f494471f125de45188837102e197433180a3277e110aa23c8670c7e1774b478515288e3bba5c4ced31efa03f420f844d2e523e042a48b8928de4a6c43d56d3899a09d46fa88ef1202051c01b82db2fb6030c00a85152442197483556af9eba3c14698c0971d2128069a28f5d2ffa28047848f851d2a3dfc263814f2ffe0a44b6897d92d9e0d540138eef26aa34c448c5355ada64d547c081632d5d5ffe74a8f091efe053c26397ff1e9528067ae97fd1e123e1474a84c7300228047a55801898e0534bffd5d111de34c694993f10efa3e0a500c03f089a1d24bec871f03ba077c90886cd0cba1df4242970f1f061a9c35887df1402339c0f38d30affb3d749a2844d2e3603b474a5471a8e228322bac4c90ae95fee41d8e24aff341649978734afef09cc80957f5867608d2bf9c8450ba1570e74382910b56570abf8c7db05f55fbea129210afdb1fe43724df5806a37d249cc9390e6959de31a80fd0a0a59dcbed4b8f971e515aabfc4fb2afd5fae0aa935124de54c22fcc4e910fe18742a485f8afd30504ae8c0372ba15f9eab4859f2ae64ebabf2c0372f9957263fc95c8971f2e3c4eec91f13b95f8e43f97d6afc34bf44e2578b88e65e2ca19c47528655e2e4c9978aafbf11ccbcc57dd801e58ea567cacf03d62b72be1c66b2f855f6e01d814905b602f2baac0eb0ab959a613b827522d9582616d81f4a443054c16d960900d946262cc948c93ab15240b48b8f0b3e04dc4e989d5122e264cb34811ca2ff45fc8c4846f22f945fe235847922fd48163a794290bd65b728f6d205244211bc8f6520588d611e4902418f89f6063a703c03f2ea91e963d286a69c0b381c7028326afb30a449fe57d7922e274c2fb4d03a03604dc7fc4c7f9a0631fc36c8d04afab04ec88d57d382f2071abe8c7b50f521ceabe7c40f0c8a074285bd0b70282056486057cb8e3a223ab4cc0a12d3153eea7d80ceaf9334bc60f80bb1ad95f162fe8558af8709d43878a30abe7216caf957a3874604ba968c7a325a15dfe1c48be8acc30bac1d4534fa69e071a4f2c9e52cc23b1a886d10d029e04d477956f5adea3ba409d8eccaedf1f7429c87b10d4d5d3611f8e748337066c097573b804a033ab5bc6332d6d5c1e147823eadcb09f4be5823f848a08fc19355df851e577ab6cc0272cd55b362cc85ce839f4fac4c4926d1206149cb7580a12eb6058c0e780be886710d4219865d0a2a44eab5cc87f1af95a5e63d81eb198159ee057812eacd30034a0e566193ca054c78155c386c6570a738c5ab06c60eb4097885b10da00ac0578e7104c15866a7393ccabcb4c14b0c81d090eb1f3c43a5543adce3e5c3108f9ea94b18cc3168f8aa94750243db543f89aa510c2f28857287d513e0468de4a70b0564b83883f27514dee25b85e4a15f138c8575319848e1a449b550a381da473c8515315851e59a290ec6912b5d432e8658eaea20f441cb66521190de13543a3520d811a3c228f7c7a70a71441e883877d01da473e0468f84a21b4c6478651078efa428e0768ebea0db13c42cf816f2a853a0688a92012de53916a02880d0fa208326fac14700d936063d0880c9a2b0b3c169820693cb051c0a68ecc931b20bc7124971a4c220343e985e48ce3011cba6802700ae47ba2ddc2cf24210626149938481db0a2401c84c701da06247848f830cd210d44c589830ec2263c0448eb507a626348518f20880b219c20282eb07610f4e13a8f2129f20a4490d92af1f0e3db4258977320b106260768189051200e41e98e31012e06649968f1483130a2401c818907a655bc4c1898f011a025c754829129f24abc78a84b109c64fd40418f07009e4c521e9c0971e21062613a8289012e3bfa076c2890072131c3388f0913ca37d433885bb1b0203b48498f6d05123c244f2898d1e424dec1238d151f0200e42638063083a06247a5814d00da23acbde96471dde4e1c7bf40ed8ce20a2478489e50072131c6fa8d810ce20a2478489e5131a3c841238d151bc2379407685ba831300e4bbf95ae81db011c95781d904b64dacba08207096a1ca41e9897101da50041748189289d37d6769814700da23bc949910d2905263601c84c724d6263447a806d029a04d40a781471e963bbc7bf97c91da534562dd84fb1b0202146c086710b760a2478489e51a2a3c841238039098e06440c68eef026a01b44779293086a520c32e8515255e076412d936b041212dc3948971008e5e8cb5c4d81852216ea68ac039098e49ac4c688f500da04d44f78eee93cb19c41448f090b7609d413b8f21048e40a414881d904b6051c1aa824720520a447a593171dde028495784b12bca00e4263811b12324a4c21a865d13c932ee31f94ae993f545c25b949a8ce3025c3bb82891e2a16ec01c86712e76197433a8eff048e279614892af0eb65dba338c09704ee09d41448eff1e06091c14892af03b212c412d8083059200741d082068b7719c42dd4945812e3c5a357c08d1d8519c614481988b770a2421bceb501123c2214ec08d1d550a2621b920d27ea5c6c21b932d051210dc90693f50d5e19c47bc8fab1bea5a5a144c6af085a10dc90693f5090a19c42dd8079033e0aac395811520da3ecc68a840f1abe0edc14e8c9f04ae35fc10c8289128a25dc1f883ef06560cdc1b78d2f2bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e76297884297371344212886f244614cc97193fb173312bc2f24b918d3a1344b214b8d848e1a5cad74b8ba4464b8c34b84889713091c90e4013a68a004a5c2c4bd0bce269ca754a31897e18bc4228a01ab9e14124d7c46b08e63d92498ca011e41198e226970f1eb914662cc8eee802714640098e9487a70d0cbbe40138a32004c22686631e120f4c7ae970f11bf03b446ed3d71f090f4e76981471bc23794226804b07a63dfc26791b70d663e1432e870f146209dc14881d904b63d2c1b293410a56210e244844487a73e0c226858f1f0a555401a8ce11e96132c03188171bea0f4c14881d904b64c5c4c883551dde245c99448178e1e107c475881728d613ec7c048178e1e1ac4274841f11e623ac50c898f26fe51ac3a890590b323e0413e804f1dde0634043458f889a163a359c4890b35198e28c86b30cc51afea8680ec8d67543407686738efa3e12331c0130a3247ac7ae459b8096133c22343e1897618bc1f093ea8a33166c28c8e891d0a11ac25d8663134e2614b1f8e968cc713a42d1c5050b3b18d474b459b8a32004c04b846b01da4f5c7894519802611343a485190b3616747488e851d3a1ac4239858f021a3a5c244863501fa2e645ce82572b8e1e0c4698b8d17361b7c5cf459d8a32167400945a188e23a5a2ced1eb1d21166e28c8e888b2b133c8f4804b216219743458731209e537a2c7c48901b1146604b84c1002611347828dc91d8e3714212804b01463c4c8f58f110a323c342678f0b09125e2c22384451e1e14ac27d94972681146623980350982018c2748ce11e060a440ec81e3024a3b8c02791888147146406c40138b1e004c2168a010b2a028c009842d089a0434241846b097610b47428e970c6a03f4ba597bf0a462e6474d8ea3172a18fc29d45959d12028e04b801308d603b425d8f131d8e3c2cbdf80a28027004c2c7cf211dfe025c745458b8cba565a0f2c4bd2c5106f625f9629240215d2061c5a72ce9004eb5781bd018607947638e891e1a055426080131e1611c429086270efa3c44bc596dd1e1e269c27d89c70b9216441efc71f28210b6674d887d1d0e13ec0c6860e83cb004c04b8e851d323a5c0a5862f01fa04345c5877f0c95030eb5781bd01863a14744801309a211343a4810d1d2e11c407e81e510de1df474e84890d622e74ae386c50e361d1a0f2ce851d123a5c07e8471021a004c22683df1d1d030eb5781bd0026025c26084251e161df4788978b2afe3c3a051c77f1e2d004e00980a31d123a1474f8dad1b623a640618e9683c70d8ca4d825b09624e82061c62f029612fc01d84e908e203f42908505134e26944d489c711fe263c4df85d10b9202fc061858f108220cc41d8595001a0b6422c90590ffe1accbb340a393ca13042748275012e3b1c7858f0d08e2189c9a493508027133c2cd8e891d0a3a7c00980a31d2d059e43f8bea81473a3c25f803b09d2107c238863501fa14144d389a511fe245c05195c30522019c09980a128ae02f474d81e309f65dcc46e40a389d212fc23886350a0a26a44df89a7268603f47478db11b5a16e4bbc882f01463a1cb3985150b161524b7b8e9a814712fc27484710c6a14144d3934328da19cc3319779135e24c447f89a501fa00ec20f806702660284aa780bd102e168416c81e52c9e114c46e805500a6059c46f40139b6236b42dc8e9704e612fc274841f08e218d4b3b8505001a004c4d389a52686481c4c7977928da205ca0e88430cc6028a2cdc4cf0d7e27945c48275098200dc03184e9083e0aac04b8f0b1b8e370c23885a30a2a2e1409d8ee313de3c3c30d85492ad2269c4d289a9268624cc903898f0b3a26fca36859b283a162c33186730f2e003c02a80ff016a25040f7943304752e162388dc31b8e09d4387836f098200dc03185b909d2107c9b0806d146220bc47588ed0cc619ccaa789a7102e5bcc282964f0c221684b478ee28b47130413a80971e1611c4387806309d2107c2d1813b29ba3b8cb3989ef2f8d168e6e18dc704ea1c3c1b784c1006e018c2dc936100da28c441788eb11da198c33996732a9e269c77188172de6168a35fc6bf13cb025c78946bf93ca130401b806309d2107c387827526c201b441788f311d61d8450c954f28da1afc40b86630ce62e145c4c0971d8d2e162c88037098201b447689a711de240426785b9012e3c2c6e18f0308e20b6cab485050146184431bd2f7018106f6b57844d037a18dc7c2492f86aa04c241bc68f088518de74a8f091da6051c0868f7d01fa1df47c184892aaa2e121efc2db07be14663be848887bf13445c882fb0d321f8422141bd9e123a547698147006e018c6ef8de309d2107c38784cd04ea37d447988eb11de23c43b0937f120224bc2c896d30b72133c9df8469021a3df407e8cbb1e962e24a2385e91f125de431b8a31105e20dc40b8663014602f405f82d903ca145428c88dd2ce61e5c02a80531dde258c0b3c3df02ce06f265dc4cd04ea37d4477890111d6263c01b84e92bfe3e2407e97db001a028422b941d1dde15147c0818d19755b4e7698e951e12133413a8df511e625cc475870f028e018c7bf946b0b323e0477784fb031a5b4c14883632252021ab69cf4b108a0b6c9d8835507394efe26785b900c6133420f8ed31e1209d46fa88eb26fe1644477890111e61d843878147006e) (q (ReplayFast.packedGroup 6 0x454e2568082a28f016c27b8464a22b010494787b489a7134c94650fd85a20b540bc81289bef2e4c6fb47b58f421ed416782d50a72035a87bc86f0bc1416601e8dbca0530b4c16a84272bd937d616882cf1b8d3726268868f08fe111a6e3c4030751371616982d12829370e8a38dc31b6e02446e24dc39b9e4d146e280971b5d35fe3d987a105a60b3c0219285173a1a841074b9d80862e726b1c46b2145327e01d960883130b4c1688188973b091c68a4b9385a60b44a994b9185a60b3ca3a483789a211fc41b4a31a596375a500c477255527f62d596ca935f03441a180d69263132c26391d891bf1a34a0c48dd91ba11dc23e8f6491bb3d7c23c8f8e902f5fdc7ff4807adc23d3a373c1512fe51afe14890928d2b133413b9114880b004c202921b0b1d19c623f859a8caf4f742f245e78cae1b1a2cec7df0f6d0d4e40383528b371a5c2cd458f812e3a4a22cc14b203d1016009921b1ed90636a3d82de80274d14009418b8c4e1412009c00b002611347848e891b9237140c58f11031a012422c858f1dfe101478984d12c865b441b28b9d28f1101623986b1098213a413a866b28da280c5038761131e270c4d694290dca1014282458f831a062c0058013089a163c005844d002611640c68b8b1e1a062c7848f11083e0a44b5f9741262e19741178ee32fbe5d7c4fe4459831a002c784818b1e2211cc3588e890982004c2748f030b3a3bfc34a8f0d02b21164ae88f1311da269c282877f2dbd16767848f1108e61ac422686951e1a11642c7cb911e25116626084e904ee338442280012ef24cbc22c418d801611347848e891e0a0634789818b00723c4423986b109824f5c77f967127e219bc4c5898311c6263c3729429080b15ac785418b80163a2478484c10026107c226818b080a3c145c6877d1dfe3c4c01b827519763c341488c9f1dc64434baf95288a33189c7854405a2be03b4202418b80163c0c0c584058efa3c4a0c5c00b1d123c242608013089a09dc0c68f050092101432e869728da3bfc506803711ea3384bf48f0d1dc614cc0c5440589d24b8c7868f0b108a11c43138a00831b457c076418b81524e1ca308a5680174d14009818b0016063423880971d2d0636234844d1d2a063416cd5551f050636024818d1f0a1344b20418d831a09d435f8f20831b1c3c9118f7f029e132c031841f031a1a5c79080370b39063638792231efe053c2658063009213a420f844708923df425284a90a2a18ac0c68f4b171a3c8401b806d11d6545c28c937e831b132c0318de5108a533c2e885930b32273c7c08eef11ea0634ae88f21010a5b241238295052e19c2005c18b002610142c78097089a36cc6d78e9d0d621a5474c862f097a5b744d389ad134a245c50c898f20b250a4005800d0a8a0b6474f84d12da25f64b2183550056179c74385992ee9179e1b585e70a5e51e22f3c36b296a51e216cc4bd09d2107c38792072ebe1d3c2f3859105b1163e04b858e8d7f1a5c2d1c24721ed163e2c785a28cc7164427d94108b1f13a42c78e99097a18bc20f8505134a5d7c7438dc71d1e28c413991eb1d15163e29992e3099e197434786830d26025c6d98daf1d2e3a7c82786350e1e12fc28289a726861cc441785e4880b062c009844d0e923a546f28de1080a3e0c34a8f7f029e198c7c2858f09a23c84b2195c70d0e1a6435f82711e960a44b6897d92d9e0d541b2802b004e3bbc3db93550a5e24644c994290a8a144c25780828d7f1ac45f24663829e132c35880b309d21c3c3318f210d7e09dc7a590292d7e0a440ec822f0cba327c12d86e71dde0d5499589fc8d7f132c03188170e1e053c35884e900da000482c948d132e164c2cc8a191f023bbc3a884fb031a52f234ac44d0ce7122491144059d2a062c00984051efe053c8f58f210ce6198e01b84cb00c6107c38782750b3b01b4475937f2c8e16645c98f80880b062c65d8012831716740c589af0cc5062e2ce818b080a025c7488e9d1d3212ec31796dd134e26944c2898f27e25a4474580012ade4f5c74f459d889a16749598097089a1674b8d8f5c8b3b10146988405012e062c20280130b3a3a2c74c86951d1e18bc01f84bb0522327c74385990272549428e8e968d2b370c2d1c77d1d3d167669884e9083e025c25d8247008e3a64317877d1d3e1c3c28289a7134a4d0c4c2975f1d0e167474795af2d8a1974b9a459d908a358c39844059d2a24c446f8f5c83171afc0c589af080a34c44d780971d163a7401f859d2ce11016009818b0d7e025c3a48e9d0d624f5c226804704ae3a7474884851d3e1e0c3348d7f0b46101474745a386de0a44a7292af09561c9c35092a110be17920c5c0130d7e1df40c580971d3d062e274844d0316237434a85a301da09d478e45a3897e3a44745926b252626a42d14dc38d2a09dc1398e8a8d2b025c7488e071d15062e123974103163d1c747846b01d9062e22688dd048e011c0ec820705d20a449578729096a12c468a825b26d61a543428dc304ee36cc3db80ab280201640c591529b87091c0238d1526d6197425f870f09d21cd404b8a031b663a444c78dc32e8e43f246ec09725651afe74a89310d7e3d7212bc2572b8e196410546bf8d7e23726e3c291193d370e02381d9048e4abca7282070e521c9c17887b70a5a500a65dd2230dfa4b8a5cfc0ab01ad) (ReplayFast.packedGroup 6 0x38640a88e1087330e6472b814d1c7d0e660a781591c6d00161e481d9038a06fcbde80c9018a00141cc8bb3125a432c2f6896f0b764e0c70d496f9ea258bc0e281bf270e25bca7f8823270640f481f90450c4e40ca822ca8d1876535c4228227256241121ccc3c92f3e0e649ac85baa19700140df97bd018a03241a183c9219616ec96894ff274a36ca865c0052c5e07140df97bd270e07644b793831d323a1c619c1451d1d0016b1781c5037e5ef49c380c50192076403490cb18665df49ac8399000a28844b7d7f325490e66a65839926e653fa002d7bd2c5e07140df9387186600147cb4399a99657ba002c4cb2c5e07140df97bd219630ccbbe832306aa0f7416b82cf2cb20e648ad896f000a00e49278f6327a63bd4a2692a4acb307140df97bd219630ccbbe81d904d65fcc95294ff2cb20a3479e57f3896612dca6b8227255d5df61e485bb2f3e37c2619c1c5037e17a45d9892d0bda01ac62c4bb3af7a06fc1e487f12efa16ea2f6cbb30bda30cc2f88c3c8bdb17bc2f68c3497672ed45d985eb1779432e7a583c9219637542dd50cb837e026479890cb2fd7016414a807ea70f4e1c2f09523904653fa95dd52320a141d683a9087a57602648435075a016466c0469074afb7016403f57c78992133480f51bba37609b41379012af7b0d0c08857bb908a055cbdbc527185d5eae5f08be90b7e2f7abbec0c9018a4d642af87ad0a1e4a94a7f57798686042a496c3c9067e0b3c3f693e50b760774abd892caca35004b5354d7819259424b3c21f29ad251e4b283c0850f0ef4158828706ae259c4a35395897e4e52bbac87b039207341a492acaee71514a9557678c5220ec9e553a990764ea2bb0d44900615d6e2638434aeaf130c0e7495f92be52e44ae876113061cc42df843094a70a4c52956278ae6589aa6bc21b0061442e36484ab00e516262a4861d0b11418e10e82a89293012c0ec92af2cb212ac3939341197e1edc3f0820e850b252414241cf827e073a82dc0931d5d07de25594d682d7418c885816b20b507c638f825e800f07dc00381f0ae9720ac9e649d589ce27526b4d13d0cd644ca243c427084a121a69acd3506e235a2ba3c5fd28dd16de3d887ab0b6d5cfe3cd87ab0d515ce63d8879d0a715cd607397298bfe065ab92d70d1ec95c3e370964d83d63ca24d8c425292a26c2ab2c8570e7a21a4b265563809251e42234dc980923722a95d3bd13ba5a2aa6fc46d09d54b0698d952b2da516ce2da85b3237d3486ab1933c9a03085415a823a99f30d04b0d4cf7843a537a425c84b0f1e213a1f9c2cf06820c9a1f7c3bf25810bf61f982fd07dd31861c983811a41185e2f492190c2d316662c8cf718b617c46804c5999f231642f58c6099f317b42f78cf89a4b0dcc1c683851a4940267aa9565174a4022b3ac4d92ce950662679418ae0b053c0a390e4ae03130cbdb54bd914252f2a15c4d52855280625d8a00adf31324bfd400b833e002ab7bc4cb2fd54d2623b9348adc3107cbde56d389865d6ab67c4bf28d95b1e25f9778ad8b130cbd556af81325eeab1fc0992e4953ae25e94ea8c47067c31152aba34a4aaa965c6412d5d24f6054893c9aff4a646bf516d8f9a45b21e0c3c12595517e2d6945e92631304498546588ee58fa91bc725246d4f7627d9700a66b130c99a538b81e64f72077c0ef28c938e66e18e38a42f13b490b51fb80ce4e2a2ecc5d923f5567e25e959e8eab13b43aa55b389da56caadac6cf2b695236274948ca90312dca4050158c5614742618599202a5494bb089c4acbf12f4313965ea0e705bc2cf861b20e5295e2d580490a664e1c95381c114ad5abe2d29504ad2313f415282a727bd4dfe20f937e91bf1a0446f567781564d02b3ac71f00e612e4010812704c159763d886a2ac9f1ec43ce853cac8349dcb24934cac530764b0c558d8ebe5632b04c1c9039a0d2408853dd8bfa4f72af6c83b108a3d620e7c03d039d573e167834126ad49c60aa927126a1570e045904cab5f5014067553382b257426adc26b1ab54c26aee93090d621c3c2748750aa531d8c1ec888e97530cb48f74ba597522e92a91c08b21c1545e0aa97c2a323099c1379190aa1b52d47b354df87ae5a8aa5ec899113e35a2880d22723ca149c88050dfa33a46b429390dea96f0b041a3973291130c341fb83d1111152d613a826f22c9526e7b3900b04d23ffa127c2c3049d1d960408085003a089c916975d27bd179e3b282290bcd51d6a5884eaa857218ca155461a77e223aa2bc5b1084e5972a23d4bb2a0d5066299967ca8071c7c39386a2a7f71c3c9f8c4c92d8d21ee0be887aa797132cb8253bf89aa52da9d0c1d92e7d41ce2778549279641ca46bc8d710194d564539756a3df0b7ca3d8238a2db0cbc05c82e293ef1f9c32689f69c5738ac135826722d938ae8ca827122c92ffe3cc91ee97f3050c71548b38282054c82345298a5222cc5ff8bf906e62fea5ffc38506f22ffa9a4c4bb2e71484e02382eb041d03a607380e90101452e80c8fcd027e3f7a30bc617244e185490946178c2e188490549818642548a443c5a5110e452c4c050cf884a133ca76504181060f5c0404ff9a082433c7fc5041a69241040a39102a693052c0a78fd6a597206c1ab52ab89ee5be290ec51101de02c28c4c7d31019457e16982d104b52e4602582471721))) (q (ReplayFast.packedGroup 6 0x442c131840b03ee2fe21fec19b000a58bc1a183cb082216ec0e281bf0f320bdc06483fd004e0f2c2dd879905ee58e417a8c7f2216102c5fc85e103ee5862205d79f0fe236a21fec34303360f2c20885bb0f320bdc00281bf2c72032417a81c52f3e1fc463f962f221610e46d18bf90bda1eac73c425f8796089c2dd419b8c2e102c65c819b04be58bc1a182c71b56122c1fe86fd0bc21d6cb0d425f881612ac00283431b4a5ef43cc834304be0fec064800518f90ff626d877d0915066e12f83fb033635521fdc343018a0ff20cdc40b095632e40cd80050686009c8fe811307f638642dd822704c538663f887ed26ee36a62f68df09aab102c2558005068635543cc8da58d920bd263ecc7d02253556002840b0c2e10eca1e8c7d87f631f42dd4cb7837e064a65ac38117c11d666248be917ee07a43ac440b881658bc1a186172f7a0bd43cc96a7269a044c24183fb1c6e07742dd4c7d851a0774aea826291af300c605857718091eae5439347151215942b08a9111ae2a3221cc1d929ad102e00282c52b29097e002834304be102cb1c425f8686043c1a182f70fbe1e64af18005059e0fec0df8cb48337066c0028343059e097c21c8dab0f56578c17b8c7d196e3fe43cc87df07f632d611f8e108f5710e400280c52c7242cc09781bf0952355221ccdab0336097c65a81c5081e185cb178da50fbe10e43d54da58336097c65a81c518a6032430b962f091642c43d5cda50f563d4a6d2cda92035314e1e9895684bf36ac0028c530c2e1bf43c093b31c223694162962f197207dc12f4cb7868632da708d639025239d4af14daba70601bc06495e29b4b0d0c0028781276636941628fbd07f616ec0ee825a9b533a646d3c1451d0d36963cc82f505ee4e0cb1c8bf99b4a369c5fc8e569b4f05640a08e2e9b4b0c8c18f8e191c0a05147084da3894e12cc2ef4c53800a58bc1a182cf048e33e4af182f5180e03243cc85e100de314c9184d6982863ba24abc9571ad242dc0aa97d49ad3255c8a54d558686043c0028343059e03149468c53073230042dd4759842a1d6268fc2152fea0cec3df920e9767004c78348179d063a540488e888c2f0d0c30b8005058a565417a47ab8282056489846178336185c7a986170f321f543ef97bd0f361e7c16383430f021ddc38581131e963d649d980c900de07141fd85bb111e3d3436082252fd618cc9ae8bb31519185e3cc87b90fb61f543ef8da32f7a0324037962f08920bc4062879b0f3e0b1c162819b000a0d0c16787ab18a616ec6008fbd102e07140df840f0eee1c2c360888f044a4d743048a210c2e31641bf8b16980358e409781bf1802064a40bc7b90fb61f543ef8da32f7a0bc40cd80052c5e032422482c5058e01bc68f87ab85561eac6b48d5503e2205a6d1d62f0fb60b14002825f09564dea6b4c96f085e354a40bcf672cd2205a6aacbdf17ce2f545df857b25f5354e5ef8c03070230ba68fcf991dee05147a94d0391ba5b5265cc1c5287932de1e981c5021d32d665a8d031fd932d665a911d029a443a65ac141026a44f2659ccb31c423d52659c83f107a479a612cc19184a16fc60e4c01895e5bea3d5cc2518020e045ee4193879a064a21cc5e125ce1eac2d484390bbd32c630485ed1ea132b665686d70dc62f32656cbc50db23082650c5e50c95324e289882d0f6d321621287410d4131fe3f683cf0b7531f60df9778850f117c03092030d95066e162819a84530f2c3f782290b75066e14380052b29064e0cd819298a70f341fd96391f7931166118bcf0db63112603c1c50225255e60389571f8a05147ea4957827a255a603c153216d2f0e6038bc317a20e045df4c078c12288462c839706fe325a5d9c6091e963d44a538c5900d63eda496cbc50dbe308a24bcc7f19410ff617b879f01610a1e1a182f50f3a1e64af180c501925874afd96a70d9e00141678bb30b760ff41e683cf079604a424b8c7d125a01bc60382871aa630fc6d18da51b4e0dfc44c8f58850f314c36c8c93179632146588cb310320dfc10c874d050d314e6aa8dab195e310468f8da910320dfc3a68217050d301e6038f59195a1b543688bcf192a314c03581191fbd32b665686df196e226465c4cad988a32d403581e91ff931fe63f86d30dc21b7465a4c7f98fe1b5c36d8cae98ff32b43718da298fb0d0c3678252892f0d0c36782532bc603141e6812906860bd43ce80c92c3a57ecb5386cf2c5e125c496ca530d8d125e1fd86cf00de31fc496903d092e3d543358d691ffa04d48884497a276125c325901720323fc43158c7ca07b2f9c3688be49767001416291292bc600145d981dd29ad24b681e86d10dbe24b281ecd0d17ce0e0c6684c7d98fa1b7c67e4d57988a1b545e74c07980e0e041cb8bc30dbe302a603cc0706fe2f4436f8c48980f355c36a8c968337066c094496f9886301c1c08be2844b08944b74bb3805e12d45d982c104c52ece017802917660b141164bb3845212d40178262800b0f2400295e306860bd43cc85bb0f360774a7f80c501922ecc20881bf274a4a9425994d700b246a271bc343059e109ca2494d697670f241a1800505ea1e643cd94ff1766578a70dc5c50b862d2a5d9c5bb03ba0a34a1e81bf254a12dc12e496f8456535a092c1dd00b20492496cbcd19020e5c65b4005800a50f21ccc3991c12) (q (ReplayFast.packedGroup 6 0x2064690963282db0d0c0cd80610636104c44b8411037e0714002962f04560fec1fe816d18062ec46148c2d178e1eecb158a2b267258044618c3082db0d0c0cd8061063610440e283fd07f608ac20981bf04260c8c00288c302d90d6e4f0863882db20bc72b88972c5e05b45d78c0f180a235c60583c717a905b64178e57033e0b3440c816d176a30e461e8bc9077e1f8c19d962b1456259499c895906b622120b6c819105e05b45dc8c4b2c0229344f68ffd248905b62df8819105e395cb1785e1059e1f8c2bb87fd145a28d451b89ed13c6491431c83810bd217b45e9833b08722ef4ad4923302da1e7c3d88511212244aa21cc5ef17590ff61fd822b0686066c030831b082206fc0e28413000a58bc4678c0d185e395c4618bd887f70d0c0cd80610636104c19180052c5e1f54afd88bf11960bdc0eb80c905e2016403791a884571b3c407822b0686066c030831b082206fc0e284132c5e0fec11497db119e36ac2f0845d08b62f045e88bab178e16fc2bb807b214908ae36783430336018418d841306460014b1787df2d4e07f410282f7018a203c9ac88c3119e0bc41158489188901864b786cf101e25bc0cd8e2f00c10a1e547803083572a1401840619aa625bc367861708720f3418f83fd033658bc1678e370bc201847a68dab125a0fec143807f08ba116c5e08bd117562f1c45285bf00f606ac856936520c9116e36f8c4317e62edc61585bf00f6116a22ecc2d18922fd47db8bcf0b7e116e15a907887f70fec6ab8c4087f70fec5e586d117990fee36c86df187d01866c8881f1aa658bc0cd8e370bc225bc36783fb0c2e10e41e6831f07fa31fc00283432d4e3d6422f85131fbe116c042806108ba32c47fe8bc30db23024623838117c9116e22d848527761e1a7efc3430fbe0bdcb5381fd2c5e0bc2289c3432d4e36441fd8439079a0c7c1fe8c7f2c5e144c7ef9401095a579a7efd20300c1144e3ef82cf084e13d43b684b7204e500422e851288bf49f4213845f2ca13d660cd896f0d9e207c30b8439079a0ff4622927d212646a2717c6cf253d354e0cd92f912de1b3c30b88cf1aa61d043c64d53ac5e1b3c1a182551e9a24b42458a490f19313674496af2c7e44d24b7c19b12de207c21c83cd07fa00141a1961b23520214258936e97ab17bc5ea4bed985222946164beb8f7a1f246164bd58ffa2f545158c0d2672583a5e9cbd30bde2eaa5eccc4d185e3fe461d8bd518912926268934c86b705b41ad496f903e185c21c83cd07fa31fc0cd800512de3d645248e372c5e354c3e485e11fda2fb42df8e2f175a2fac5ec85ef17aa406c5f34e2f8e5e07c48d84bed981a31347fc8bd520363122524c00507fa185c40f819b18fe3d645f682b114912f562bb889f1c5d29264b7962f000a185c40f819b18fe0ff47ac8d530f9210e41e683b3175a2f547fe8a491c6e2f82524cbe917d622642f7857714913d66b17901b20122fa45ef8beb17b22f9c40c88991eb2251c51e92451fbd40260f8959520112f561a18bd5056a2efc382825492df185c1fe819b000a25bc80b501bab2a57ea80bcf310686405c5f982b117c525be30b83fd000a0d0c4b79017ab2a5a9a7fecc0b18920e045f34fdf91b22f825f6cbed17ee0e045ea4e578f7e1f146244a4997d22fac5f3960f14921ff265ad2eb17e30cec10a8238903f207c26b928f1cad2eee19d8d84903f2eec1fe83432c361f6c94c8879103e4aba5ddc61708720f3418f83fd18fe066c002962f1fbe105c0e28bbb280a235c5f88cb5189215dc61d4cb5a80a3ff461e8c39113232d47ac4ffd8aee16fc5dc8c4b1f6e226c2f790ad2d6a48aa5ddc417038a58bc5dd8bf1985230bc618889b1aa63d625ddc417038a2eeca028bf1189231345fb8c3b1ff2227c03d92292d6a42a25f8d405250a3ff461e8bf1187201ec44c90a922025e74a4e87889ffb16fc91388a51136312a5ddcbbd17762ed444d85bf244d3fe661d8bbb0bde31327f6cc05196a30ea7efc343059e10e418f9365022532b67a6892c988b32b46224fb7977201ec5fa4f4d9e9a1b84a0b4f4d98821b8c5e54e57a52e578a6c8c439079a00149988d909c6f0714a1c4e2f8ffa2924896492d925a307a6d5cc39186e1b7c5e44d9187fa001421c83cd2c724dbcaf146178686301c30b4b99894a2e62311d2250c46186c8ac4d8d9b1a17042e18d909b1b36342e28d989927076c3db42f185e2031406482cf29ae5ee425984b5268e324a6d3cda71d31185e21c83cd07fa066c002861707a6578c6d5804300e212942548085025a30567178e371e9a305472b809321e93d3684180931e95395e60a813d0126449271bcf3121c204f488b4e2f9c3238bc0498f3102ae051485a4e2f982a412c09f90549c333d2c0ab8145217936ae6298129025a00ac25b82629b4f369c0458f3102a643826d3d05102a6420a30bc439079a0ff40cd8005068658e430b8d691b4e36a67798e9902823d3a6d3d29d094a021479d8da59d72024c7bf4d699ad24a7425280851b4a05147738eef01263a9a6d2cf3120b63d2a6b4cda51ad23a3a6d2c1591b4d35567988159028a3f7263ecca70b8a32aa5fcc577114a489a510c4a50952182a3d5ca211ea1185eb1791c3010a136e94791a888730ff463f819b000a58bc1a184110b7607140df879905ea0bdc064963903b2) (ReplayFast.packedGroup 6 0x78402695db0885066e0648005074e04941fc843700b20e841a18223004200740358c2500d20b3c0cd82f904b609843cc83cb0452126c25884ab0b761194221907522fe0874385419b80c218340ff84db05763d047658f330e5e5eda092c3430336117402c8005101a099c13a8e7b2362100c1fa91610b760224146812521552036034845d00b200141d08343059e235c288880d04de3e6a406ce4f117e1b24aca85ef8e4a0f2c10e849b05511446288916886ff0dfc22445edac7e5abc79b4513903e3cea21bc7d5000a0d0c289880c87f300141d083430bda1fac3ea880d080e0fe408785ef0b76031411342f1800a100c1a1810b018a0fd41d082cf102e0bc46d985ba85e30c8c60082f12fd506660cc843685e332dc0cb84fb05e1235e00284030686042c175845d1e49207e04c8f7e8c2f185c68e85c11a35185e2e285c31a3117be1a1837e8bdb117400283a7068617bc2f68c070226117c2018f3a8bdb17bc2f6881f0c2d22fe8d8827526d645a240fc45d038a192a30bc3430c2e044a030cd8d00c1185e1a184ef033601ba277c00507ee06fc20183a10686044406480c5044e31fc2dd840b00d6383a113c4ef03ba089c12d45ef8bda117402c800507420e9c1a182ab287a07140df811101920bacb1c806f0bde144415d907b09b517be22f86170bde316c62b8c5f17f2317230bccd3199a332c5fc8cd088bf5eac30b845f19fd185e2e285c319dd17be779811917be2f9c5f08bf917d1136e2f784db0b8616fc5e345ef995232ac2e08bd08a23464428845ed800a0d0c289c407022514468218269200d13be0ee95d504c1136e63e8bc888bf170467a4095812a025c726445d997200141d395a70bc1116e0b79700887313bc9ec421b9c12383c04d8e1680b3016463f8005074e50f40e281bf07ee50dc10d85bb0fe237c42f68c5900d636ca1bfc0c9021d0166002834300b2100c08942f186465bea111c403021d016600283a704565aa41d08343286e044406480c505e232dc02c822285e35aa410f91a885433f5487a809921c1088e18d8323044504d68ae903f026a44ba120cfd31fce40ea115c4a7096a1d1a111c22301050896268844a843f0164040421bad522884b5d860a83370324088416d838a236420c4061988630ac2df8c36800b0d0c002819b00c20c6c20881c5037e05b411281112c5e178410e821b043e0d0c05980c9018a58e411582411ad200c4253928d1b5109064b39347150e29d454a8a8d15222a2472b85bf0aee0384150422babf60904407422580c20d0c0cd831b03af233c209416d8686066c030831b082206fc0e28323000a58bc0b682252c364be40eb80c9018a0bc41bf937d251a08ac25389b286ff58e46aa8f3b1b4646a402c803085e30c6c20881bf2c720c6c19182f1044e088c25684a701024a348d442f1afb635a426d8da4844b05b41a1819b00c20c6c20881bf038a0014b1785e1044a1f54afd88bf05ee58e41bf82f12fb635a46d242f183ae0c8c11382f086ff0d0c0cd8061063610440eb81c52c5e17840df8323000a0bc412f822bac7235a479d42258686066c030831b08220714b1785e102da104c44b81bf033e0014115822506fe35446ac8c69192e17042bb8bbb1e7628ac51a92b913c655c431c863d0bd217bc21c437f82da066c00285c506fe325479d82bb19a10dfe0b685c50686066c030831b0826225c20881bf038a067c002837f1922313c2bb845b1186326222dc8150bde0f1c4ef437f8b8a0d0c0cd8061063610440e2800506fe3cec15d8ccc86ff00140cd834300c20c6c2098411033e07140df85c506fe225c2bb8bbb145628d495c89e32ae218f431c85e90bde46b41a1819b00c20c6c2098411037e001421cc0931186353cbaa8a4121490dfe44b8c670aee2eec51a89e30c7a18e42f488c318d617ac6329755235a290404990a4844b08ac1a1819b00c20c6c20881c52c5e17840b682250b8a11721acc3bf06b10896166822b0686066c030831b0826225c20881bf038a084c1bf8d9d19562d9c63a87e30f7e0cec1df97bd044a366c36c962b145628cc4fa8959127e03846cb843905ea078411c44398f3e1f7c2ad8d99089a568a1bfc22b0686066c030831b08220714b1785e102da06fc002843906fe116caf182f703ae1f7c1058e110086314a22dc5c12c72446c8e681190aee31da21cc3430336018418d8411037e317c0b6822b023200140cd834300c20c6c20881bf038a58bc2f085c1087258e47794439800a066c1a18061063610440df81c52c5e17842e095e30872314c942929922420a7c60a44398b8204a4096801f004a12bc254808100e2369a115c16d0686066c030831b082610440df81c5000a58bc1158d8f1a9631cc08c843906fe33d221cc8971186364cb008a512a0108ae1a1819b00c20c6c20881c52c5e17840b680050456329c6a183831e620aec677422b82da0d0c0cd80610636104c44b8411037e0014b1785c3045631c46a483bf02320e0c40c933d223625b4b1c8a4705ee1ee41fd422b82da170c1a1819b00c20c6c2098897082206fc002962f0f7608ac21c86df0db2116c22ec3831e9d116eb178343162635146a387df044a0bda21cc7bb0b86225c0df962b145628b499c89ed07f6318c4618d4d07fb17bc1e3960e87f70e0cb19422b98a2323c1df81190706)))) (q (q (ReplayFast.packedGroup 6 0x268ea668a0892df1c3c23a97f88bb314c42ec496d8072050c2cc9524925b1344024822528be0162488c48b29d102b6056974c9217012438f93c709a21a3c22382250e8e14bc37a88592f0d16f603285bc91af011c9d0480b8696202a1ebc3d7277122fe1eb974291231f1c1c482de90931f4cb31481fa2da242c651463b836e140c31d481783720eec4518103110a4ce448447fd81be04123eac8bb074e104a3d9c7d52bf91ebe3ea834505f11eb63de8587100503d607a922e8f431f2c0f58d2704711d2e42296c6892715242508493093211c430d87a113ae17cc3a59569296211523d0c471092626acab4460389ca138c7e144ef8bb614e226dc70f09e2268a18cc24704110c5635697a885ab0a448af42d3838602020c4c18909b50b46021910a831337846fb82d103120b4c1398dca85a7370c6fa8dd285a30b445ce8b911bee37846d78dd70512370a168cb930f661e8416982d1059e0b5435087ad04110b5616982d10ff9089e02d84f72f0906266fb8189102e376a0c4c1891bc211c46f3418989b6089c18c86030f020c543d78189111e13bc40f88491bc20b546ed4849903e136c1138319062a1ebc0c48781111e1b3c16882cf08fe4fd48a382c3058a1bcc3768c7b1992330466a8ced19d233940f5837111424b3216acdff083e06f46f484bf1b861c3c16782d521e227f4ac188471b5e372c6de8ded2fca36fa423c4fb0c8206149c9481f89de136c1138603102e207c6eb8013108e11ac6f048478512381c9a28e0a903f39ac72c8e471462381a40bc4db2436089a3d4c4f700b653a437a846689df136c18c8b9d1722180c11384ef1bae0a246d744ef880a38e218cc317062a0c2c18c8c9d0312089c6f08dc309de06243d486030912376c239925089df0c6402d84f709dd1ff602587fc901b1b54b2647fd9a2a1eb6161825a844f378430184db0f661e846fb87ad044e44546bf86170ffa1e04ac08dd720b239fa3fecdc31afe44546fa8dd71bee39f46fb872b0f421ebc43982cf1b96374c6ff8dbd107a0b6c69b47ada50a089a3acc0512c75180e0c48dfa89df561cbe844db9bc2373c26d80931b6d136e6fb872b053e044c9428dd688bf25e417e445d806a4d82205c5c31091086e36b8b6e831306243bc821a844f36dc0468dae8313089c6fb872b03121e32113c7770437373c6f080931b8a36da089cdcf1bc202646d740c988e21412062c60307b603cc44887ad0abd016634c89b0800b0d0c0898059068600149c1806f01924b3a002c005080601641a1811105d6031437f8250818b569c00281bf0806117465c83a70436144c22f806b018a1fb420540c5800a0fdc1a18111018a03241d08226843700141d38cb92b4e117410d8e98844f089c2dd421b88be136c15d84ee812b025410d463d905a4eb230bd3db0d5118363c586910f1117be1e582c50831116619d857b0dc6200a21bc6e325d90fee09c81431c110ac60cc88168337066c7f984591f9d04ce48882b11fd23f540998ff687f313ec10f437f80d64aca114cfe1203e04fc7e74125853e46a202cd5a700b1042e04c8ea2812b025471a80991c750186b92970d2af901661fc810b01921124092805900de01841148e9085e3026c80e4229902e0bc414f406182160324002806f07f60fe422482eb024a01641d381c50806117c03084ef23520dfc114829f0e5e408a1bfce1d1c1a19d4709410b8686042c08742b185624b847e342b1829604e47e2422985760ac426d8229079608742dd42298c2e2fda085c229024a00141d083a70686071420181bf07ee0fec22f80610e5e0dfc085843704d20aec15884db0bde384c7ff85bb043a56522f7c3f7059e19a42f78e031fae08447e445ef87ee0e9c2938c2f1a3604fc10e85bb1c0a5c847064437a0163f2c33a85271ff630bcb90813f1fb90fee002812508ba0e841bf8e988453049422e8059000a0e9cbbc81c508060fec114845f1f350fee1fc953d021508a61fb840307420e9c114837f80de01d401095da8453387482190231fb240442dd852705760ac426d821d0c2e2fba110c4512331066e0cd90eb028e45020cdc14f02aa4322092ccb9000a0e9c092845f086e0fe41d0819b19ca341c6788ccf1a0a33ec5f188a50f8a15ec0d8850307f618f44f18a44833700141d3812508be10dc1fc83a106de0d0c167819b19c62f746648cdf19d633a440c87c9114a15dc4248a43147a28bc4b287fd17760d643688c7b18aa339c1e6923c833700141d3812508be10dc1fc845d07420d0c0cd8229085e0884201837f2282025c8ec422180d2117408582208453117c6778cf5199633cc2c088a50f86543c5178bdf14860fea085c3f906861124221801d0192129408591a9044706fc0404221a33e02648ec419b8d9e1b4c36e86e11a12320c11082c7253d049621b83f900b200141d083a706860b3c092806100d630940cd84490bde10bc1118229058e32b2114c2ab00d630940308f670e5e30ec62485810c19088e03585ef085e112411482228c1b2fac16382c50eb2136a2f7cc29185e300c616858117da1b74423960b2a1d08a6114826f1c961b24aca85ef26d508a68d1809923bd088e111806b045210bca5a9178845330a46178c2d0b021cbc8c7422380d6099c13a91a3085e30a46168581235d066e002806907f20e8401080c90336) (q (ReplayFast.packedGroup 6 0x3b1407c8ef302b23ba405389bf0486174c0de858901321df477345898d02175c17796fd0b11175e2eb86a68d03195404c97d91dcd090e2e98eeb007206f432e84c11b8236fc435885910ca3bf435287b70d023bdc23c8435252602644d48ee703ca090a352cdc11b7e2eec3528eed09ee016c39f850f08c6119c377848a8d4b219477e862d1dd6197426f846b2cde10d22e9c1bd1b8236fc02484d10d1e174c42c94790a5e02ac04c844501ae3b9c17392ab0911174e0de868f09a201246df86a5088a174c05580d705ce122495585888ba71a3c6e08dbf28f2174c27e95b110570d941d646a5837a1a3c77b84c10a5e3bc42e984fb09fa13dc77a8efb2f163bb22e9cdc10d3236fca129479282220ac1d684030b1106f66e08dbf037a5aa4b5e85d31dd65044a698a488ba706f401c85d30b11072e0c281ca8ba736fcb7f877f0ee65bf43be8ee51dfa3bec1738ef70c5a4aac23c96711dd906f66e08dbf176e026477396d1037a0d7491641bdafb25b44015802129f5029e07c8ef302b23ba404c8ee7014e04ec7628ef917c2174c77e87771df606f4778808d1d4e486c35245d381323b9c3c080a782763b1407c8ef302b23ba477c8be11dee174c5f98efd17ea3b942c48ef91b8236fc20182892dfe3bacb3080a7104614dc4384bf5898219ac3998761135a023404c8ea71dce486c1488eed2d6a137c23995511de92fce77b8be117e63b9433587330ec226b404680991d4e3b9c90d82911dda5ad423994eb1de92fce2c482eb1f82101cb3088231b8236fc1448eeb014e14bc42a934103b6484a5f0cdc11b7e09bc13a8ee71dca0a24b5f87291dd64d0429780a68ba703e477981591dd204ec762882f10763bf42e982751f820bac77245d390763bf44178ef70ba619ac77285d7adfe16222e9c5d3140e270c2c4808d1d4e101c77b8779214e486c77d822f2fbe3bb22e9c4c128da3bec04c87791dcd051e1758fc081f3130409d8ec5028e026477385d31df20a2477592e32446506432e84691dea13842eb8efd2aa2269c9a18be10e6620f407c4be19df209dc07cc0f91dd1175e04c8ee705123baca0c8ef5244611a4971865d0a66130432295790bc23ba441782770e661d844d695691de1174e04c8ee70ba61dfc77e45d39dee02647738ef108fa13042e985150a663bac01c95210ee64a4c8e48efa8ba73bdc04c8ee71de218cc23e84d5098237046df967d1dea55a44d389ad130a276c2e98b990bae488c77580390865175ea0d848a8ba73bdc77887f9105e22b443f82438ee63bea0a3c5890efa130409d8ec51df202640358ee70eee0a2477d8ef11dd64b8c91194190cba11a477a96cf240255a209dc0b3028e04ec7718bed2dea3bbc2e985891b8236fc2eb886f1df20a2477589bf0806429c121824b26ae1c1c37f81cd0bb641aa2ebc4030efa175c1d649bf811a3a9a2ebc5d70dd71e0477e45d79df20a2477584cf205a225c96985d7280a5bf22ebcef905123bac2eb84cf205a3bd420187771df621fc5e846a588e23bb22ebc27523d63b922e9c13b01665bd45f681471dc603e4437969b1dea174c20183b1075a1dfc3b992d925a63bf477d887f00d62f422e9c5891ddd03e677780f90b13026477340f99dee3bbc77c8ef108fa130420182891dd61bac29885890b2216942d485d70ba63bd4ab489a51352267c4df80f91dfa5f3c352877911b622540e640f98c36138428a847d112e1fe4b5b96491ace03e46ce889d2f06072a2c4cef905123bac77786eb0a6214ac2678ef71de211f46e08dbf10da3bf4b2486330ff2162477a86411af21e0ca45848890db1914b0245899dee3bbc2608ef108fa55a44d489bf0a2a1fe42c48eed011a486c75346eb9df20a2477584cf08063bdc778847d098255e477e86330ff21bac2ef85e50c8220bc4368ef52ad226b44ed88ad10fe3beca7c90a10042077c35190b08dd7133c23e84c11b8236fc2d285a70b523bd465f95691dca26b433588e3011a1bac5f08ea68b1b1fe42c480b70b192fb60aa813b1de52fae335873297cb14ac827971697c71fc43f784608187030cb5e4be1845e429a2c6c7f90c3a163246fc2891ea91af638f926911be484232dc4cf0b4e16a48df84430a6212bc25b904f0d7a196c013846497b3413c29590272a0d2f5687f8143217d1d1605d82e08e7f1cfc3a284b897a72f4c66d889919b12f4e450889d1a192f466888cdd114e343a46fc5a7095e237a5e7c47d0c4e5b725e6c33f068e08325e5c4b5005e2f261e483cb04c52f1e2538bc3804601ca5e0cbbb04552ef63ec853890a3214442e93ac9777216443593ac9773268489c4bb783ba0a6c9fe4bb58fb60bda5d8c0a10b32149c9f589831312493c481926d2a6d1b0e38f959b0d850c6e3a19388861b0c6c18682548c031804ac74baf88fe14ac8354bad84321d345074b9d8f7a478a5c8c3bf267a05cc24ac49512d52a1610a82b304692946bc68179004a01fa522c59309da533a521c5a52c09257e20e84bd12bd28c69a294e28b67012495284a90b66111a1fac81906b10d862f68e8c814f0bac02497b501ae484cadc80ab014e4d0411f83f506c20ea2176c04b26820bb24f0c51513611ca639483650d91277e23d93f28d871c7c268969503b21a7402596c2832f41040cb405f80be1b0c23249b38c4e26c625e90970a09) (ReplayFast.packedGroup 6 0x4cd2274c8cb1015117e3138d6a8883148c87a440b91ba340c7ae43eb8856471a1d9c29114a10e2e800900308e2401219cce8b01da3caa183c4e926190c161a68588860720743e788b510e508ce3dd88150815063619c87c703ce0634119430181722fd2171c347058e4cfa160c8c72a210ab686382411f8e055c7fb427b904621e213ccaf5114e2bca127c8b72515090612097050e864062120d0c71fe1039e07580e70c1d081619787cb03d61b8417187a112aa0c1c0ffc8e5020107f696a82fc83f31efc82941b987960b0420c41b38f8e079c16f947b055905ce19780b50f8e0e5450f41718ace037c65140e581e65f12063c0c719d903361818238818f36240b98d33018e28dc96e8d651afa22ac6148c2703660af417e40c79aca35f44558337168a36146b780e5174216140dc8801100a1ef43678d8302e23294b0183410402031c066896704a505c619b88010f7a360c3dd8d8b100a1e4c3c787e1059e1f8c36c8d870fde56343288d17076e0acc35583f101be33b44bb8d7512ca14249218c2d0f6d03966b283371afa22ac6c28d6f168a0d0c73780cb02e23294b1680e51b0505c66b28337115636146b780cb2c06360c3de88010ad605c46ba41739b1235946be88ab066e07e40b98d851add05ce6c48d7d1aca22ac0fc955f0ad635d43f8817317421adc3e083370a124aa4b4984f3181e07f4652817101660b84613894f0366117a0b8c34d01d605c408741fd9b12521c36787c105ae0cdc5a28a1d0db2360c6c387dd0ca20624ac687b71a2e16bc1f5897b12a20b7c0f094032c6a12e20fccd651afa28dc96e8d890d6e22ac60581bb05f905ce35b88ab066e1614b0b81b9146a28dc47292dd06020412072c1fd040a03920b8cc0f1aca067c5a28ced1096362419b81711afa22ac1208d33184e07441c582fd12f628bc6c28d6f1cde032c0fc81ff02e5090645583370f820e1417e897b12a228bc1709617100202cc5d0856b247635d20b8c1711aca212c6c4833719da303c0c4819f184e4e0c1c5806b04820bf41f488a707660c141db83b9076a362c68b8c6f1a820b0c0e08f311c1e2e841d28d33147202d43fc8fcb201e556c1084241871607844be894304f105c64258d8902e2360c3de8ced181e35940cf82411a66093c3f087db1ade362c453838d0e5e0bf44bc89ed1862213a127c2411a660d044258d8919da303c6b2819f05ea0be41b780b3184e01ac1278d41074a362c45382fd12f625e448689210ca605842e28d6e849f33b41208d3306820bd417c8c2700d602cc1b7884b1b1205c46c187bd1aca0cdc607819f076a0fa44bd8979145e2434490865302b635bc08c8c6f03822e8482986cf0da255d46c3424182e2360c6b2884b1b120cdc6768c0f033e0e1491a81ed129e25e41f483b70772345c63782c30382309c5d0806b016a3fec9d390d282e335944258d89181e33b46128c3712f6093c69986ff0f820cdc4a882e1016630ec4be8943184e01ac05d8d6f0fba05c479882410d461954b278645227d0906395827a82e335941278d33109636243e08337181e33b46128c3712f625441708c27016a2e840e08c6f07720d3405d8d6f0fba01ac0598c3b12f224844bb89250312067c5a283b1075230bc29d853d250a11043d385090a1a142c6ba812b048205c409f8173004e096403f8d1700f63efa0b9c34d01cb0394088417181c233b4613806b033e2d140b981710a9201ec7f18d1711120964bb0424f909636246b28ced184a303c61b897b12a230ec4bc8921121a28bc19b819f06825a9cb0180b3184e01ac0b0815b0ca635bc3df85c51b160e946a0811918de07045d090530d9e1d0412746539aca0cdc0cf8e6f1742071cb13938b1ae9093e6768c25186e0d044bd895118761f7c35186530caa33b46128c3712f6254461d824f04b930f6271939498770784100961f1a6530be2dc85db184e35bc03587bf02c21d146174c37866e067c17e83e9112e229c1db8d8b1a2e1bfc3a082c30f1930961c68c251b1530be69980b32c05212e617884a986317146134c2f91a65882616c8231a81212e607819f243e212a614c38b184d30961b783851a66080467c484b9afa33b46b28d8b11520e3417e897913da212c3808d8290970e34454872f1096170c6134c0f98163592606c7cb05bd302e15e8cec98130adc1db83f0980b412c542c08b1f990fae1db83ea943b34cc35b8ced1b121b7c69981eb06761ef416f8953127e0ae411e46b7870a33b2156c2ad2c4919e6199864d042e07ac3e582df129a254c4fa89f1127e287435b867d0cf208d4542870f09d2131415c91392e161cda601c2170db608e20aed61302ba248c4b54c01a892119a5fcc7e9061226ec2a84bd5a18204ec7f4415f82ba04ec0af4241848204ec5ea4b9182322e425fbd451010d2fd6197962297e717148604be1817602dc52e4bd394ee29fc0f58a8e97a31f2c0f591ee86b70d6c4004a55aee21ad251cc7c1261d26fe06e95a8917f540c978810290d7041c00248598dfa12023a1c14b02a23f3239fd4971f751bbe26895628cff0edc10a8333289519ee33d87910cfd1a963a691b28d032f4c5e840a7814e3bba2ebc1851471051e43281468ba714747784589843a22fa121c66908f642120ded2e3254e47a452a40f98b521d0c2f240a7814e025c77140a78276))) (q (ReplayFast.packedGroup 6 0x45944f4c52105b62bfa4bac4251e8d249e15f91948ed300bc0118691041919ee72483e31ca119de3b486770f9e1fac5e584b5094e10ac2128023085212b40169261280a4c14185834f14b62eec7368ab510ea14e455b8abd01aa0dc405c90e28cef1da462794fd10961cac50f8c57179631cc3b4842b189e109c3b792390cee2b1c3838b4116ea064c0c489f3177627ac2288b5b15c22dbc21489e9124e25d44a8867b246a156c0f08b090622586a4f9c425084e1fc472d845116b527a6425872b143e315c5e58c730ed210ac62784270ede48e433b8b7d11462d94563870716820eec10e8b750312064c25984a7085212b4ab28bbb0c96191c4f5819f0bd211445ad855b0bfa036c18e8aab055201e40ba4677884a10a419b88a115962dcc5728b790e0e1ef43268b450cee27cc4f488e7145a48d46338803161a29c42bd8a1716a931ce3a0876897971da45e58c57143e2ae43828b2f0e5610ac2128429084e1d0438392a316562c8459687bd0c9a19dc4f48a2d18ce29849ae8b2508a215bc8e94c67867a1eb2277c7d909dd1da662b8c670ed131c65be889d16f527ae212842723320f8c8da4769989e2f2c62b8a1f0e56212c215842715722b245d08c3b11521da45608ac50ede1c0ca9486fb1b2a584455d879b15862a642f485fb2cc61f0c3268abf14b619dc22880e10ae227ac95c855090eb1fac25a84a7085612b44118e6d10e931be1ed928a98d7212c62d88a7113a36545be4c6990962cc45978899114a2ccc6ca8b28984b020c8d44bcb98ae30945e58c678dfe08aa5e5cc25068e064c25a802f17965a7c2094c65894e008c62fc073235130960c98425005e008c62f8c2503121d045588ac30416587455a81ed1c862eec62a4c6397262eea612cc5f03260c4c185833f1776129c212802315625acc6124c5f98ae287c0c9884b15921dbc62e8ac7113222945658ac1079e223c4498d95102620a42f485fb15322adc55f80e118be0d2419f8a5b156a15cc1be952d2a05317e1e7933f0826067c1b78b9114ed317662b84b5094e1bec3a34c5b914e22a45b24c5994da229c5304c57943e10947b24c55896a00bc623d733188e104a629c02922a531460308b20989f12d4017825c988f0f241314c458eba1b12621c30f25212f0693c8189178130fe215842716da4adc5614c3b959222745654c378bf6155a618c7ed185f20749d64c2d965e1b445954a1d95fa224619588908da72dc43698b428437287410d8b3c943b1b4c50e4c29966a1b4c5a64c278db21b6c5a04c2580e638ac809900b04ca3ffa50fc193143e109425a802f00460974151935b20e92f6e5a08b4311322d1250fc6cf03261e2a13cc27915cd064e017819305864ff20c9cc25143e1d04213877d08561dcc3628193109610945fb8c2917422f6c8dc8381184e30b456888a715c530b62158429185e2c74598838511422c2c6168b7e985f10ac2148393071a226457d8b0f166630b63ef92c4984f30b45704bdb97b6309c36c8c2c97432e845644c2d96f60e345974c29805e0b149fe4c27884a109c8da86b12379309650f8741084e1df421587730d8a00bc61293fc97ef10ac212802f00462fda612c84b08561094017802305860b1451c8bf7aa261f443534a1f884e1df421587730d8a12d4212802f143e2fdc5b6825d05862b143708c0f89022cfa50fc42523ba00bc011935b20425f6450f4bf78efa12d4212802f084e09741618bf71586302e36d848116792fde21284270da61b545f6c481157528763688b4093ab00bc01192d907474a0410341938efa212c21289d51cce064c3b98e68832710942138e5b0fda1fac19287ef096612b401686b116ea2de444c88a110fe2ddc5968e6308060e8c9bc8013032527563be84b5005e2754a9c8a1c947328e45bb4a1d884a109c03084b5094e06245dd8747084a10ac35387d10fbe109c3b986c5090228725edcae115be1b645584a1d95aa2aec5a08afd167e1b640f38f2893ab12d4253877d03122eec3a38773005e008c4ea951314392f0e212842700c12876213842b0d8a28725d0cab9114e2b1a51ccb75114e2cb250fc08d211528762128427090a018455d8b41167e1b647b249d5909610942139281058e1214030897d96422d044538b4292ef0e8c4a249679eb63d7c2388f5c928b12d401782608c1f12cc25693470c1d250e3ed820c921b251475148b58fc20bea1c0c38106e60ddc571438195a20e045984879802a07ba427c6911781212e2128f6b094e008c0398ea310f23e24425884f1f5a109c21586c5084a121459f8f7b0d623eca427cf89109e3d14014914d0d5d21e62538bc30d9e213c7a28f89109621e48838ea291131f8429f4879909e3d1401484ad24bd213e4278bc71d45213e04c8f8890971094213884b23aa11c48f2484b88d611dc8fb4801827a2002405cb4b0f962d42400c4c3007a2ec23e5c429084e16142b58a6526ba2d223d3ca83161e0e0c59847a1822e0d54101811b02c64e4202cc4d100b11e4e24d8bf687d70b3c1f5965106ca1eda3c7c31126651d0ea3a95688d6f2f5cbbf8bda8d57054cae846a38b4a1094298852b0e7d19562cc813f2cbd194e30f89d48ca3034cbd880ce8b131384aa842ad9f3a3ae48a68f3a84832fb498e90ea829b0ab4120814d02a205247ea453d811a3ae2285c4c32a5e) (q (ReplayFast.packedGroup 6 0x66c425842b084a008c214802d165e325c5de85db16a2329c58480d7070e02ec7148e271949329e0c983a512893296af990e2874b1f6c41183a510e52ef62128429177a12d401794e719472d440c981a9084a00bc011802d10e24c2c3ed8b6f1612035c05d820f15c232760f690d4993301c41144c978966129c2128023005a31f45b287ed103a06249d687d90fb6177c06b8b511612170464ac0bb21d5324621584252d01323e0178023041531fe21584250fa21bec35043a3805e008c1d1820e98fb31f45b588a116c931f645588a316f931ee56088ab158d2f4e56088a315952c1e2128ba1160e2dc44538b6e960f1bfc08a4a7d884a109c381848093e32cac0f0842b005e008c2138afb041a587c9518953165a27c4368864d0cf9251e2148427186d22e6214842716062c345838afd08a230dc58047d58fbe1aa237cc4b5005e54a44148260869f00a4256808101061d8c6ca43038fa62d4c1a784250852109c408935d0a861be45ae8b4316ee158c22891d2850f064c25a802f0f9e539c43841a98336064c4258a83060606a454882871152228c54a8a970f9e2074438428783522a44143940514fd0a1e54681a915220c0c0cd8a83032610940118429005a0b5c195828714b2033c3ea8a9510ee1f3c1b7854110e222e45438823152e1f349918a81128e25323eac2d703522a44181819b1506064c425842b084a10a4417889d19662a5c1d58f67258a20ec3e990eb01722a1a143c1a915220c0c0c9884b084a00bc01189871192598c54a87d11ece1c1441d820d17a645d20d4c30303362a0c0c9884b096610940178023005212b40168337114e22ac4508a95151a2a5c43b88b929fa48fc40e8f6726160dbc3ec87db010e29f40958a75050e035c53f87d5035201ec75447d5876e129c2128023033e01c4be382b700f60fa47dc9057211241344bd859912a248d4938430383362a0c42584b3085610942148029095a00b463b8303152222ac4508a8d152e1fb4a7e923f103a06240438a7d025629d4af993ad04061f6c5408a7f06e21f52181c19b150631dc0c9884b085610a43f58c7b151a228c54b81892be60c0a63dc19b150631dc4648a590bb62a1c016802301a212cc25384250852109c4b89405062229fc2ad80b91512159c8744c77909612cc2538425004610a40168a950bca229c5488c73909250143e980cf0a7d311e3ec8425085214fa4a1ce272be51f5603d907c8d1b00bc01187d712850e9e1d3927283372f1c3ea8c4f0bde0cfc1a4831303261a346238c73082e06244258c6315c2066c571889915ca31d63b18788833710ac2128023085200b4af98a7b019e066a639c029095a0b14629c0830561311e3ea8029095a0d2c2f7887581062f1c15847d5896a00bc33b87d510ea00bc1a584b5188d21d62018bc7084a2b3c79947d5832610940c4868d178e314c2018c6310ea1f52631c425096a00bc01187690d920e8498382068fab0fdc2008403178e064c425842b084a008c214802d15c22b6c53d889f114a2b9457187ed29de20743ea95f32cda21c411487d901ad314e5e38193109610946318c5305a60b141e594b72e660cfcb59876915c22b6c44f8c730ec62b92631c4b5005e19dc6314c73913e2294572824f15c5318e5e3842520e9315e3b18262988b12d40178676979717fc969487585a641d23b4d50d29351a3625a802f057219de162825c85ff10ac2138c448573064c3c6424195922d0c5b8970f161508a612082288327315c0c982ff178e1da20c9c677057221d40c48bcb0326212c2158429128a0f24115868d258a3174169841906260d949884c5d98ba318c5b5889916cd318e44f88a516fd31765bd8b7d11362d92169c029095a0b4a621c3a104c11da621290868cef2f2c0c984b5005e19dc19f8c468cef310c3468677045e1da415c887505fe212c25a842b084a00bc2148261258a3d1c62e826515c62b8444c8ae498bb109478e4c43857208aa567ce9101323d7215cc8750ede06245e582b90cee08bc0c9884b096a12cc253842b084a00bc01484ad084e20bc3a08acf2c3a0dcc721917322f62eecab28c4322ea1b34316870b08d207944d689db115e21fc8bb825d2c320f2cb6482a890eb062425a802f0fd631745dd887504c1316e3ec854097970bfc15c867705762b42567c02f0046599250fc4830e151d7e21584270ebe48e24f9c11922310bfe0c9823d884a3cca11bc23d05fe08da1b9cacf03ce07a458242b9943e064c425842507ba0ae41b991a113e62f2c212919b084a109c4f4919897971bf437d897c93e70ae411549e988e246724bac97516fe228c5b34975915222745b5467b98b62dec4558b6686e70afc33b42b9943e064c42584250572399c73291a117760f8c8dc42b98cee064c425842512ea19ec16787db13d227cc9d6881d10462f2c15c919506e62c6c4508b1e97972b844508ae493e7392c1f18e5293d312d40178927874a098233dc677032619ec6318425057e392a33dc6770326212c212867b124e19dc11787690326212c25a84a70856109425683e31c9645947368425085227a45de8023005a035a4f5c56516ad27a6212919d233e14ec4f490da92eb19dc1178193109612d4253842b084a008c21484ad005a1fac3e79261280a4c141858769177639b429c80d512ea0f8c8cf919d21b6) (ReplayFast.packedGroup 6 0x12cc25385e516a217148728bc71faa04cc15090d9109e441414490e101160d3c82842a19faa212c4538303220a1df4150430383c2212c44483dd022e109439582890cea43845b78b0705665cfca94827882e3056c18181710d9e50141ea8193071e212c37987050df60dec41d88390b8a2bfc5a78abd169a0cacb11864d03d65e444a9437b894e008c0388fd482e30c0c0ad940507aa064c08b884b0046109c243817106f6440c7eb883b26b647b21bdc46f08f243b2181c15b280a0f540c98117084e0c0c1bd90ef220611bc2438171871e212c4548b3b15fa2cd45a289870656588c4a38a6312aa2cdc0d688e502e10dee08b84271c3617140a18b5514fa2ef459a90bb08de430a181c15b07aa064c21383031c3617140a18b550de61c0c5de8947169e2cd485d845116910c0e1ea8ed682b7056ca02884b114e0f7408b8425084e08a41818b51016e31641bd87df16de10bc241897c86f722241ee842b08524b141d694448607109421487e10a8108a625984a7084a10a42ed415b871e212c45383dd022e12cc253842b084a10a4213815b0b72178c2f283d511122c245de82cb06561f1c05a8c592d262d6c29f87e90f361f74a948b6f04f20edc0d48ba125460d3451c8219021e25644b1894d147a27ec44886750cde213450788190e9251f458d410f81b6038408781c1155506a61db87e906560b2c0f58215056622444a6894f12b225e406d80e107d22aac0cf83db2e51056e42588a9005e008c213815b0352064c0cd8351050e2ef44a38a7d2cc6261c11487d12c42391437985c5027e2d245a68aff166a2af45a781eb08a2444a143cb0301762d2a114c19b022e109c53e89870de608a429180bb117247c2114c4270e462cd20d4c8a7084a2c2405d853b16a1066e5f08aff016a29920c9c4250a75056e212815a822f212c2128193035208a41c8837b074a0a1c1ea8f67022e2dfc41d90eb02b714ec64b4117832608a44258287033631fc21281a9074a0f541bd84b3005a22741dd8b0b16e20cac1c3830314de06b405a90c92c6225544a7892312f232941f48117025605e4ae1815a8607064c114884b07220a1c0cd8c7f16e20dec58583a503521094017802306a22124b318b530606391405d8c3b03d643520cdc1a904520a1c1d283d506f6066c0c9884b084a2cc457d8f67107643ac05a80bb14c221245914287850e08a43e783a50fd606a425984a7085610940118429005a25c4038830b275a57cc411812f075604ec809813d1fc10eae87190b902823f3a143c28704510e961bd8229004600b41d2439186f608a4011802d07220e9606b8849019d0e460cd83a507222bec59882290352064c425842b084a10a41ea8cb307564b143e98b230b8a32521d2c229032612cc25387cf103a30c4438830b12e10e4611481930966129c2128391109217941d281a900460dec01682290722212406b84a7096617942128b0b16a602ec87585c116ce2ef46524391872208a41bd8023005a033c1ea8193084a0e961d28f6687ab12cc2538425085217943e9853e874b06a41c7837b033610941d88e20872306a41bd8023005a033c0cd84a7084a29bc58581ad016a0e1c87190c907564b4cb36902d19490deea028229928a06a40cd819310961094011802d04520ae41bd888910460e947f580d707ca2d4458480bb070e328c4a190e286f7212c0cd8229057206a40c98425004600b45978b3311322cc441183a51fd62bec06b8b230f820dec05d887726160dbc4f88b2b193a2b4215ccc7d182508a625a802f10520f54447909d0572066c42584b5005e0e441148b2f16622264599883113e720a4a94825c906306a40cd822910960e445988b2f114a2ca444c8b33177a064c2128f67107620c441e84b5005e27cc5518c5718d127ce58784b3094e1094214811906b24464890896b07561794491815f0342285c5304229894e008c038884b072219ec4448bbd033608a44f983b1040527ce114839103360eac4f942298352212c1c8867b11122ef40cd822905de0eb44f9c1a910960e4433d8889177a00a425689f31b2a1ddc3b18c2493e7109461788a7163627cc5554c2f884a2c744f98aac85df10ac214820305de4b125dec4b3005a04bc5e5812a911331c445388a116fd08a625984a7084a10a411485db911217921c8c6cf177a329c0cd884b004600b4213839101ae033c3ec96931956176c6178c7d195b1fb440e8189275930be2128b25165215ac44f8e5f1cc230bc5994cab804600b406b8c5b8fb210942148538872306a40cd8193084a10a41f28afb06621f041bd887706de0e44516894f0e8a316c591439186621094a81853b164607e42b28a61268e2c921bdc84b033606a40c4842506f62ccc44f8b290bb62c8c05d894321c60e44568437b903a1fb425984a708561094214802d2be64eb43ec8b230bbe02ec91f90e302560dec1018b0e87cb212c212842911420f9464cc7d90a7d0f961f281a9094e10940118c99032621dc654c4b3005a5452652c425094e008c64c43e58352212c25984a7084a177c6528ca921c60f941c3837521922c3457c864125a532a62598425005a325c91f812b040632a44f98af901762c4a4f9c37513e532a654f80bb154d329621584291286325c3f681892be5325e5aa80bb1619250e2158425085238a44a14bbd8352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cec92d86cf0de61c1459f8abb042e501457e82cb065a07ac11a8b370ab64d1cba380db14c62a948b683c724ad08d60f5832d042e212c44d8117085e2cec3e188150a0e0d34473894104fe0b7c11a8a6306de0aac71b434d8c9a1f944fd8797175a0b2c1668ae915fa2c4416283a12e6509fe1978117085e239cae08ad483f3032c0d2c11704822c8c1508a7d165610bc59040cb822e212c065887d113a222453e824105422d0c5a9842f16e1032e0658b7f1096069433d83dd16f60cdc0fc8b7104fe25f4199c425084e120a13fcb7b022e212c21484270dba10bc5a98201145628dc4fa92b904fe3654556947f163a0ccc61b8b5c86671f8c2b780e12b52212c215842704261b3451c821908a209e42a885e92c2109fe3a487630eba09e451c8219141d080636e87bd084e1eb44018a6f0ade5a4c5ae41f98666212c1ee81a501962dfc17f8a390cf62dec19b827f03f22e84100897d07b21d8ca9488931b2a20a42f485fb155a2c745ae83b9059a15bc22880e117f10cce42583dd034a032c5bf82ff147219ec5bd833704fe07e45d0820112fa1b8c08b8029095a09e4159823b069a1d246ca8aad010e0cca1a6c941146e24ec4fa86b50d721e4423688028667045c213830380f6423a17fc6ed05fd080610b821514721d7c13c41f9909610ac21392a3147207e410c86f904f107e65bd884b12fa10ac21392a314721b5c37f81f906062d4cb4982010ade2d72181c6d70af6109c9a3833283f32dec425897d0856109c9518a390dae1bfc3f18a6f0b0e08045a981f9146e0c0c199d58516b90c0e21385fb018a4b4c55689bf1639080637f842b084a10a43ee92c50d4e2c740f082010702289c585427f884a109c42c41a585420692120c425004610a40168c72834b032c5bf827f16ee2dc408b842b08520904382870315922d0c2178b530fa64b140d28b1c8483032c5bf827f16ee4b641208b430a860abe5858b71005e008c564820d1019090696c8b71022e00bc0118469085e2d4c3e99337041a090213fc6f305fd069e3819648834b21245378335034a501458541a58daa085c1b88bd08197212c45480cb151a069c06581a5022e0c0c1508a7d0ebe0bbc4a383d90ec654a46ca88930f36204c41485e92cc64cdc13f81ad07720d3455e8b4f14ca2d245898333042e037c2b882ae869b10bc5618b6d14d62d6458c8333042e037c2b382af88a20b345fc427f95762cd459e8a63166e2c4459f8333042e1f1406f87e90a0e0b341da9508834f032c0d28117034e09fc181834d055e29f415082ee855f045c4a38bcb1b2a056c3cd88132cc629f41508749055e2aec59a8b3d166e2c443ae87c50a0e0b344fb8b3e855f1d741ab842f15e22b0c5b68a6b16b22c6415987e70db60aba1abcaeb157a2d3c5328c2916922c4c15987e7055f037c157434d822e4a042a182ef02b61e6c99b42ef968a2dcc2178b5484ff212c454842712ea2bbc0628b572c42212c4ba8ac104fe0ccc10a82b30d9e1bcc37d870316c62d8459d84512b4627ec4a0823a84ff09fc1508b60855f0b3433f427f8cba2b04017802325b20bfc1068b03101a2d8a0d3c0cb034a588406581a5060609fc150838d14fa045c0d386cf0de60abc5788ac3066606cca028b04855f1f0c39782af085e0bba181c42508521f4c63b8538855f2aec57482af167d0bbe5758abd169e0abe1578333042a07a43268794834f032c13f81a5054229f408b8427130e4b64b2481a72e1a0e345a28abb15d22bf417f833303661b5459f41a7969a2aa459e8a6b15862c140d380dd0afa079c40f42a1a5021bec5fb427f819629ea114caf1085e2baa0d6caa9085e2a9a0d4c42b084e2cfc9518aba834b212c4538a90832b20a4a948c4e832705c43ae87631472086413c41718426212c21584270d9a28e410c821704f22e841ec9611058617a4154807902ea12541ab410f869e0652065c84b114e0f74011802d071e043c05982290cf622245de80cb019e29b4a1780d105de06b458d83b503262aac1ed85ff29ea05c20c9c425085204640ae85b90a71032e42582290cf622245de83dd01660e3c453842703262aac0d282a10772032cb498b0903522d6c165832b2c462c6c3f480e1129a253c41492d312b224944bc95290bd205d41f4827f04f10a860d280b3071e008c01680d716a20bbc2e28b1b076a04640ae4229804600b41148849280a035a114c023005a56ba0b8ca3902e21f9c425867b11122ef41ee80b3071e229c21584290b7214d49628b1b059a0ed40d480cb14da0cd40d6815d02322aac635938b0ec62d6c13c80df043207fc18441a981660e3c011802d1612033c1959623129a25941fa8aab03270f6c0e0973482e31f9c42588890cf60f744538425085214e494187e129ee54a45848b5b04f20b2c1959623076e08644a6895901c22aac0adc3db2c89043e42588a707ba045c25984a7084a109c0ad8171021e17945a882a10b8a43bc881846f090225f2087c84b114e064c08782291611043e425867b11122ef41ee838f114e10ac2128429084e0b2c1959623129a0c0c62c969316b614fc3f4879b0fba54a45b78279076e06a45d092a3069a28e4087821912b10c0e1c7832b2c462554472884b114e19ec4448425085206b429f94f716b6037c08042a1909619ec4448bbd0fda06241c788a7022e) (ReplayFast.packedGroup 6 0x31145e382a10456039c25a84b3094e00bc130815d032a0e8c2f18a9716d62b945868b730b8607b428840b5831a31140c6884b016a22943f180e7019610ac212802916662ca40c98a61067a079c58782cd020a31a41ed85ff02b61d243b1875d0eee1dcc8a68bbd033a1e6c13c8a390d42036c1de82191656256c0b8c9f92a15041606580b510962294594819314c2079c5878819059a0cf40738b33031a0aac3f1819f154603741df81ff020a0e040b84105877e0374166833d05561f8c483895b061225a449f88e5020a2ae41618381258609e2082c33d04761fe408241ff8e921d8c3ae8279147201ec94441e781ce032c599884b033e20a4969947f179654a42f485fb0eba2a8c13c8b25147203741e1821903cd064e42580b5114a032c59480e7166606340cf84b5005e07040af909d28fd063642580b5114a067c07380cb031a2ccc594819310524b4ca3f8bcb2a5217a42fd87490eba2a8c13c8b2514720f0c070821900f605d4494894b0515079e3f1833d0ae6041448492b90a9a25620c9c84b016a2294065818d1652039c59987e3033e109c58782cd032631a406281c10ec61d745928a6104f228e406f8573067a0ef410c830911ca04120c9c18d016a067c0afc02d096604c40658aa3161e20642128a830f4e0d6408c896912d62544491815f0b721714591819314c209fc57d853b066202ccb114193877e0b3407380cb1666212c06e8193120d06364258945031a065462e418d8046129c038810282bb0f2419f83a10825040e16991a88203046403d8fb50276411a05ac0e7019612d40178b2f16fa0f3c05a833f0202310c20941018196311459740b5961202d41ca8a90816b032c5978b0903ce04040818a6d016a2fd2081cb6501962cbc0738b7d033e12cc2538023005a06fc555812b1522178c03885c3032a2c6c1df811917aa02cc0ae410181962cbc0738b7d096a00bc4a68965020229b40df8aab15220fd44f98b1a8203039c5be84270202037406f8aab018a2d6a080c95511ca2c24197819f020202d605a8a9081cf032c425887d046a31740738899165e040c584818d03cf067c0e181c5155629b454880dd065e02d41ca962303fe25520c6c84b11322c240c68815040225120c6c7c705961f9415582c5058e2b845798ac707260f1410a832d03ce063416f8a6d129a0d244ac80db180d08061e48b090f8e129c0178023005a105c20c836f068e0d24570807715222b1c1038a6d019e08040f380b511ce434c8628fc9148e053c137884c84030ca41a382df03ce2b1a081c2350196212c0738899165e21f462e84b5005e0cfc08185ef04c605b619f83c907421052081c33f1096226425a802f033e070c0e28aab14da2a4406e810316360f241d086770825040e40a8429084e0e0c5c885e90be2155c5ad40e7909608d443e8c5d019612cc2538023005a2cc45bd816d04022d4c0738a6f067a15fc170819f038601c4556812b0bca2a5406880dd016e255c081836f0742242458e896510360d62170c84b046a21f462e82010966129c65040e7896612b40e2800501ce1922100c23516f6032c598884b10fa2a54100848717b60b841638bc715c62b2403586e31d390b8643e818901962cc40b687e1055e2a5419f84b50966129c011841307422b8c039882d00d636cc9d642af896a12cc18f83c90c79080621284270906212c43e823502da09fc53787e101962cc419f8b7b031212d4259842b084e2f6c100858716ee1fbc951875f0dda4eb45648af516e220b410a83c907422e74155841284ff10942148a1684031ab4425887d046a2f6c54a8b7b096a12b4537833d0b0e0804564827f15ea1db43a68f9284ff032c59884a700460b145718073057601ac74642018d9e032c598816d046a2dec25a802f0dfe2dc41008a2b13ea2eb457a8c43296d05b611a8b7b01962cc4425887d18ba10ac2138b0b06621f0413f8b53069a0d1c16392a316ee0abc36786ff0e0e2dc45ed8201145628b44fa894f175a2bd41e594b702da0dbc53782e1016a2a52157c84b046a21f42138117090e0aba1a6c235109621f408b834d090e2f6c213970c869b09fc5a982351616212c43e8425084e0d342418ac916e21b3c5bd833117b61c2c100875f14662bd449f8d00869b09fc5a9823516f6032c598884b10fa317425a8425004610a4256802d084e1bb437e87dd16ee2f6c29f80cf06920714b4985ef16ba2bd43b6856f08a21d348fa427f846a2dec425887d022e1094213827f069a216437682ae869b10ac21392a315922c2c017802316e2083421786df03d62d0c37a8f2884ff045c212842704fe0d345b8842f16861c1c240434d846a212c43e8117084a109c42c86ff055f5c345ed427f96ee2c2c425823510fa10942138ac904fe21645ed823516f61f0422c8a33127e0cc460181e715c509fe5bb8425084e287c157423583f24b5c150823516e207e41a58117168610bc8c48b52846b0a840fc834b10fa212c25a84ad084e226c11a8b61048229f4a028b4d167a09fc0e289870bde4d1c3798af10eda2d645b6874d0ac611448fa427f85422c1453e8b3d04822d34011802d14d603542be80b91da908d60fc92d7046a09fc0fc940504820d2c57f8117005e008c21396211c8a2af40f58e3284ff090459a42359096226c0fc834b0fca045c2148427085e)) (q (ReplayFast.packedGroup 6 0x21c3c0822c86a35c6c4b3422d845a0bfe212842700c22fb2116c0b5010e1dfc212822d03c2045411dc425084e01842428b3d03d22b52116c22d016a021c3bf823b19225aca11dcc8f045b02d4043842b084a109c79480db0ef21dfc362811518162db206dc6d50dc210ac21284270ef21b1460740b58856109c564822d16e208ec17f80db1e521b545bb86c50ef202d206dc2ff045a2dc406d8b7b159207ac4078b0a85ff08b45b880db16f62b2457181e90e0608ec212842716864b1c78f423b991e08b606d8b7b085610943e8822d04761a843bf89d48477036c37d8b7a845b036c5bd87d10856109430b40db81b608ec212802f00461dfc3c08c91040e045210ac4831685036e0658b31058a032c59880e716fe0f3c3f6823b15920cec3f182ab08561094017802915ea02d410a947f111e2c743cd82cd077a185c17f81e12d6608b45bb85bb0db2036c92a97f4847712d40178351047602d40738b7f28fe098a11dcac906a22bd410a8b710dbe08ea1a8cac906a2085c1abc75f16ed0d465b88ac90dbe0d4411dc8972c5a28cc49f833b055608ea1a8c0cb058a2cc20fcc03b03f106e613b81b88347055c0d1434f91820d3a1a6c5770f950cbe38f951a864b12f45e743098f9a1d12180c63f14850b8e2168d0285c313249d442d3871a31820aec47702b904c601a8130859700e4bad42af91360ff2145c685280d09fe34b8e5484f31efc22c42418f9e13a211ac50f0c01017e27a805e84570f3cbc74087905e021a109c4c31be50816084975c840300d4be641ff8b26567a0fcc2712441079e2619524838327f473841b9806a56820d9c0352f81069e25f8e8083471324a9a41a1898a527a0cac4ab2901064e09c9014831b18fc443417389921b9a0b6c47907c105ae0cf840482bf27f4af0415d89765efa098c2772bfd043e2648630820b1314b8c40d588ee5e4a062c41f240d02d60438425084e1ddc03084851685021e06280b5005212b4082884b01aa021c06280b518ba4cfc19f8417032a0eba043c333010d04161628874810f035406280b501ce212c2598429005212b40168427020a0d1c16382e303721e3c20c8b7d17b60f341e48aaf010e04c4b58855f16be15bc0b54105816a0414087415b884e5c6a087c10f01aa031405a80e710962df45ed8acb0dc6056c586815d15ee0b142f7841706920dbc538858725ca2b920aec0e7021e212c06a8bdb1596056c5868b7d0dc60cec3dd8189018a02d410a815d0692057c20a836f03662b920afc33b0fc610a41e683c9055e2abc3078b1f0fba48cc5aa8b5f08b20384ad48a3682bb2b2c10a8a71056a244a0adc0e701aa2df43dd8189018a02d425a84b3067e05b43ef85ef105a0abc57b93ad0832085419282ab000a244c538410f8312035406280b501ce045c425810f16fa0bbc5b98bdb15961eec0ad85ef15ee08540ae8b0d0fc209fc1578a7108320aac489415d8dba109c0f5815d14e25a4c5af8a970ade0e54513415d8dba32d4633415b96e62df436e8acb005e008c1a4833f179a29c45868c672e1e07ac519870b127e1d7c5f88af6821f02d4082cbc7069e0ac207bc37315862ad40f68ab081ab03141a580b50bde129c0118029095a01cc62940c583f2212c06580b5165e229459486490196212c59788a51652031457d83310596039c59985e90bf617fc5928aa301aa03840658b2f0fc6212c0738b33085610a441492c528fe54a43a4875d04f228e41e1821912b60c244fc89bb2a1653cc59587dd164503565518b2f01ee2a0a062c0e701962ccc3f6884b085610a41679405165e22945948a8301aa4eb49628813161e1e9c0628b25020a17a42ff8aa302be0d6407081a112d229844db827f29e62c8a082c0cb01ce2ccc05a9405165e212c4528b29177a04140878aa2820b10a421580e701962ccc06a92c5280a2cbc541816301ef068c0af40c5885210ac07380cb166603549629405165e212c4528b291506109c2fd80c524662a8c0af81a114c1035606580b5280a2cbc42588a5165212cc25387e1194102d606584b3094e067c05a80f7020a2ca408c85e3280a035208cc2a11656045c1a88849164610bc59087031021035657d8023005a298408c8b2301aa16fc2bc80b921fd04661508b2b084a10a43e981a70a824cdc59080b3040a2ae2082c0f7019602d41208b2301ce2ccc4a38b25022e12cc2538023005212b40168a830bca171408294052cc6261c0e08afb01ae1f44367808100e202ec59590511faa10bc045910721c104165418b23004600b453080d1016e159c87f40f7816a039c25984a7004600b41a581050482071416985e501a2056c20181191b0203da08cc4a7004601c412084b30bca039ca028b55152e2c342e280bb032503de20183f706de00b412081c503860b4c1a587eb0052251c07b8327042605cc0ae940502310576120819f280a05720b9c4b5005e551ca3f415d9542297c57c8b1315022c5406e856702e50466016802301a212cc095815d153e297453f8aff023202dc5f9415d859a00b401180d1094e01c40c6819b032617145328aa716920cbc06e8bf5077e05720c9d2bb1fa906361668a8714ea296454483bf065e0374180815d8fd2495a0adc02d0046071406884a700e212cc0e1812b12ae1ecc54b8a7f150e296410180b915020df47664105816a) (q (ReplayFast.packedGroup 6 0x1c0c1988abb06f6114455f423983762b2456383830f760cdc55f87ff0ad628d44f186390b8629da119c5e905522afc2f58acb117a4f945638ab70ad60ed41bb94f0843b2b0446c8ab9057a2ac2066c215057e0ad410e80cd04661d7c59688d916c508ce57788d915cd033610a82b5043a08cc15d82bf112e08e457388c311aa0dcc57b8af306761eecb158a2b14664ce449f82af153a03342f485eb05522bb2066c897019a583a11cc75f15bd08ce1ab8af4843b087411e8214843b085415f8897074602d410e88c1118622f45948b2f06761eecb158a33127e0ad415f8ae70ec621f42128427072a08cc2418b208467085c15a8425084e140c11c8f5d1eda3e1ca39844f1772280a10ec215057e12cc256821d166608cc1c888db16521c0c1988b210c0a2c942b485eb1f190e4621284270906087410a82bf11a62cbc3dd88972c5628cc49f833b046610941d182170d5a032c215870b164208e40f086a90fba2c8c2bd8425084e5c6c7af4233884a109c2428c50843b085c10a83a3016a23541b98233043a0e441d288450756008c1dc829f26fa36921dcc42500464df47b043af81363c121d2c3a3042a02d421283948723235444b8ba916120cecba7423386e6235446c8217042a0aec44b80cb016a00bc01183a50722082c11943959ece0a7c1ca43ab8746085405a8425024a2b3a1d2c21505760e8c05a84a7084a008c64886fd00e60eac56d4391912e2dbc19d87bb2e9d0dce46a88d9042a0aec44b83a303c20e941b9839115b90dce46c821503c20aec1d180b5094e1094011807315b60dccaeb83ab95aa46a4281829f1eb90e9610a81e10576032c05a865d01ee08ce56d8ae115ca58b45158a2d267227b41578a9b074a0dbc1198a7a874708540658425084e0e8c3bd82ff090a018415d8ad48747032c0438ac9047b0aec5714215816a109421383a3047a021c10a423d847a02d41d1842b084a109c3bd8771090a1b1459f8f351e7e1ac47a1423d816a129c011823d053e317a1d2c3cd004600b419f82f505e610443f0886b01a1039e0738f00844312b4014808304410e8e212842725910e8601c9426872b3e141c9c0931d7d0e4621584250fa90e0679880991d1d06de1998b2081cf024475640cb836e039c065842b084e4a8c05a8b4307220e045ae85710ade158c5378b7b242a2d4a1c0c42900520e021c8c0e7168610ac21392a316ee032c05a842900520e442288b5d07030e0466143919686109c8f986d30dae1c045bd438186220c8412a434d90160d342bf857916c90d36534834d14d906a61c081a916ae16145ad438194d229b42b58a66866312cc21484ad084e155c2ad80f30c150c16198916b2abd0aa6214842701e6157a10ec7c70f762c220d4c5730ada2d92073c0cb084e109424080e710fa032c05a81a9062609220d4c0cb01ce0e0405a82a9035210942139724835310ac21392a310fa08bc0d48b21060a08741288249226e07841a08b4126aa2bf2182c87d096a12b43b68ae9056e1a92154c1890196039c1c0822f016a00a4256839103522c841c987490e9a1e1c574872b043a0e54182925d01020aa41e89694872b21f45318249226e06d419a834116822bf43dd838912fd0e4e0738381016a032c1c88b21077621f40438897110629344a78251049207841a08a1c87231094ab084272e1a1094213955323a10e0605a80cb01ce21f41a382488437086c61f8b3f0dba2dd2124c42b084e4a8c25a8029095a094412a821d01061db48d492990f0d039e0738221816a3192073c087019602d40118029095a020c07381b7044209243b1878726b60944626969529864f92124c425084e0922110c425084e0884124c0611689088625680290102020c0c487ed11820c1409a41b78196121a09ac135036a06dc594413594c206ec53440e7895a00a4041821d068e0952065c0b5084a1bfc06580e7010e1dec461813516e6319414f8f670e5e2b9209ac0b518ca039c043877b019625141e48347031202d42538023005212b40418081053e087467b8073026a10449ef81790f4653fa09ac08711b212cc25688c30c0a1dec253840718c60d8c56c8adb14f6178c2f585c30269039e065894507921c1c37f87050d9e10ac21392a3016a129c212802316ee2d0c5bd8b7101ce225c3bd877511b2230c5b38b7f0b02543c51589f5175a2bd410e82a907020a7c0398ae318c646ea073c0b5022e039c3b78bc70249039e06586ff016a021c073878916fe1fb45e040cb8dfe1c1438386cf0856109c95180b5096a129c01780230196225c3bd8775044201cc1c88add15be2b8456887bd066e1ffc51b92dd04920e4c13042498046129c0398425005212b40418acd20ea35cc33a824887272b5405a8029095a0f44831829f01020e0c1bd845115b10e4625a8425005e1da414f943a871f4bd41f843838852109c8a44381884a109c14f919913d2466a1bdc425084e3d6a124c2b71812459c0489066844309240f080cb0ef61bfc38287070d9e10ac21392a3031202d42538425004600a4256807323520a7c04180811ece33dc1bd8b6d167a2b74595822116b10dee065889706f62b7c5708ae315a219343dd8337262619f21bdc425084e1cbc5988b7716862d74110c2bd044102d605a8359896a00bca9c40cb8196021c598422d810e039c5bf40b5816a) (ReplayFast.packedGroup 6 0x2a0c52c8a97019a215442887b704f6204c0978ee306620cd454b84b3084a12b43028a890ada037c2f588171ea2450c31d880122b9033625984ad0fe24dd472085eb151102de04a8005019604d40e88e39010e02dc1cc8e3f07f632a477140b7885610a442a80b68177025400280cb026a074471c8087085610a45468113073202de0df87b6812b0014065813503a238e404384b3085610a4016884b01ba02545948a8d016e040c3db8823243e04bc5608ee3057e3fba05bca8d000a07440438023005a1f643e787db285e088c1b7814c812b212c00280cb03a204d40438023005a02dc04a80d1019a1f3c3ed80bb05710336451800501ba38e40438103186204cc54b8b55192e0332099c4b5094e10ac21484ad059e1ecc61887b7257e04cc54b40b7800a032c0e88135010e316c5308a83004600b40688b230b8202dc86640cd8b824332065c005010e008c01680cd06de032c3ec88610f9e1f6c42582b901ae088c05d8a8316462cbc57d85c10aee08aa05dc023005a035c45594fd16a22a445848af30b8202ec15b90e08447001415c808716522a345a58b65160606bc19b8309129e53f44bc8aef056e4c02089c00516520dbc043842b084a10a444b88650226215461887f10fde1fac5b58b5716c62d941dd833707da25ec51781d716c21a8436786fd100a15bc59d41d78f7a1b443ff40cb810e032c4259305020700140438cad057103763f587ed0571032e0668087085610a4432811310aa1094065829f1bb1033606e802d010e12cca04812f2d964d1c06687db06864b7c618827b05ea021c01780230ef61d04124820a819b021c62d802d000a109401180d7019a2a0c5468a871512158408190de819b008c0438c5b005a035c259812b000a05340bc80cd0446075c5918b250ac21704115c0bb21fd088e5808aff0ac2170487f91cd02a640ea0ebc3871e620af460280bb15ad0336011802d01ae2ca458180cd070e412c5428f3081bb001406e8fbd15062a340dd8c4c81bb021c00281cd285a12cc2128023095a00b406e89570f6a4d1c62d80d70fb630c430287ab03ae2c5c58a85eb163d075e00281d716520dd479882bd15b5075e002822106ea075c7984221964a17ac59941d7857a2b642f58ae481bb00145418a8d01ba040e15e8a7a81bb021c9a38c5b15122a1c2b08f38800b12d40178bc901ba3114253802300e2021c00288d10206105a002cc45094e008c0388087084a0014208841704420c2c42883610bda313409282f0800b3114002808704462d2c1158b5503ae10341a5884b113e2d42115c2231b4600145438c45010e00a445d94ef08262454a61817d04663052111cc45010e1f6411188bb18620c2c2094223805212b41168223045608b40438c450466104c46587d9085610940118429005a033c0e49423059e0cc40d481792a465a5414f823910a639843db423982fe0b3c25680290106021c93d87a3093508ce011802d20b908b66228c648457311c043422186260c7c20841bf896600b44118853025e3ef20cdc2b11d160a247954171810e03a6212842909dd025662d8086800b021c04a92f90a2a129c01184ad005a01c4068800510d603a4158409582e2145404384b3094e008c01680711b46035c04a822b033604ccbd1814c8337233c25a802f14fe02e452c83490bde097204ac087119e045c28a81711b46025425a84b3005e00b41158527033629fc05c8a59037e04acb0c822f005e008c2018207044229ec15d91688337021c46781170456149c0118515005a05c46d184a700e212cc0cd81bf025604ec74c422b810e008c28a802d01ae0254117802f0046081c1108ec8838b023475241718a2a021c011802d038a4be40b880d1063a00120e2c023012a1454043802d01ae03740e282210455071604388d1069207148b8422b845e00bc01182070a2a00b406b822b14fe4bbc52c422b845e00bc011820703363b22110c22f005e008c103842b084a03dc3eb821d8e821aa20b8d2f911a2008c01683a7038a0342070c57f14e215949a38b5e819b0a1c5464095819a02541638347112e315406ec977010d0256043842b0852025456587ed103a08ac06e8ac103121d7407087b7158a27d43eb87cf0fb628ac5618ac7156a1b442bb950281c31d2440e87ed085610a40c494fd0eba1edc5598ac50fae1f3c10c8ac32a162b1a06ec087012a2b2c1e780cd112e53bc2f4822b0e9220743f6842b085248fc4628a99157e03840c4821529fa1d743db8ac715662b143eb94f304322b0c0b889b8812b0bfc0668897010e08745608215158e1454011802d0d9e02540cf81c50386296c0688a9914ee15fc19e80b701ba4be445f8ab4812b2f1c1588bc70312045c0438029095a020c1628417012a2eec14f4215822e0a8453e82151585087644b8117113e2b1c150824115861c0c10ac42f1575033604388cf1095032e7008e1f1c1e023472640b596de1b645b64087819602d410a83a3019a021c1168ac9056a31d457a40cd842a032c2128427019a1b3c17f848500c20afc15a8b2115d223543af8c27167d033606580cd043a2b143af8220843b02d463284ad0052020405a80cb042a0e8c066821d0c22109417f829f0eea08f41198ab911862b2c11c8f6329860ebc7ae42398bd217ac1548abe84672b2444b81bb046608e211ec0cb117a)))) (q (q (ReplayFast.packedGroup 6 0x57cc3ed820301ae03745528ae90356040458840dd80e60d3c04394fd247e02d404a811701be032e1998189012a045c04387d71862056c06540b78666025408b80b702b62d0205bc0b50666001404a81171096228406e82ef16aa038405b40dd800a0cdc05a8333031202540398087103a48fca7e834f186253dc98580dd0d9e191c2f480e9016a025408b80df884e06b418180b5012a08a408b40dd81ba08bc06f8333012a021c40e930b031230c403994f7247e086c32380b5000a0cdc2f48bc301d32cd459b824d1549037606f8095010e2074985818918620ccc346870b092e037479440df810e10ac213875d2caa093a06ec095010e2074985818918621f6c07b40db816a025408b815b1669032e00280950196212a05bc189010e1f5c6188095054202da066cb41085e2dba05bc0b71689032e5a088a1168902de04387d7016e1bb437f8189186200145be8acb16f21efc15f8217086d02ee21787c916222cdc16685070ffa242448788e9127e197c33282368173298c2178a6a800b001404380b90fb22c8c04a81170fae2cac21781b6817310942138483019a001404a8073022e021c59080b915721bfc06540b9800a033459080db165a025403981a5165e021c117833b0e1602ec0f08c03128228dc13c80b881b7001404a8073022e021c37680cb81962caa066c487000a02dc5958095022e01cc0438b21019710bc05cc0e9164502de043842b190902d60b88072812b021c4668073800a021c04a80b51096231c5978005012a02d4425808700e6214c42f8b29096610ac21484ad031222dc3db87f126ea2c9411080de816b02d4002809500e6021c2158429112e037408b81892be602e415c8b2f103a30c4a7e92e70fb21f6c5738b2b164602dc57d842f1642032c0668ab90dbe07ac68f40cd812a001444b8117010e062405c82b918621f64591842b00e6037421495f3103a4b9c595842f16421f6c57d8b2f016e53f457380b5084e4a8c3838b2d185a0864a818a2b13ea41bca8540cb96562cbc215842705560ad455c92a30e0e2cb43c28c2d0c9a08643a48a552a0502e604387cf0196001404a80b9165e037444b80b5165201cc04384b3094e10ac01780230852177c54188490362074471c95f3280a487c63f8afb041a2ae459581eb2265032e002809501722cbc44b80b500e6021c2538023005a0dbc4398823023204d40388a8329a2074474481411dc502d60398005010e12d4253842b095a218c42580dd031239b204ac073000a021c25984a7085610a404a889701ba02d40c485df0fb230c43db82b91046501429440b58312021c03984b3094e177c3ec80b5000a025406e8897085610a4af98c31057221240e88f02812b01cc043842b0852212c433885f10a602540c48c310f6e02d46ea84b3095a4dd43f587f10b72032c06d838716022c2406680df8ad639e206dca9114fe2a5c54483370f8217ac2b5835a819b2c342f58b0081972c0c1c38a8c816b06bc0dd8a8c812b021c039885310be219c002842b08520b3c3db87f106261fac5da8095026a06a40e88e3c812b12cc253930280e7129c0118073012a021c2158427019a032c3eb87cf01b6212c3bc87810169036e1178005010e0ae4a7e82c88197033411780cb031202540028087005e008c61880db10960ae415080df02061b3c3be86f30e0621dc1b78113029a082c45181330f5d05362128427168a2a5c1bf8ae48267021c0c4842b0852001404a80cd01b6212c06e87b7104612cc61882b902061df443b94630e061094213811916422a0cade910d2565044e002811311462cb457d8217065a2f42089c005010e20bc5998b790cf22c32081c0051096202415c40df9656228c5b940db810e10ac21284270ef21dfc3c088c70d4202d636280df01b602d206fc781045e00bc011820b04763ca2066c189012a001404380cd18620d6455c8bd301bd03360658095000a021c215802f0046109c3ec87d70f9e1f6c0668b2f16462cac55c8afb0aee4a8c568820f165a07b46168a271e520dbc3c0877d10ed033604387cf012a033463d80df90961e0417f40cd896a00bca9c80948197001459480cd000a2ca404a808702262c0c06587b90fb21f5c3e78b6116ca02dc06f81031581037e1618adb15de0edc06f410396ca1b7c9798ada81970014594832b03120aac043842b085230c45b583bb02061edc4118b1706e20fa44bd89510266032c42582b9243e0a845608b6103d63032099c74115b648d45b041138312025400280870fb630c4089877f0efa212c96c82b88227062404387db186200145948095005e008c21380cb10960ae4160921f25b22a3456d8b611582082c381806b03d20e2c59d40cb831230c45b583bb055610ac2128427112e1de43c088c70d421b145b28b6101962d8a081cb29055610ac21287ef0fd603745b18b6510960cdc3bf878107e21a844bd8b61145e075a06fc32b055610ac212838507d225ec4a8923505be2d840f087d70c2d03360d78a8c81970cdc1c781d6817710ac212821c81731fcc08140b7869a202c9a3857713d502560028087084a008c01680cb026a074404a8897016e1ee43ec88610fae1f3c3ed942f10ba0d340a68a59150e2a3c5488a7f017243248688675060902de05d8005019604d40e88e39010e30c404a8897096610ac214802d016e) (q (ReplayFast.packedGroup 6 0x3d6a0cec233033914460bc83608a1f10147b6425586260c8c12a40c79af2357445080c68a17031c28594bd2b99142e6be8d7b113235e2277d2d9250e0822274c03d00723a1225cc10b1f1112d62948f4a8967007cb9543ff87fe3d2a256d21d0061129e5c18757182d127e01c9326892f00acad24487808e02a49ac96da871302a49fc812e86ef0ddc69a8d5086ef0ddc1c4837d1a790dde69183771a5110962128e9c874f0e9c7a543ff87fe40c40ab8fd087ff05640a990f4874f39dc1d3903080bf122c02f922c86f31abc75142d3890e0ffc1698d2b06f234fa0fdc245289207ea243c3dd1a4a0ffa240d5d305610fee33783fa88df18bcb6f4045808a4d6a22cd4a10b8d11460ab83fa8377039c04d81ba889f05440ab8ec6886f489430a86228863055c1f2442f8c5e5dea0d2c4bd034910aeb8991a8885321bc06144278c4e3ada212c0991e7d10662a285f2882b16640a283ca8827026479a4411812e0412202d2b51d25065e0cb808081bb00dc29080dc87f7130c1fd43fd812204120b8c47702e10fee99a89cb03550fde293850a87eb11ec1e643f1828a166428e89b287db09c41e64107808e0bac083955887d726a42c443e9a69616221f2c527007a079a1f0c59302ae26c21dbc59913610e961d283b687b737946e880991b650ede3b983b687af0564ae8926f27350f563cc87a483f3147c28b899a81bb0b6c35581f901ba23ba1e7c13b1166412a1e6c66f0743131c1d043cb897a20fcaec94e08793026474843c590023a921e1d5d124de06921b0c5ed189a0d8404d8e94877b3b2c04c8e84877709c4b4143b980f20ac21dbd43723510ed626593e6875700dc01a90d6874f05147f243a58e32458a1d1c4d505f61f8443485e4873305e4b1c43958c524f2a1c8c0a900610bbe47f893305dd0c5e7c18f3704623c82094c02502510c2e185831704aa34520adc4cf0096056a14cc29914a10e3e234859b2aad0e2e76681591dad0e1e05381431b510e1613b826f1e610e0e0a180a686ff1a7426883412c850dee20181d9052259ac9ce908104ba0dd612284b127bd0dce95097b486e31df48db433d8dca193c19e435b89aa5a321acc51d0cd210c21abc1d90e525afcb3b8030869f21043338730869b12f430a904886971664bca434986ce04b21a3c52b27750b0638e82c086830364025869103b21c1c105410f82721664087433f8a1e155a19ec7fb0fee418219dd14f20564efa19bd2371d5d0cd606185e48667028409e80c086631694a5596b509f6211ca0882972f950cb69e49618863f3af4bac8fa0863b21bc38f84ff0186541a18dc5ab10d90c262388f38860b18847ca430382f25a2217fd63d0aae169c2ee415b89fa056c24491e90d761a5c5ec844a85eb20bc8168eba85e74d1475742f18c5e0412177c03b02ae099416d887904ca0b6c9cc42df9002073c3168f31080e3d12167d4f91d810b36add96da858f289475d42c18b5e0462150c2a11dd50afe38f921085770d8cadf42b9a46e3a3a15bc33f05e50abe139874a85533a9ca8e8eae854354747a342879d7e004c7d742858a2a14849a68e8484f7054409c8ee884f3019ca56424f88f24fb2126c039042901ce38784730982137c3358073049309d40eb40f7899e4eec34e852b29761d1c42b80f684834cb4158423d8fde1fac3854005800a0faa11dc0050d7903e600280f88473001439f4237800a0c6a119c005276d08b600283d681eb001407a422b800a59d2114c00511ad088e0028766844300149d5421d800a53b210dc005292d08660029262842f001493441fb800a07ea08cc005097100c60028030820b085c08c82b1265a041210bc1191899085628e97ad0315046678392850231075e25f9246823304640eb8f05221211ac028841f09ca01947868215274e3b1c01e93eb130650dc789951d1dc6166409f821301425d7c38691fb05263c5210ac46b1e0650dc789820d27063bfa08cc1191d51083642281eb84e657d20ebc119037506fe2c989b083773aa40498f00836f19740dac2472eed06c62389072835f11acb6241ad8032127c49c81f28357149c2e441a9ae96098208cd345023106962c986150b99046694281190e560a7c7824119823201149ad8f12823350dc08c418b897a062a0b8c51d0c4e079a0adc00523d2133c27e8447088a1a2c2ec8be4829b51e48ab4135800a55fa099c5a529a9046614f9144822f056484d4113908a12fc39b848d2f4d04165d98f1482070d8cacc4101899e179207bc20b0412076c3f087b681d3001405480490061038638f826281bf1f841a082f881bb2404b9640db827e2ec2066c4770a09032e2d59652817714ac2ef40b9806a04ec03640b782c628fa05ac725219d025620f85932389021e266946c80e7280c5038761131e270c4d69429224e15ac2824071878a0a12017c05b27ea13dc13e831508cd00b61b196c104c500a6ad58f128047523c94a8104800b10ac2148427010e01cc04a81170312001405a80230fd629f43e788c9243e0a8493087b71862036c18883291026208c17782150172156c3f282bf036a00a459b8b3d0ace02ea014c09502b6045a011c0b5000a025408b884b0666032c01182ef114203345a84023816a0ccc04a84a70046021c03980b700e20624215802f085200a401687ed247e53f41a78c31177a) (ReplayFast.packedGroup 6 0x372420a808d070e3a9c75b8ebd0b32189c23e83251362269c28a88ed27761bbeae88eaa882b138c74b8e9d1d0e189c23e84150e0514de279821a8713532c1c4852f9d7e023474f43898aa2156c054804909a237242df85370a5e1c1422386ef0d0e0e22382c51509c611a4382808d02b206fc75d47058a2a3a5c74d8e9d064a269c4e38705069916fe0248a49135e16fc06b4705907e1c0e3bf8ea28e034c9414546fb87520d0c0e8443b89ee016ca74846708fe279c32c85e70f6216dc08c80b1087600c237cc54505151bb6b68812707bd18e6297945e86af012c34e92b105864daa0fdc1d92cd65afc1ab95b9004a07ea2cec61516722e1226ec7810c8d12ce4bd82fc883748b4ac94319852200b215dc2912fb2009c03f428b89c21854b45423d84fe12ac1458697048e11fc11e9679094a2e3418c875b0836118c3f084dc81a348b406840ad82fa16c4b369379069202bc9a085b1025a02b4b3642a1a46e1542068d35301a1018603082a1286e3d9a150c06105761c3c15084e3097a01bc9d3802100ea3b3c255813f04c20d5499589c509650a8677582a127063c74a1b807500de3d9c254801f008221141578273025e3b3c504835502ae0b6c891839c896719547af43758c2a29040b193bd2a56246c2a289ab0c7253a215dc06127463da2119d381276202bc2598e7506ce1672016c2bb096e00b2030ce9106ea01847a38f1d006e08cc7b48ce11ece056425e95d10dda1df47b24233a65a4c7a030c3750312025c0468f051e3a3ac41198f670efa08cc7b3932d1ed23d94bec829124365b4401386592e7a1dfc7ad848500c24f947b18f6b07331ac4b564233a65a3da401b84031bb212f413a823326a201b476781431dd605e41cc97d32fd60d7c916423389c612f447689a71ebe189c0c580c9243608ca1bac3751d22025c0468f0522aa3ac202ec3912bbe01742434375831234c474881d92cd602347828dd91d62100c148939d21020dd495746f390fe485a376c8ed134e0c947af46e7908a1b962618675291e1b8c4c584a126d11b8e261952f291d11b6236936c8dc3101c433886d0c8a236c3f6904e8dbf09d4baf86668603133c180431b899e0c6a2bcc579018106fe30a81be872b20fc1ca46dd8a661782089c8450c4e044a36dc4e500fa23e428246d9827a05bc050906d13ba515233ec4e10cf91b5e135826f1ea90dde30d837686d70daca8c94088dab21144d193f08da711f435a445f88ee147422f46d18f1a0e943c546a78d4e5b4a246c4f50441044e25f8113091a1284aec85048193137c06446cd897e137c235966f2cb51b16abd938c8d7b1314ac893348d4b055441d9351036623c4250939e88831a94220920a838716acb9083632cf6566c0e087270386065235cc6690e1e257a35ac6270a42166409f89b08d5323d426d44ad88c6572c25646a78b0602fa352c6a50a42149c8eb46a5a1e6147487345c5908a107c2cc827912ba26444e285c48c0f190c0be887b0c0e03bc0e688bb0c11181e2d2817d10f65a3c07786068cb711f4313865a8d4718541f046a1807a0852346c6150b2611ac1f24685806e099c036467f88e2124c20f8b848cfb1394857467ba37e47fa33cc983291d11ee06a8f3886b311ec1ac46779e6611dc79c466791d657e2332c4a5095e21b20e4c64514ae05e4bc681c9039a1034956465f806a25822bdc57b1489196e29083e08c9f00f409e80a12ade4254511464da51e18fe75293491d6d18f677297451e5918ee261851d29be11b49e7463988d253aa318c01d00dd068e0d189cb27d50fde0ab83f68c47026474f46179d7a19ac755460f8c8a17c2305c46924463b5423e8eda859b24f416646058c3618547c541a5a9d641fc0d240cfa536033c06b435780960d5a22bc46908ad18063cf965c825b05ec1af812c8bff133426490308bf74a141b044b5875212d22e3c5930992184c42285c687130dac1c4414982922e02067d2a9019d17c6417968e81fb03f47be45ef8a3a189ca3281572a8917ae04c8e9a8bb739cca8345c5869651dc2e745c3818251a42e740f189ea03c41104561899615822e0c53f106e13dca23441388263a4a022c04506c115ae2b58f428b7f1a74b5345bb9d42023476045778aee3a822d7c4f7042d166e009921b1d25161e78a80911d81160627b805b10fe138431085808b0b025c7824581934a1064ad9899f04fa1ab4849954d08cd15fe04b8ea88aef025c78a4573af425c0220cc4f700b61884276887f135a2694ad98a19133e1ab48a88467094210622b8ca0b1dcd15ae04c8ea08ad325a41e0456785b62ff21cfc8a311360e7a1f4c2db0d56492400341f1a7ca58440f8424f88f20fa41274561806e09c49c2455f842a3a5a2adcdb3011a36ea2abc4791d3915467a594a71d5d11be2dc846e8357130c0d5438780d20e1a1c5d63707150d662648358869f13241a7454d88e21d0a126c4770499045e2648116819b12ec066421588ee085206dc03d01b5084e033821289df49dc277449f898e127a1a5c4c90695093e25d824e835312dc0d441018b5604022a1c5ad28b900163ef80048657133c35142b3856619fa121c4c5048507f619581fc842710741094541874a503a11dcb93047514fe23f865a8a7312fcb7845299726242a26dc06509b5147e265896c8a2f457c4a44233ae36))) (q (ReplayFast.packedGroup 6 0x3a5a0d9c00d03660ac404682a10c5a1854163837885430e940468ebf05621d2425e831f1d76532c5128ea506f20a8415c84a103710c7e1d2808d1d7e1d2425e859305420ae60ac8117139e23d416786ee83673a4c15881b30c5a18541bc8a251d3506ce74184e50eee3a7423994f9097a0e9428289a7268606cc15c400d863e0e242dd800d0a1e02347538ebf084e107cbaf89a5011a12f40648eb6801b0e24b74850f011a3a9c3be8ebd084e050c2cc8db51b72107c03184bd0d6211cc2b194b91362269c4d287150e2e145447689c7122e263c9dd93cb2c76115475587c5001a141cbf4899b2a924f4c4b483ee87133a847498e8707123a7c2a384bd083e5d7c4d284b687133a84b7485471d263a0c25e836507110c7e22782b1063e532c2dd808d1d4a00d422c8ebf19c255ac2a84459811a12f425988ed134e11642d9456388e65b72259d4cb1d4a55ac1ab8eaf0d563aaa227c31f2dd23a847418e930562113c25985478c4e3a5a259c4bd06ca3a742598519934e12de0648e9689673a7c9a1956b23d6529c1578e8a889f3a0c25e877d1d3a0d9431684238efe0de218fd6e90b76143c18f8063011a3aec33f8eb6863f16ec7418e9b00ca014418f8e9686cb1d6423994b2863f12f42388493012908f62718e871d2e3a143698e9c82f713dc37686be815b018490d80ac82273a6c04b8f0e815b4a14056818902260ac420185bb0eee05ec25e823d011a3afc91b8ea702860b96167829321423aac30b81d3059200dc13a822f249601b211ec2b11d0613943bb80d19d3a3a5c6d992372142294c743802b004207740ef836506ba1b4c0688e84822705ec2dd85510eee08f40ac808d1d7e3af475b827708fa044a11ece831d3a3a5c272847d0316269c9a194f903673a7c7458e9d108a09cc5f5417b874a16ea056d285015905de7538ea50caa3ada0a5c44f1e06052c76640ad8b7206240bb817b0562156c0468423015a3af43be823d1d7e3aac3878275096e3a9ca6587811d4a06cc1bc40ad9d6e13cc2718325134e271c9a182e51d7e1c3c1248eab015a3a9c36985191d490b9631384f3097a0b9475385990da60c7c75242e5880616c4b36801f015e0b92211c17b031202340bb85b908463a9c259877d1d7e12dc11e8eaa896f1c3c0a1803704ea4d8441d878106f112ce0bd8189011a108c753855b02ee138c75e84b31d7e12dc28cc4bd02861c3c26e81fb1d55137601b827528e20922259c08d1d7a108c7538ebb0c2a05dc27185b9096612de75286d31d6d12ce2688ebd1d761d243bf8eb706f259043b586472b91108e046817708461df475f84b304ea47ac75544b3811a3aec2598ea52dee3ada259c2b10ab6331a211c2b102ee023475e84231d7e12cc755840306c6076498b90810752577c09744b38e1e09243b089ad08b30c9475b442382ee1d2416e43e18c5e14621e0c67b0f6d0b96a088059284a089439e8e22825f0d8cacd972105ca12c425b85e72d4604bc1a6c02508cd0b761b1871f065e5a2413084af046a009ca2942cd8c2a4d7a0bdc18902ee0dbc27185b91b6236b4741817b1d2e0b34743834d1d0a04fc05085210caa27344e289c924da2864927890113564ef4994832500f63a743be823d1d3e3a2cbaf913900760f042118421103603044b482dd13350d360c4817b069a3a7c0bb82b100920b3474385991d2e13cc2018e83012201946d9836f03f63a2c1f08e9d08fe1054147828d2d4248b40c095bd064e17f4173973b08c5105616486f72aba1194b6c923087c31c3c3138dad1b6212f4192847d0cd6269c61e9343084610841a796f90e623a8c4198643133612cc593434d859a3a1c2cc8e970c4e36cc25e877d1d3a0c944d389c7063f134431c84f30e3e24b402c851508b10b36158956b02ed05ee0c4817b1d0e3a6c0bb8e97059a05dc15885b90efa3a7c387847f1d2e3a6c30a8e8300ca1d2425e87811d46191c3b5883b10fe16746d095e51b3e2da42bd42cd9d0605bc2c9861500ca36b46d8836f09c63a74192847d134e26949a18917133e17dc145906d1102151c751877f1d3e1c3c61e834f0846005c4cd8569024505ee2dc818902ee0b34158823d02f6100c1b1971f07524bfc26e86fa859b05dc74d8e9d059a3a1474b82b108060c9429089a7138e0d34417971e859b0ac40bdcdb3198d05de0bb82b10aa205ec166808d1d4e3a9401a8ce11d7e0f8475b86550efa0c7c93689ab06490f8604685511d4a00d46708ebf09c60f82166c17b0aa20b3474f877d082905ee2a8817709c605ec0468ea5006a33842b18ebe8b671df475e4563811a0f842b18eba87c3023475285510efa3af432d8eb682f715440bb84bd1d0a055c1f08e9f108a3a5c313852102f617421f0c3e11d36158e27984878b620f7a1f0c1771d0a154474b861509c614841f0847d07131df474e417785620e242a8884502ee0b34031808d04ee338475396c700125d4a166ce871d2e189c1a5817b939a49b43b089ab055e0c9474591eb1d3905dea65817700c602340ac87051d7505dea65855b1d363a5c16689a713a653ac19284691d3a16cc0b1817702f60a2c24385631d16171c9b382ae859b02a474b94cb1d36012416647058c2a21142dc81ff15162a4c4668646859b271c9a185c7055e1454745944d26b20b321c4c3890a5e154427184bd0b72) (q (ReplayFast.packedGroup 6 0x15a44f2817b0afd15a674f817b1d05152e1b3833d0a66486c6dd84b31d7d0d9e1b38543a4360ac228bce830b363a821b3c33d24fe506428b921b097e02cc30592e31d8236ec75e8eb71d761c3cab489a726860d9c12485a90b4e4d047554517867a108690d8e82867b01e4158833d011a1082259c245023d1086a0c92e30a6636cc74f82450d321a1c2df904f253650fa19ec07905624b8c32e80b324fe182c52b9419011a01f625f84e500ca36c46d68e9d1d2e3a1c7508e9b0c3605bc2cf870f2ad230f44d389ad134a0064008801708424d0c48b88e311ee267c03e81231c4a17dc2fa8283050220643a6854b0679121e3028f9688b3116490d8eb888b3023474c4455aae61622227c27303ad0016013802b009214cc97197b5135e001221fc5a50441086626a84f70b4a154c08c871b0bce424c2fe8218861f122c955914729d20c44187940c8877100c32094c08383100c0e0433b93025502198c18f06760cc2215c66b0e1e12fc0eb81ad2eca280a214c4bf25c610a434186930ec2413c4d69769254d10a697186830d26413c1b34335a28e494c835417ba34a13dc10b842902f50916267886f066900c602d852b01621564018843f29d103de025824501ed07f63e681fc884f4d0c13e8595082314ac28b43f9818e1bd4a20421b89e611fc5f1821a869b154c1a6854287974dacb8392ae8783133c279832b2cf9086e23f84cf09e60cac10d844520d6007c2a191be870f05f4b91437590ce5f3c8d595a72df90d9e267853325c6162c2f243138a7e133c2f185df10a614ac1e0412f825e0ea208fca57023d0a5e52b835b06ce14c429582f9062651e4bf7423da7ca1dac43283ac8367191443186dc823f1c7c26885330b7e00ac9e69619173203e2067c71f0efe4f0a006c00d1e664a1400680cf23520d84bd2800d019e3cf427082971e6a46a427e8e8d03663b9c0a1859927de0a8c0138085282a058c1aa811f123626ac11e4297801a10ac06741b3a35213f47ed8360819f00347999285001a3d0c2718f33097a3a3403191a9052e3d040d98ee70b320d8406795871e6a03144d3823d9e720c240c540cf9e863a348d48f4103663b9c2cc814306c2018c25e8f3d0c2a033c1de80e11e6a107c9bf83cb187a271478c846908e6172479f85152cf1033e79e8f431e82050c031823d0c2a1c3c27184bd031229040b192fd138a1e1c1a580cf1e6106ce8d48f4306c205e45208f35036627bc79e41b383663a3214bc00d1e6646a47a1818906c20a5c0a88ee706ea0ef4a61801d09f613442718dd103120f7ca4a844708d21ad479c4375a9860074b5a8185031e13ec6e8820509350a5e0068f3323523a347a184e31e7a0a5c7738375070d06ce03181b2870f018c11e43758c2a0d842dc93f51482058c0bf8375077a5dcc21d43759b92018214bc3611d1a018c0bc8a41047b3cd40d9c67f1e71054627d848681c313841ba40cf809211fc8a386c129d2469406782e70c3102b60a881451dc5028e1ef8127046a514c070406194824fd427b805b07be0a6c2db82352909003603080ad001a4d14006932d0366003405180130aed028e0d9800d03120e1c15c823d052e028c7d783f92eb23e921fccefb1bfa0fe41bd8f2c87f3050c01b82752bf223c4476926d134e0b84a758fb308e61e047d540a3aeb2100c2dc80a31f250a5e0068189052e5d6420f96ed07863bd46f88fa307960dec79343cb806e050c36f43c380c619fc30a841f1f223bc4baf8c3d02862714aab82e10f023e5214bc00d2eb2100c00685b9052e3e34051c0a30713429c15d877d176e1dfc943954128de12243238b96852f018c33f86150b724c543be877f1126555c2448f950c8e5ae211ec41f097a3a84743823d1d3e5d7c4d28e970c4e032211ece871b66100c1638e9b2d6a06141fc82972d421df411e42c780ce0b1a1c3c1b3001a0e2420885b9070e018c20f800d05224554b5a96ed07863d5c78d803707963d54aa782750ccd0f2e00682912d6a3d4430a84df09a21df4bec8f530912008423989e108890f0e14896b522aa16e41c3841f097a0f2c18c8845084e3cb41e18fa4884f018c67081ff006e3c9a1e5c2912d6a5bb48aa85b9070e137c15d877d2da25f640bf818306da50b43bf81dd0f464b44aa184090592573c35b82711e523cbc23983ca88233a847478e87028a019c2cc84df083e0a44b5a8e9b0c2a07fc74f877d1d3a1dfc23983cb1d450e26006831f82f20a44042807f0962526218cc0631f5e3e8c33f8f90858f19fc74b41b3801a4cb4749800d2dd23de40d98eed0822050c0068189058e0c647bb870f0806377414890a7063e3c7c9579081048a12c49ab8084863f12f401b827509ba4d847ba883b0f023dea18cc1430b320a44b6882bb0efe5ad41aa81631ef65b9c7b997e3023d0b1e7a49155058e3c7c7bb82e5806e3382163c29127ae5ad43bf8f1f1ee615847bd41b39d2606cc20882b982f20c620d9cf791d26018c7a4815903663ddc0b58ce1020a002401a81ff1da2532c7b941b39d26025c08280d182f20aea006d285031200340d9840501a218b4150c77906f1034615883a50e9212f4068808d1d4e3afc2cc8143057215442018777074a023475f874905c903461588e8705421ddc26f80d085430e9474f8e83097a529c1a5926d135612da0d8ce9b0362) (ReplayFast.packedGroup 6 0x3c478f8ed104ea4904384816306aa021403f84b12069003e00782b080e73a0c74b854d1d35003e2dd96e9031201cc29783710efe10142ad83790202047c00785ab042e13fc0b3c64102fa5dd2080d69b0639003e38f877d099e047c2a8801b09820234b7a8db91b6a3af47538ea51d56574423986b1006a028416d827111e623ac47788ed126e28644b9898f1202269cb1d9429018216242b196f3001e014c28389ff073e07d44dd874f0cc219b438b899c8037154420f8e831d0e3a747428e8b00ca01443ac813d014200ec16d899111fe245c00d80c11446074c28a8e9b0352586432085dc81ef023475f407383121cac07b810100e60c6c3c14073820216ecb74840502ce023475e84730d6201cc755804b1716095c752813b09123082039c08d00e63ada0b3c55b08061c3c25f8e831d3a0194028817b08e61ac41b2948d060e18442c8827d2b7a4a9c19d82c8820316ec38784bf2dd2059c52b84050aa204047418ebd1d4a3adc0dc978b1d86181c75d41018ab605ec08041678b765ba4202855b0aa2059c0258257071e05ec7418ebd04ee4f820bdc38f0e1e12fc0468e9d0eb20d9498489910c22109a0b3c70f097e04047418ebd1d563a9c097c14109b90406387808d1d163a7413981d7265e1d6207bc5bb0e1e5ba4267818923d6156c07881010382154407b808d20d23aac75280370372054c761860f26c103de28780f71d2d04060c496e90b761c3c8f5855b01e2143c20f84bf099e0404201812f1d063aac7538ea5006e09d409d820105ea4d82097c55b0a1e06240468e870362133c32083012cfa40b40e68ea318de5794295885b1d2e57cc8df84710c660fe2080c1890e1e156c078841f23d612fc267855102023a0c7558ea71d4a0f3c83480372fd2080405082db26c223bc75d882f120216943208636820347ac0468e97011a03de238854a81e3488c2348428805b00b494287491d32023493a82ac805b4a147ce8f711d32130404680971d723c340168f9b09be0a4415d877d2d6a058c0bc877f1f323e5c7798f9f2a8611cc2cf887f2d0e1622016cf711d323e740168f99012e3c340468eb909820a44b5a8f972f163e2a016ce991f3a3dc48f58f25006e09d40468eb9012e3c3414896b51f2e1304031841f1f16181423880c9187a269c2c8859f11da3bcc036817927ee00b41c54005a50a001203dd34500233c340488eb8800b003400895d30562116403d8e830eee13d43a48eb7059e3af423e83a51d7e13042678eab04ea0014752843f1d7655a44d388ed044216ac05c4005874a3afc75582750c2e3af423e84c11b764b8c52b94190c023a9c75d9569134e23b49a197e90e663abc4178403214200141d6407b88b202343bb8e9d1d2e53e41d28e9f1d1619ac23e83a51d3e139427a84cf0e4a03c411090cf1d4616442d58e9b0c6614e474389ad134a05bc471899f0bee21f427a82930e4a03c43b68ea30d5a5fb2008c189001a1164008807b01ee05ec2bf842081ef486c03d833d099e36ec080804b23d21a741a380f7284a5fbc17b8747041e215c649410180f63adc19e84210efa3af423e8ec11b763a942608eab27823aec07195690efe269c4d68ec311da276c3fc887f0d5622c44568eaf07ba20bc122823d2dfa0eb4b2482970276312a03dc54300f6486c75f407b88420cf403d810124363b02080d21b1d4a3adc75e847d1b761c3c26081011d7655a44d388ed26860924755804b03b204747578403038259ac0ce81cd0c8a1e0a08ec2770cbd04066dd83c080f7108419e921b1d4a3b043388eab04ea36ec10d8ebb00f61e040e08ec30ed604ec0b3407b9d823abc09887811d8500460c4800d08b201e400882b1011a01ea071c77f0c360c1203dce9f1d2e0cf4750877d1d3a11f474293c106ae1c7c74d8e8b0efe186c75187f910fe01ecb6e849101c6040474385ab065e0dac74783a3111a0b6c6628d39072e585469d4101814205bc836813d13a63a3c48b840310de5cc41d640e39d363a84751887f1d161c7c742807d1d0e16ac197836b07463a3c446856680fb02840b7811d13ba41b203dc87f0e3e36cc26789ad134a276c4cf88ad20da20bc743874702020dac2959478802301e4006845905620234008401583b2577c0e18403262e0d8c191812e802306241b38e9b1d421c3c6d984bf067a133c00a8e9d002216acadd81c11d2e3a3c30d847d2dba269c9a1844f1d16012c8f481d92bbe08fc8b7936b0f664ba4b8e865d28da3894417838d072e195c253401186ce3a6c743816f0b3e3a747508db3097e01942678e970c3611f403e8c3d0cba19ac0088e8b0db632f413e8410802b3a5c3388e8b0d9e06241b38e9b1d421c3c19e8e851b6636b46d8861b082a3a1c0e08e8f0a960b6c13985690cba5b3c5018a0714121d844d0893513a2327c003800f002a07541898ea3107a21fc8a888ad115e01ec3fa89130ade038c15943138ad21a4c32283128ad311fc2678baf20d647fc2238531003e528a2a5cea11d163a3c13981a70f023a8a20ac61b0ce23a2c23f8db309ca02842cf816f0a9615a474784030f023a8c836887f13a6276450c9139122e09f4091841506aa56b22b4c0a100760b6c09e8a2312322404060857d0179152e2cf861b097e0194ab48c3d134a2ce44cf864520da3a8a1b3cdb307810cf619e83670a96))))) (q (q (q (ReplayFast.packedGroup 6 0x1425d815d09263b2cb708570826704bc8d4813509aa218c32281331e6a3cf4002842d1e72120c30d854905fe35c2099c12f23522904002842d28561dec11a8910825f3cec1d28f4309c60014746824d1e71048623386f508c5047627b822b1481029641a8715122e267c22994550bea26d4052854e8203011c958907105d208a2077c4190b11038e9fa96ab2b1a451c37e822681af16948a781852b0e19049ee96b5031e530c07781cd2056007412f80d681bf135c81692cb0c82169427c9375046e04040c64055891614ec6b6403182fa16c4095801f00dd00b64e385992c9609e2006d21b02090016002800d250a3cca006c0051e66003479d84cf06c200b401880f11e7a3a3402a8f3509823ce41849569017326f44d2405580625c4c0164031800a0d840168f33001a3cec0c48f43006201547a093bb01be038c0908f3480ab00147a1802d1d1a3ccc0068f3b01723cf408e80551e690476002800d1e763ccc3958031099e09fc3c340b986c2169427d88472d6a02e4a8383d9104a0e14180888e806300147a1811d00623cd4002800d1e7600b47a0813502433cf402ac0051e72186c2498309083e138c1b0802d1d1a13040318f33001a3cecab494b9135a26942cf8a19131e3b9ca0e81c902f2013c7a2926700fd00c6002800d1e763a34260802d06c204747a081351e7a3ccc6e8818909ee4fd452085c1125601540b1817f00623ce477383bd08d25f9a08ec005001a3cec7998e8d005a3d0c78c827501723cf42608361023a3cd420f870f09c6018c6e881891e720c24bc5861b2ad23cfc61e89a7085216442cf88ed077a3b9c35581031e6102e62718361098213ec42396b5283224ac43e827d077a44e450d80b8823b3c6413a872b00b613dc9fa8a412b0e24ac0b1817f1e7a3b9c9208ecb24fe4b8c30092530e75040626b821d0e4213d49658641205a065411b8553026503c62d296b50446211a071c5a50c82175a06fc671234a1a749dd94bb0a8100c627b95cb00620cd202ad41b2445014e23f8be30a7e176a016d1a9000b00140068f61221200340028f611d2200b40468eb1265a3d6c0298f5b1eca3da40468eb1012e3c1426097591ec65e2c7af40538eee3da402980971e0a023475897591ec601541d98eea80ab1c3c20f84c12eda26940788f5e805b00140c4802d2ba60014990402d9d2200b499080550b0901c6113848b043253a202ad587061d00b601680538efa3d9a016cf69264213dc02d816b0e1e3c143c0958b2b0e3dac7758f630b3e003e31086f2800b4a140068005005a003c99683a50a5e1ddc202867300a6023475e8ea508e602d475d84bf29f23aac13a8055023a0cdc05c4055897e23b44d395691d6d014e20283a50a5e02d425f8072801f0034002802d001e014c08285770026163a029c005001a00b400780df00a63a847bc8faf06623e943be8fab0ce611cc76f84c107665b4477d813b0efe0d542cf80a1024211547d94053801a001406f802d001e5ba40c482912d6a040409784c102f619cc02984a10e1a4abc02a84931f225b44bec877f27ca196424495571f1e0e647ca405585225ad41d98fa31dea37c476c8f2705765f640b1817f03060774514832704e210247a882c910de0fcc1d8405383120014006802d02f619cc1d9805300aa1304031841f2aae038ca5c859f1dee5e2c778405582f613047d4978b1f21014e031841f05225ad403c8fa31dea3e846f88def1bd63b6415d96d12fb21ac401a80a102c605fc0c1835503a60774b4c8327123a24641948a1911c21d3c3a8805300aa01c20bdc4c105225ad41d984cf0efa47ac0dc8ef91f463cac7aa97e911d65b842498f90825f0a44b5a8e9f1d365b44bec877d0efe4f9432c8e9d1d4611cc358887f0912361a080c2912d6a0ecc7498f731eee3bb415d877d0b3e058c3bf86731ef65c0c768887f2fae4eba06fc02d001e062406f40f18c36032206fc4bf05220ecc08080df1d4237f408f8f2d04ea03c47d58473025e02e43398ede825f5ad47d284bf11da269cab48f9281e33cb413a83b31df60a44b5a8fa50b3e12fc26781b91eae5fa447596e10e1a32ec76f92410e12058c1aa903500fd037e080872b2dd21c3c0bd80f101be04bc20187830c8a06c61ba9578825f0a44b5a84bf22aa3ca4793978b1e45037e14896b507661cac0f0812f0806429c3c1957910ce14cc06f83b0825f070c0d8812e838712fc77b80a709b906c625f96e1140623ac12497e91ea504be25f8ef51ea204bc7d040f18e1e107c14896b5076612fc26791eb037206c46e68f270c7a3c6c07888eb023a3b220dcc2910806429c37f8707088e0074010918124bd06c613a80370e1e06c40538ee926c220f437541b184ea1c3c20f84bf03625b841008a0311d65b3cbf4865d25c63b320d8c275006e018c38784bf099e3d446f897e9028203c447588ef26c23b649bf8901105e20f405082db0b223e9c060864525ed05ee387810105225ad41d984bf2dd23a1c74d80672dc2167c4d280c5132228440bd8e9d08e61ac4902417b87663a1c080870f2dd212fc14896b51d365b844d287811d2e3a8c238853882030a44b5a83b3097e5ba46ee8e931ef23bb47b9870f02023dd408f8f1f006e09d426e842b028208bc8c98f48823f0dec8aa410187663bb414896b51ee6167c6ee84bf23d6) (q (ReplayFast.packedGroup 6 0xa24bcd81a31d16455474181c51d2606dc274811b1d0a3a1c05094f90c06014474b84bb27e6260c4c49293131e240c4d494c501990716144979b03463a2ca7c8ea122aa06dc742811b09d23a1c2798e9701420a2425d852327e605744c5898313123a8c3b0924f1206103c3d080c10f020b5c09782d30cd226320d1c273034506de1448db30c8206dc02381d9037214b429a8e730d924abcb148203051a40b45109527045906e62f081f72c5106de1448e8b04e60a24bcd81a39c0e49ac750898b0ef21d849b18ea2803700c4884801a83071df417140d789aa561c8a788472d6a13ec0c783d9058240aca30401b8062039c002801b1df23a7c0a080d71dba060c79591550a5d060e74f84bb2ba223bc94994651f21035e74f842d01ae08a200dc0310c82039c00284bb085a06241d284d5278204d438f877f0b76156c05484e900364ac4b4a877d2c520b14101970d025e12143a3865d0a1e0de421a86b10a16262c47195b48037062401881350ab602a408d801b02570a74745411badea3a1c09e8e84803700140738031278204d408d81890ab602a41d285bb0efe036c095801b06f209c40ae8e9682570014235850e80370e942dd871f09aa060c1d0877d0035046e337877d2e1a04ba06dc1c51d0902a638f84d50b4a59f4a21902d0a5a215c196403181ce001405481d301b63d547a78031100e4e0c78d867505e6019420e93a3274e3d5c766954f13064cd2018c0db03a6046c0188ee88237039c0e980db1e9e02a47aa80050b320bcc25d841d274e3b3409f852702363c6c16894f906aa3d5c98d891f09b5046e2cc841d0dc6523caf689830ef25d7c7ab40db83a602a4073800501b6046c9c1812b1f363c941398675274601bc03a8f9d003a008425284ab1c0e5b3c12e846908d63dc4501827d08ca268418a412ba3064e0c09593a3274e068c30a8593036e3b7c796867508a106de2c98845097610740db81570a4e07fc37180651d5506de38785931d923a9415785bd1405068e7d28ed91e4e1c3c1398d1282573e8c2c98615274e01bc03a8edd003e007425284a902ae1a341f281ab02563ddc23489c502c6118c4cf86f88237046c7cb8ef31f36138425d841d268a3ae49d3816f1dae04f432793d51f321c3c3bb8f9c82370924422841d268a4e9c13f811b08f2068c7538ef51dee01940ff87771df5068e23c84bb049a0ab476f87771db5046e9d3827f0372046c76281a31de9046e42284bb055a3b7ca7c820d1d91036e0e9803101ce074c054800501b6046c23b8f8a823702a400280e703a6036c7cd811b1f3a1de4a7c8f9f1e4a20f40f5411b8152001407381d301b63e6c77993a71dae028409e803d09c612ec0db8f991c6255bc139898325263c9492789a9252e0b4428283550406184408d8163144106de0db883d0f023e7a0dbd3a71dae00f425d81b704e63c940218247211a4daa0dbc70f1c0e5cdc0db8f2481b74d1412480db08ee11e442284bb274e09fc1498ed5055a3bec3bb8ef6855b149c2cc86e30b9e2714927932906aa294c1688f2c852711dc778824d8e1e12ec20e85992ebe280c4e286f10e61036e0dc84bb274e093427280db0c5a14144d389c7130a0d2c9f58ec481b70a4c06d8efb0ef23bf2149cedf0ef23b820dcc845037109fe0a281571d8909361e28ea68373138c9d384bb03720fc42f78ec4849310b48e58ef910024e9c76e41d38152039c00281d503ae074c124824d04563a6c12fce9f01aa3a5a126c31f01cd09260eb84bb29965d6411b8e9f1d0a21142f78e96846f10b41448229a396428a0ebc8df1d1d074e00280e70152075420e81d303ae08a423c822b1d3e3a1c74d8e9d00ce04cc0ff87771d4108ae14480f6845310748518e9f1d0e3a6c033813303fe083475094f90671075e00280e7015207540e9841d03ae3a7c7438e9b00ce04cc0ff932d1d41075e00280e7015207540e9828903ae08669968fae83af001407382890e92486c18c8f7683ab3a641448f9a83a75d640e9418da1463a7c7438845031a075475094f903d60ce20ead0a31d0613942cc80671d3e1c3c106895f0d720ce432e85a3025d074e21681d323960a24bcd41d3a1463a1c7418e9709ca0fc2054d437015106e677888011da902a60738005031202a4bcd800501ce06240dc80a901a257da0dcc0050312039c054979b0152074cafb40a9874a06e40eb82190cfa075474c8e8f1d363a5c38f85930c2a10c474280a91d0601941d28ea11b6619fc7498215006600fc74592af03b24d64147940b0721088e01f8e8a843303440dc41d783720e94a6597590b76075474c8e8527d64a4c4d4877d025e0c9474b41d5811a3ae41d281d48373075c74c8e8f03723a1a0ebc42d03ae070c29e41d7874a074c0eac08d032a16ea0e9c42d03874f5cb6897d90576009c3be942d06da497cb5296a883733a5c1d28ea109c60fc20cac4e3049a3ada0c6ce991d1e200474241839d263d241f69106826736a40a18c32825f441c74e40e7825e442400280e71e7a04cc7a0847b1e75039e002842d0cee039a0bdd75f138a5b4a073c00502660a7c073812f02f600c4773417b800a04cc14f80e71e7612ec0bd8ecb05be5b120bdd3a7025d04cea1b812f86c200140928005085a19dc1d2812f235204d479e8f43000a12ec0998f450b1226942c08f351e72) (ReplayFast.packedGroup 6 0xdbc44b864303a246ac08883430f02122c08a8cd71abe34bcbe481fd00a9017e02f842d2f360b8c144877d2395017e115812b0346156c8518e9700be071430d80db1d4207040e290a31d0e167c10682a081b7186c8518e8300ca3a7c2ad84bb083a30f49a495690b3e3a144d38e8702be2614935819a80bf04ac11581a321463a0c2728e971d3e156c201842d0c8256f40e6815d1d42017c06d85232ace4a4c4d485390541017e0c3877700bd05762018641235656f48518e8309ca3a5c74f81b101b604440ae834306f2219cb7e41b1880619040e681872356156c0d883790a72269c4c2926b03360bac023823f092e081a0d8c4030361068e25d842d2b0e574c9fa830f038a09f43c081a305123a840778ea2841b428c74f841d1d06019461e8ea1097616244d3898524d60832115c12b03aa12ec11581c5048e428c12f4247880610b4ac595d325560c3c12381c305120862123c24b08060b9ca93810906a6191a115c1d52b0e428c7418e9709ca06dca6584e9042906de0ea862721463a0c27280651d3e10747438599187a3a840db820da9f2066a0dbc03f042904ae1d2820d08065a6c11e886f2dfa1dfc25d842d04561df4a0285bb06f206dc245850b0c225b744d389852e9210cc09596ff09d10836106958b2ad608de1d28403047a10b43be848b0efe0de43239543018e261c0e8420d841a0e9420184bb085a08ac2dd8229045b0e94201842d047a1df4245877f06f2191caa195271022031a115c3a50efa0c3a106c3a52b0e16ec20184bb041a08a610c808d032a3ae210cce991d0e073c742420d874a561c27984bb085a05b4097848b2b9607fc4d389852e9204acb7f8741242507fe1d285bb08460796b7981e51f1505b61d285bb09c61b3c0b69107007e157c74c401b88ee10b420e91cb2e5e3bc47c58ed500363c8a0fbc4e11d7507ae77d8f9d2eae3b7a0e1cef91f365d5c76e41b5a4ca56e20d1cfaf01de3ec20b6c6cf1712441c745401b8a4e5d7c33c400d81ce006c006816d2212041404b82b11d26004c996857682db039c00d800d2212150a0a5cea514023ada03dcfaf1f223ec40ae8edc806305ac785400d8036039c006807b001a00c400d80e7000a052c9a293a7074a00a425d81b501223abc75288450bde3ada0a5c1c3268a161c9d3814b02da10bc94c81a31e1e3b1c77f859307f61df478841c79dbe004c76841c3a74e4d142c381c302db05b401441b589763c0c76388450bde3c2a0b6c70f038e02447578ea5108a05b435e8ebd0cba19d40da8eaa838f3c0c76388450d7a197433a86691dfe06d478841c389b21c7ca2b8105034702442d9816d1d49032e1438f76801b006c00680e6815b3c3404b8e988063006c05680e7000a00c40069345031a0044a1b842f0052070c23c8a31108a0d2c12689c50b0e493c52980cb034603320e1d345031a1664033841d146230f4106834b0b0e2714a7c8a53249e3bfc75581a386aa54fa066c7771d79032e3bb8f10801b0ac4996800d0b3615da018c01b015a039c002842d00624d1406580cd034600a40c680110b0e09344228a3083471ddc46e40cda68a02b420e8029031a019c0088599019a11bc61e8587146253e41068eab01223bfa066d3450ef203342c3418d9dc6024475340cd87c212ec20e84e30e1e141451889a7108a271c13c85d30ba102b60568f4f1e1a04dc77940ad815a09ec78140cba86e00c600d80e7000a00c4158800508f211a4073842d00f2032c9598e9d2b6e145a065c0e7001b025c00640318062032c74c8e8f1d3e3a240d18e8b031a05aca7c8ea0819703b44f24031856213ecbec802724bd006e0189109000a039c01880cb00360334bcd81c3076608aa0e2ce9b05123e8a0e1c183019b0ecc25d81c321463a6c06681d71b66057c0398e92819b0ecc8518e9f019a0ce20e1c3b30b560e9410b84ff03864af40e281c703af3a140e9d3491d2d071e046863e838b156c0af41c38b5650ac0db92bd025612ec01f824f06f106de3be812e819700c488480e7000a10b406581d70386154206bc141014d032e00d80e7000a032c144979b05123a1c74d859f00ce107406b94f91d4230f407bc61b1d2d035e1448e9b1d16033674b926b252626a425d95688197006c01880e7000a0624065979b000a062407380310036032c23580cd1eee486c07b40cd800a039c21681c32bee0012065c0cb1d3e3a1c38183a51d423a6c27084bb0c421df42828e9d134e26944c2899f2e9241b474591551d05032e25d80cb023603348aa90a30efe135438f96290e8e1974165808d0d5e4a4c1f58eba819b12ec216841d019a070c90d82911e563be47d18edd2dc609c4bf4859f248223ac38481632dae0d5403f870d2069033688383ed0539032e065915503b2011c85193fd0e3e0a3414782c5279a06740e387a32459032e25d842d083a032c0e1921b1e563be47bb8fa32dc65fa47c888eb2dae124c10c40cb885a441c367848b019609c414e40cb811a2f740a08ea6803700c407380050312033400d887b003e10b4a6591090b4a56ec1c3975902fa0da4065823701ae06dcbcd81a31d1506de320979f047e45bc9b587df07a64ba4b0340cb90f602bc32094cb09aa032c64c968e81af08dc74f40cd8062442401880e7000a075c1d280d70aa1006e0189109000a039c00d80310312))) (q (ReplayFast.packedGroup 6 0x23400d80cb2e350236073805500261c3c005800d22124e9c0c484e30e9212ec2168097011a14144d3898524d6031c0658f711dda084c0e340cba7ea29048d280e3052a519a063cf251dca084c76440ad8016039c88493a700aa1d240018f131d7e032c76e8f9b1df218bc2b9400b8006017c092800b055600c202fc00300be01d6155812480070e94001943700e315ac15580550aed000e00184d500ea000c05680710016017c15580992352282c09a8e8503a63a6a056c0032212000c1d280712dd210b4005805f055602648d48413026a4acc7438e9b00ce167c74b84bb083a186c0634003a86e0e9403896e90016017c05682ab0132104c74c80031d2d02ce0bc963927ee0da425787648007017c10a800309d219fca6585ea801704141b082b10016163a056c0ad00be026474c8e8700ce3a5c038805f0556104c1ed91a9074a5ba43958df70cfe08542f5803309d213ec0c294c3031e087c01382052be102b61d280712dd210b400682ab01320e049598e991d0e0fc474b40a78e0253aa052ceb70d423a92038d43700e1025e7868ec71dc60f84b62408d8c6a0f847c5407180620aac1b0803105560e942b5803105560e9404684d523520f6c520813509ee016c0bf807110de025c23382350cad025e27b809680e300c4155808d235204d404c8e9b148205e4743859f27ea09f427b83db09760e04038809d1d16042c01f824f10fe188407784250f5211a42a291470d5a1d5204ec64510c605fc74d872b1bee0e9410b829b093616a40939365112a236c1a283771d2d025e15f823b176e4f8a046c03101325e6c0468031055602648d495871d363a6452081791d0e03841de817f27ea09f41ed872b1bee12ec07784b9080e21941d882e70935023601882ab089a02648d483811482561c6d88dad1d32058c0bc8e9b1d0e5bb4099979b00ce185427184bb083a53ac0df81a507e252e44d389a50a4a146c052407b8e3e01c425796a92c525e34add801f009901c6b4a92b1042e0f449ff404dad2a4ac49b59071176e0f441f9403180aa039c002804d00e20ac403d80972ba600c4789407b85620e9403d8ea11d3612ec9fa877f04fa2434077877d0aad01ee15883a50976025c089857727ea09f43bf8f1701de1df4a2c4071856201e4ae98516809b015407380050312013415880712ba60ac403c851713ca00c6076847700625cba038c42d056246943be807080e73c54771975f1e25013602a800500e6062400280e7001a01540268481011a01ecbb182b0811b3a640768f9a80f70ac403c8a410a2e058c0768f131f22064c77c404d809a01ce23b979b012e3c2a026c3a509e610b403982b1234a016c0c791c12d92038c026877d091612b2039c0ad07c20ac41d284f3085a469402d93f51482063c8e080e305ce1df4245822708c6494c4f3855301ca5ce46718d771a5a117c0f68f2280ab0034073800500aa017c0378033003a4e0c9d39109286e100c03d807301b65b8cb8d808d013a3afc7cd8fa30c763e4204ec4bb02ed02367b88f6f1ee603547bb4073ae3601bc019801f27064e9c8849437080659b40e180730256137c4c592930ec226a404693a303d5023620184bb0e1e079428281150c2207448d5811106861e04b7e8cd72b2d01eeb8d84bb2306530c0e196e301b605da039cf711dda5d5c768405f80aa0034073800509760624b8d805f00f6156c046852f2146029c03990a31d06014474b8403097619040ae81cd23563a840b181870ef23a8c31986db0d9a5b940cd408dae360e94b74808c80f7003400280e700aa017c21684832e3610ecb71808d038a029c04e81d7051202cc49582990cca01ea059c2891dba3e4409d85230a92306cb1e8c18813b00140738055001a5c6c0c4805f08765b8c04680a7038a01e42dc842d0906067c1b7841d0166282c0978e9f1d2e3a1c04e861b0a92019c2cf88fb187a24847508161241251bc60d412f9416018c1448ef91bf23e440978faf229a0a941539691004a0074b3f412f8c36167c25d841d018f124ca5c40a79d260a247bb408d897621bcb7e808d09d210cc94989a92ed2100cade91ab2f79023643784bb2dfe02343088505134e261421980390445023643796fd2b7a39bc87b405fae3612ec097805f0a1e08dc6b1807280bf0ae409780db2e36100c25d80a702be08b42748219011a017c75c40a7825e036c21684832e36031c0b6405fae36017cb76851d02e2147c053416d825e07540e296ed04be0a249968faf07863dda063c403074a08f43be877f0c8e56f460e8ce3130e01ac0638ea2825f55acb8d840309765d640af83a5025e08a42dd415fa14606dc74b412faeb2143cb8d84bb074a05b42dd812f03fe26944c795dd1d720654741405f9ede3b540d78ef080ab00340738189000a017c037801d27064e9c884943700aa11a41718a4b2a3a006a02ac00d01ce0624002805f00de00cc9c193a7221250dc201934500aa54740af80db0976070c0bbd66f0255057e27281f681b70b34243405583120014073800d0806017ca1b9109274e4e0c0378033268a007c25d966d0386015406d812b13124a4c93689a90a0a13940bb8eb8825749acb779482822b3e7c77e81cf1dc1036e28094a51f3e08547ca4055800a003407384030312017c9d39109286e01bc00f966d038610b429d9383033e) (q (ReplayFast.packedGroup 6 0x4a140128e99001a000c002809b020a133c155800b0e5616444368788804b4a140018005055646a400680251d4213f400e8e9b1d260a8c04281631d2e00c62388549014d0096942801d1d3618540068e930006001400584bf004a00c47474025a50a000c00282ab2352003404d8105004a3a1c081817906c612bc0948080804b4a140068e93003a0b1c74d401d801a4a1474984df1b5e000c00282ab07b646a404d81050016530cb5a84fb003a013c13e80251d32133c423914f01e221f42a28ea12272284c195899308ae1112012d2850a8e0092018d3fb0ec226b425b4025801a000c002809b020a0aac94291a929860094b5a966d1d0e019c2cc803105463a82018c00d250a3a4c20f800b005f168461e400d805e4a14006402fae264a1400180050556002c3958ea10f0e00c49428e9b1482000c00282ab06c205e4743859f09c205fc9fa827d02c6002c23f94e9228e151435697a9142a275c14585f51d32184401740318006001404d9587250a3a22017c4cf0ab208d405d402dab720bac0ed8373041100a61368cfe80235e0403b400b8016000c00280991d3e4a147b3400ba86e000c00280991d22004406c800b0912000c002809906823a42008c003000a02641558e9109a20f6c005809b020a37dc014802d0062218c00880c310d900460088003000a0aac005802901323a440168673077a3a2c74e8231074a01c435882511d1e0b6c01795c72842322a017c003000a004404c8e8b0556002c0148e91005a19cc1de8e8f05b63a74118847304a21344244802e80630e94001800505561e2a017c443190e14c417d402d8022000c0028099055646a4005809b020a0e9401481351d363a4474b854900e2124c23894c9077a1a3c74584d12dd21c7c15f877b1d1e042c16d887f005a1d4c13e82b5005e007c00e80212f1a01fc131811b28de080c61a402f888e42c483d85312c7a0bec644402d8c36285450c89d7135a17cc24895688053000c002801101323a2c00583a500e20aac8d4809b020a3a640148e9d04a21ac4118802d1d1e2edc3658c81057a56c464d402d8006001400880991d3a08c400583a500e21ac4132802d2b8e3202016c003000a099400880991d3a08c423982ab1d22134400583a500e246a404d81052dd2590c1de803b05b600b400e94c31d3653ac4d389a51266263cbee81ee805b000c002823108e60aac8d480991d22112c177851513221a8cb1d94c70bd500a60018005002202641558e910d1e3a6425e84d100160e941ed91a90136041420f96e9005214a4181877b077a3a1c085813f0c5a00b428c40298006001400880990b42000c00280991d221a3c74b8003000a0264747871f1d320aac74884d100160e941ed91a901360414b748df7050a062c31389a7138e00a405983bd02ae1a8cb2f86630bd500a674c8e8702660eda008c00b00063d6c942800b00060044749401b857e01ea005c01b250a002c001800505562e9a00dc00b001b000cab68004801700340018f67250a002a006d437001737dc00180050c4600341d2805b09ee4694001800505560f7c00d93c10b8216a42d39479057e002c1b080990702020404e878a803700341d2805b09ee000c00282ab00360d84040958702f20182005c05b09ee002a011c71f09a209843a380212b12089200dc4f707be11fca7482351481004604c8004801b000c1e480048017028c84940038006024c001805507fa002c88480308017000c03c800d0022002c23b800d005e000a005c0030122003400593a71d8e4fac94989a909ca12ec1f08504801b000c04980548017000c03c805f0561000e001800d05560a7c0118eb90036002c3268eba8017006c006800305560a7c75f800b1d82008c75c84d7043a1c340148eab21325d42014c01b00060034155829f004655dc75c4023801a0aac001829f00363afc84c93831d5600fcba88499012d006e0018075001b006c8848023001a006c02a80e700523aa475c8ebb274e3a94a448479019900a6318914c8047006c073800b268a3b02006c00d01ce006c02a93a72212008c9a28eb31d723a9423582f10051008e011800d01ce006c88493a700aa574c7548eb921323a943178029ad8a00a2011c01b22124e9c02a800b1d82008c76f8f9d13de113417881af1df5008e7bc8ec12e5e016c4f79491274e442477d81631dbe5bac7ce401b80aa039c00582410aed002e00d80930046000c00d82ab053e002c75d80730c9a3692039c00300360aac14f80231d7601cc06a8eb68047000c00d82ab053e06ec00d8093003601cc387800b011a4b2c28a802309ae000c155829f252e3aaa046c01b0126000c00d82ab053e138c75c808d1d4e532c0524097842a3ada046c00300360aac14f8eb900e6002c27180670b3206849c18eaa80e7006c00182ab053e0e4a017c0911e1500a61b782a88037002c006951d001644249d3805509c61d24001841d003601e40488029002206340398ec70e1e04fc2cc8213138a140c0d5401b8016039c88493a700aa138c3a484bb083a02b4387808d0026006c21b802f020a3bb40e397271ee500be2718a4109ee016c0cb80f3005e53a450c84692d390236056800b22124e9c02a841d002206347548ea50c5e05ea00dc0ad00164e9c02a801b031a052c754401b8016039c0069109274e06243a48003085a) (ReplayFast.packedGroup 6 0x107c0bf84750d622644476819b024e12240958cc7018e0e0c13c8c210e1a5ecca9d419b899654ca0ccc0490e3e4f1c26886390a6e51e43db874703be4ff449382c3191a32bc0f68c82819f134431c84f30a6e51e4067892c82ef11fc02491ff26a61122091c999291d025ea548096801b00340cc8112801b46a402792db009e04f4006800b295203743be8122804749bc0114123813e06548e78155099609d4b7b935111de23c447a890124da048c0bb819781e255ac06341778a42166405084db0b9202fc2c18ad282474d4447596f70996019423f807501e24dfcab58599018d027e29081550996049c03e827105b623cc47796f712e6240419980c1018e027c08580f10b6221140be892f0739037600580608047174424885ca801b46a40058189009e52a4006905f01b20184011853b02aa1484205848b1831008e01180d880fb0574ae8812680471344265874902aa1484091812b0e3e037409382dd0efe031c05c85990c52172403e89c501e2493c279932928220d542d694950045037638f852102aa132c06e86ab0cba23c43a3877f24da20bc05c86290ba1048e0b6807502fe1ac44c889970efe23b447180b926a21fe49e2400da952018408580732a2e4b6a005c0552352002c006819702ed02a6b4d94cb0151002e02a800d001646a40bb8749013601c403981950816122c26384d503365d244c5898313b6267c3bf93c1017203c43fc887f0c3a41b445680c7105e42ccb3993e52c923622069c06b1895006696c964901a5003600591a9031205dc04d80550a66003409584b2801b295c29984cf2cfa00dc971865d09e203c4063810b0b3e05bc38784cd04ea1cd45018a07141a493cb6b893511ea006400b97e903ea048c09382d706aa371a005d1a9001600340bb8199032f1df40cac10b051201c2006c17725b6002c3be81770312002ca548199239e00343c08194801b04f410d84cf0019065613a84cd025603c405c94350262031c0e08126801b19042d287490f020034add817d070e5364815947f0c11003613a870f027640bc9b0400ba352065c0bb905f001a06540c4817703321d24005840b091601c41dd812710de100cb4d877f0ed60ec407880b9280a5712005c19b025613540d0886f080609141d883ad0a620a5c00541a1824e09c416d812702a64f043bf80f10172187436c80c70b560e8c5eb419b80ea1224aaa817f0d62265c471877f01721fe43748187278a33a411792d92d2d00360068197a5b605da006c19502ee066482f8197024e042c095800c832f054cbe191ce832b52a40bb4193931e05fa0c6c2db11de24041994149824e052426b82fb0fb61f84b3940fd81fa03620c5c37d2c19061e23a817f132e238c893417f88ea57720bdc06102ef44240274003800611020b8c0030bfd05b600182d882c3000c25a40fd800603f20afc003074d057600183fe8297000c18b413d80060eaa099c0031c3104be0018dde8257000c6f24129800638b2093c0031e9504860018e148237000c81c4115800640da089c0031fe904460018fe48217000c7c241058006462a081c00321f103de001919a81e7000c81940f180063e02077c00323a1039e00191d881cb000c8ed40e38006439a070c0031cb9036e00190fa81b3000c76940d580064372066c00323c1032e0018f868193000c88f40c780063bba05ec00322f902ee00190248173000c7c440ad80063df2053c0031bc5029600191728147000c8c3409d8006459a04dc0031e4102660019184812f000c801409380064632048c00320390236001900c8103000c70b407f80063ad203dc003213d01de001907680eb000c7b6407380063e0a038c0031eb901860018f7e80bf000c79b405580063c22027c0031d2901060019030807f1fe443f8c4a801f0b6c007403184e6149c0ab86e6805f0b6c2cc80a10b8500960fc8a4e803b0d74529400f814204f42bc80bc801b070409d97c28017100cb7e902d1cde4d3c17c400586c60ea2001c003000a003404c8e91003a00340018005001e3d6c1d782ab174e002c7b484fd2f4a3d8c151808502c600c47af400b8006003400280991d22002c00ed1091ec1002e005870f0006003400282ab001e3d6c5d380991d220ebc8c18eeb00ce137c20f84bf2ebe166450184a32f12246c7a393831e3a09a42ba94db1ed620bc0378407075a01041aa93291d9d003e001800d000a0aac5d397130006003400282ab174e000c006801d1ec6002c7b4870f004a0014155872b00b613dc04c83af1d2224ac775859f001e13dc02d8f6b0c8a1e1c09084f7272e05fc11a85590a12541200ec003001a0014155801d174d00960068003000a0aac5d3800d00063d8400e97130016000c0068f690e1e3d8c270800505561cac52093f502c609f43c387a90a8a0a2c05389d908d22864bcb9146803b561c0068003075e0012006c003000a02640018005055600349428e932352007474d80251d2e186c00584bf019211c405c4025a50a007474d800d1d26107c00584bf1d421c3c0128e872eca269401795691d2d00be942800d0b423a4a012c00b00060014942802f1d1e09b475080251d320aac8d4800d1d26026c08281c91d2e042c23881a6805f4a14750801d1d3600fc07b9285004a3a640068003000a026c082800b1d26107c15591a92bd23a1c033802e807f)))) (q (q (ReplayFast.packedGroup 6 0x488c52b9641091213d4110801d0baa33f200ec06f0172007409380d7107a312200ec403003a209c340411981e2133408c9435018d046603980b901e201ac2d595bb023e01d40b684890aba15242758c1b0232265208fc5ab099e123208cc9c10a921632037c27500dd045e0cd926f022d03fe41d93b481c7011c08380a383b257ac362408f80f246a4027819500d701ac02a40898b560462035c08f00d644241dc406b80be02240358061000a013c06593a70a3a18ac216810d0a7603f45d187790c9501ae035807080df53e404d406b81120196942804e807316e426581710229005e264946c800b00140448016801b14840714005800a4e0c027400580160014027803902f6147402a862b01360034a4e810a801b130c278870f291e00344c480c724da05cc028d51d024d00e6005842d000a05ec2dc851d0a76005c06c810d01fa2e1a00bc00500a9003609c81652fc25c52005c113009d0016035800d00de067c03c806b00d2002c002806500a2005c03880f1025600e428e85930c2618ec03a8039008e062495881d9051e06d4093815903ce4c64171406f802e0144032806b033e01e4034800500165a54078861300de0d8c038808b81b2116c063406f8c26164c03485b902ba01c401c851d03ce1df4205406b80a250dc027406580ca01e40bd806923510196032819f00f205ec034800b000a01443be848b00f2060c883877f09de02e43fc8ce900d6308a032c19f00f205ec03480fe80a3047c9c1811f00a2042c034817b0a3a005c032806f024e028c2c9808b0135028e051808b2a3a5bb2037c4c30a3a1074387884500de028c3098a4480df19d4a4782732e210146089811e80670654027401780a250dc085813100a201a40bd806f274e007c01980d92cda005c063413182260142091d5bb2c11044e942807080a301e408f80510efa46a2028c0792352067c03c80050816044c02781890016014428e959d1306263c927811f0bd2441c0bf81232d2a4c540ec8355025601d40cb81b526520362091c19f00f200142058113009e0624028851d2b3a047c4c4926d0b72049c0ac81232996031c1ca81a48247122c205853b1831047e0cf8079009e00140ca91a88227067c03c80ff800a01c2070c4c90b89030626486d48117131404540b3a1fa02ca058c4e7234d02a62cc92c080b3123c02c4019930e006204bc4c308d9025616a811e80bb0774a18405180e2102c8d4910721460144030812b0151014626380d900c2277c9e08983032601d200bc70f0a3a130c20e84f100ca1664109813f014203844ae8905138a1a9a00ac20b27d2083a002d1a9001647ac005835700a20624027800b002a473c0c484f100ca025400281d9009604ac03a805d012d001638784cb09e2019406c80f1006a14840aa85932a6233844e289c9024e493c4ae89010806507c00b80c1018e0b5c0024095831213c403280952996025e38784cb025601d406381fb0b32049c67081130012524a04ac1890bd2076438784cb0096078427880650e92029c095812f00e601d406c80350a42055467081272ad6065c04a809706424d6414680b10a1a2fba04bc59901421ca429085b901fe048c25586c9012e0d54994932b123623f44e284a3017e17242b68b46824713cc65e8cbf27c60d3207fc72903b259ac279964f05da1b1c2a98461180210f4b5540958142148438784f104fa0a04141825b06aa4cac50188fd069e02fc06080ff01f6496200ad1cf012a01848f484cf002a14cc52b8b8b0246513c0fd4123a9ca06e42f2864528b658a200ac07525b60764266870f0096048c09380152cd6067409d80f1018e10e40b78a728247133c098815304ee00d4266870f017203c4322943526c217c4063409580c21694320807509e64dd41e04051801647ac0058357009e002c82f844d091205b40c4804b030e473c265805109e2019438780950245061e8e78061099a1134028874923d2133c359865d0d1625bc0c382770fe61e0c37081268247132c0bf8997143226449a186b1089a0aac27887490e1e4c24aa5811305061d3c2cb81270806095c6b08783112e221499d82fc8227132c38782771409038626484da81bb16d41a44097809615542a993410795022e20e84f100ca1c3c091408789960f5a02cc0090359002e005920d0225002e00591a8801b022c02f400b812e013c006800b01ba016404381b10329033eb6680c6810f021c36780cf01c20f545ff851d0cde33c40358c2a819f1b3c245840b00e2147433781af183e5dbc60c4087824e056413883f500e1016602780dd0312025c006800b034201640438dc920bd021e043812b021606ac13a8cc7070629e2043c037024e09c40cd88f311e21d8493681590092132c039810b08fe1c3c42287390cba112428a83b50b9e03c424e94cb034d016606780870e9204ac26886cf05ba0e0c3bf80b92c821fe43148c3917ce191c31c84f3033201640f48c40810f132c01b812b021609d43358087141a23d403681af998e0e0a067c037024e3384095810b019e03c42b081a58efe02e20d0c1a1034a01d40d781b18efa01ca0d7c41f035700dc095810b04ea331c0d3c4cb018e0e0c2cc86a900d906960d0850f024e066c4758159099601cc3be8051083e13c4032810b0e1e1714a3580c70347532c07841a180ea1b3c26584f10e92) (q (ReplayFast.packedGroup 6 0x32c06c826f2dee03c40c2819704de4d4447584cb00c616649bf800e802b002400a82eb00921ca4b5f97410d2e1a7c345830b04aa1edc9a98b9e802b0024085809b00be032c00a81792d09005601b826f0e1e062409584cb00c60e0c063868526c2166447988eb105e20ec9bf8761017201d400b84070cba19ac039882b02ed002614f8070800f50dc0278001015a001c00486c3099603640388155006a1484b4a965706aa031c99480a9014224644809293017e160c9f940098d86051c02387b5017201c431480090a3a147c00c83508013041cb4a96570e525afc5db835d02521a6c05591f8800f017c265800106de067c0568007027a026c06c82670a4205549a896f711d623bc478924f120249b40cb859901421c249de85cf017e0efc1f780fb092a05d2003c09b0012001c1818382801f290403a40078136099c0958529000d002603880090606031a004c51d04ce132c2cc81430d0a127c478840b24da17243148030800f052c1288bbe800302b4003829f002a00040738513250a0102000c127000200ec00492850235002609380010076002400792850119003e093800f099221149fd8a0924da013c06c91830a42055c067400fa50a0452004c12709a604540908081011a00e4387800902224fdca658591289a03cc28a861301810026269808d024e4fec50180670b324dfc00780ba8003032c02f8001024e056436b810b01b21c3c422845c8003017c265812702b2018c085812b0e1e4fec5018ce100020024a3580f10166561c063839b01c201d200ac015007a0184093804f230604cc085809b01b2031c2648845005100f6034813d0a2600f4049809f01b500f6034815d027a2e9409384cb00da23cc3b0803d27f6027404f80d4807b04f40348103013e041200ac127002a00ec269804e801f134c0208127011a4fec504926d008604441a58613001d00ee14f80e7019a024407b8f6723064fec26488450192280c50480670b320514936937f0b9a03bc309958701c9005609380cb0a26042c172809a800f02b40039299009e144c01d812b031203642908015024e017c13581590a762f7a01dc12700be00ec03a8d5b06fe01c201dc1890256005400cc0472052469402d92b102021a449298226800f032c05680070136018400c8127007a013c03a80d92306148401d82db018e0ccc4818989012e044a01ed49d009d006608e804e801f561c0794007815a001c04d8513006e049c138800f033623bc480801901b2148416d96f7066603c40a880c68033066c478926d11e6238c26880190d1e292428a808701e2532c01e80c6803301d40a5816d2c8601cc32e9798801f0d440078099013a02f46ad80a4801f144c1388159003201c2003c09b0e3e049c0568271001e1344003804d00c2031c06c94572dee03c2026c037024e018406c819b0a420632003cdc90296001c063804380b605e49fa963904b203a2003c4f707be1644268805b015a018400394c301e1001e0cd88f124da23ac92788f3126e050401b82710c26021c9e58515269a1974003818b03e5003e0348127015a24c4021807d11de23c4480926d001e562c063400f80e200dc03080d9001e5b4a021c127015a010c0388061018e068c28e80868087049c05681410086052c128840b09162f12021c12712625fa4478926d00c200f61ca80318ef602e200ad3bb0d3a012c36181d9002a011c0808057009900be037805e805b18941f38c6c802309bc3524005815a001400880ca803b16ac0914011874a004200cc51d093d00460858019250a01ac0178189003a00640388011013609a401680df024e018442280310a3a1b9406c81452996031a016c06b005e004404d801d00324e9c13480710bd203642918725032e00b4030853b027e2f7a016c4d704390046035802f003a0064abb80610022049c1368845005a532c06381450e4a58a45f4402daaee0184093884504da01c428e8043098a14ec06c803d02ae090c039802d018e166440080a108d20d441fb85c3249a197416b820e805b289443b97ba802301ac00c801d031255dc095805101c601ac01782ab003200740c4957700c20144a6580c70b32041c17580710a3a010c262812b005a01cc1868359092e2624008957b24da100408480ff0762194443080b880a301ac94b84ab095201c40308043031204ac27c85e90a76036402886bb00f2031c09f86c903b2028c1aa818101ea4f44054407982fa56ec09682110465014603580710a3a122c2058c19027e065a017c0192746017a014c03b0a4200ba00ec01d250a006200ec019003a00a403880f100c2184c9d3808a8053006400e80f100c2014430993a300be1dd405c86471076547409388770051014603880f100c201cc28e8359131249b42e38050803b442400cc019239e045200cc0792352007400c808f00d6013c03780b500c21de405c883b0c52008c06c94cb018e0e0cbb391eb139e026c47a80372bf1008e0aa852100464d4200ec079235201ac00c804f003a0464030877900e653e403780b9018e026c41d97670cd65eba08cc4cd29962894037806101b202e429086a4803b023c05a80198216465c3bb80f1003a013c30985b9023201cc03780d90ef2191c05c87f9003233f208cc06f2ded0076030804f0eee023c267806b0ef203c403980b90c3a1fe4037811901b2) (ReplayFast.packedGroup 6 0x1dec05c887f07c6002c00f80d9116a0adc0a980211821007e00a804f098e002402a800101e2004400f80048017032c0048055000203c405c887f002a013c26384ed0022001400580d9003f282c06380d7015a167cbf4861d11e623ac4ed899f116217cc2b78565093d002e0a982db00150066003805f0012015400080f1074a032c0c4812b002a013c008800303c2532434780d9015a1dec05c887f057e049c0a982db07c6532400583a3056e57ecaf1853f067e129a005cbfd2ed62fea003c77d0007000c00a80050022013c09580090312049c26a8055000e2e6c06c800b027605e4bc685ab06b6037400f80af00320532005c00900aa000c0938011000e02b41d280cb00e60624095800101e221bc26a83a5018621b42f280b90ed6592401f4007874a032c0048055000203c400a804f0006049c0398011000a01c426382e3015a122cba48983131e50cc03a82bf176e4f8c8a3400383c2009c002801100e6001c005807100520ecc505814b00060362014c00b00e201cc013827101ae102c1e6400b800e004426a802704e20dbc0f0802903661dfc06c825102960b6c38f800a8053001c00080f1074a032c0398005004e09c436880b910fe1c7c90d805d00ea07c436586b11a15009e0278015802a017c9a28004804b002402a4015800a004400a90f100e10056a1b802880030014ac397a50002009c8a780252f4a13ec0c793730029009ebd28847000100960c481850c865e7cbd284fb004e00042d2888b005600940e580eb06861e4a012c02b09f60614bd28001004a190c9c981610406282c0b3402b89f60614bd280010b4a222c321979f081a00aa012c1852f4a00040128867080e55e4b038e6f076100ae0c78792804b0624012402985560a7a012c025004e561cb4981850c865e7c27d9592804b009c0c286432f4a00a4025979f09f600042d291e9099e00942a99029047100a60c286432f3e5e9400093bf00e2025414f40278c860614a5797a500010096a5f8842802b223c0c880148047504c2f94007800e0152010c5230159006627b91a5288d00561ec808480130044002800922120052004c19f06c20014004829f022500260cf8021286e0d82003c02300e2004400280070136006402f9577009e0094085800901da574c1a840258032017c003809b27ae001200cc005033e008c03882ab053e001c04d92990031008e011812b03120044003809b000a00940ad80252ba60012012c00701360044267800500464a5c0044023833e17ea003c011000a001c011829f00e243c40cf8361004700149a28014800f00140cf83a5004616ac01285af000d0096011819f004a4a3c1b0402583c20dbc0cf80fd021a03640a48360804700840638137074a032c056800503c20dbc09a80f10c3e13b401180750ca615242348351171e488c06c4023818e001409a80f102d2067c27b8217004609440a58bab046a53a4022848a8047001427b8217026a03c402f819f0ef61ea405c8649082e08d40164021874a00140cf921b000d0016002807e802f001403d4013800a01da000c00500010046002807f002201c4009829f268a00cc02a8015a65a0022009c0050025003e0b1800e80230014008810b00270e940004011802203c4030801301b24a140278015024e09dcb7b80ac802b001400980d900c20044942804f006a055426480f10b2604ac03f8015018e005c475806d04de09d402f809b00de486c04a8006802f0014031807f249e4ebc98d816306aa290451d807526fe032a00ac00500c200440099285009e018c26480d901e2164c03f8363002a01d400b935111d64dfc06593ef004e505200bc00500fe09bc0f1829100bd0056002807f1482486c2884013800a0184008800100260014b89807e802703c4056807500ca001403f83a502161d2409580a7025e4e3c04d803704ea004c0a7838301660152009c063099201b427385490992184c2c988eb11e2267cb23926d016217cc388871327360b842e683c7004a220a008c0050002004c94280ad00c203640278011002a02e2008c521074a042c264883b0c5200440178022802b001403f877905460052009c005025601fc0c48013250a005c3bc836080330aac1b04017854a13ec0c28643054e106a00ad6b506c1004e032800500fe0a8c009800500fe0a8c03080b9074a042c26484fb295601bca7c80550136053c01b806d11e249b40879709018d004eb5a85ec8017002c63c400d8f621e7434497ee80175fc4a1087468007131c337827107d1000603f806100024d1400080ad0006001c90d8000801305ac06540078196004c03a40038006001cbac804f01b2042c09580f1012a5bdc13a809a800f001cbac840327ae486c1c440078006057400340038312000c0048403001605e4b1c835f2fd604acb50400b800600e402780cb0706018c14896b52dda486c085812b00ea4dfc04a88eb2cce026a004d3712eb2013cb76812722aa042c078809b0c26045a001c00301a2057c003c29124361df4b5a877f02da122490c86471839000e20193d72fb22edc853877d00560084aa0951f04a5000603080ad000217ec004804500aa001c001853b0c56043407e8ba30c961dec205848b1729000e001800c800f52741b040018002144c0209437250a0a7c0734001800e0a7c0058007000202b400a810b00be))) (q (ReplayFast.packedGroup 4 0x1c0018005053e01c42958531001613dc0c480530f0d0036003805e80170094013800b0002001c0018015000a13f4008812b0312042c078812512565a442668071018e0c442ec85330b3e036439696088017001c001800b002e3d049c782671e55002e003826f04ea004c9c78f18800f000c0858011000a0a44012800514a24fd400280c700ea001c99680ca800f000407884e7083e167c00a804f099a018c00380b90e1e21fc9bf80c51406274c34a81270806002c0b181cd0c22008c2a480ac801717e40564007800a000400180150f021de4027800901e201cc0658063099a01540ca81c9018e167c00393f500ea03144c894330159001e1488004800300040124003804a0044005864509aa218cb4780070006026c0ec81a90bc5002e001809b074a04ac0088005012a183400d4007800203c400180110256062404d886f001a001ca159579209e1f74b5e40078022000c04d80ad10de0e940658015009e000405c876b10fe001c02f877d080601cc27786810ff2034a003c2ab0006026c1d280110c1a0afa001c01500060e940028011009e04ac00480cb00aa0004078800700be099c00c807100161dec05c887f057e08ec37e84f70ed65c6c676400b803201c400a804f000e017c13383a50196002402a800101e213b400181e1024e) (q (ReplayFast.packedGroup 3 0x13f4003829f00e2133c0c4812b00164d3491180f909fa133c15182210106169c02d91bf091100362cf9241016e1c22004c011000e000c002829f00e2133c00a804f00be042c13784cd000203c4005870f00125364063800d01b20804920841f001d0036004800101e213b4001810b0e1e00440038005053e01c42678015009e017c13784cd00c60624095800b0bc24d340de92a710421974a6e809b0b4e46fc0a5805880131d2400880070006002400b80548017000400380030016003400880270026107c0028009021603c4065829f00aa1334137870f00e214cc06c8201018e05e400e80178c8a1e22009c0750022) (ReplayFast.packedGroup 1 0x1000e000c00a80050022013c08580f100be0a7c266826f00e2133c00480cb09fa002c06c8725001a0224063400b8022000c00280090196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40452 : (runProg 6 (evenMask 217) (s40452,get4 s40452 0) p40452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [41, 42] [32] 0 0 (by decide))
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
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h78 h85 h86 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3075,Z6950,(R u1 Z3 1)⟩,⟨Z924,Z3799,Z7788,Z924⟩,⟨Z1644,(R Z5128 u78 78),Z1644,Z1644⟩,⟨Z2421,Z6032,Z2421,Z2421⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3225,(R Z7121 u108 108),(R (R Z348 u69 69) u72 72)⟩,⟨Z1167,(R Z4144 u78 78),Z1167,Z1167⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5322 u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2568,Z6696,Z2568,Z2568⟩⟩,⟨⟨(R Z586 u4 4),Z3415,(R Z7277 u108 108),(R Z586 u4 4)⟩,⟨(R u27 Z1365 27),Z4440,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u8 Z2020 8),(R Z5493 u86 86),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2688,(R (R Z6781 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z757,Z3620,Z7536,Z757⟩,⟨Z1509,(R Z4908 u78 78),Z1509,Z1509⟩,⟨Z2240,Z5776,Z2240,Z2240⟩,⟨(R u120 Z2903 120),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z3137 121),Z6997,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z3835,(R Z7812 u104 104),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5152 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2443,(R Z6138 u104 104),Z2443,Z2443⟩⟩,⟨⟨(R u1 Z411 1),Z3271,(R Z7150 u104 104),(R u1 Z411 1)⟩,⟨(R u85 Z1189 85),Z4208,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1885 37),Z5377,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2588,(R (R Z6729 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨Z643,Z3452,Z7356,Z643⟩,⟨(R u91 Z1390 91),Z4516,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2130,Z5587,Z2130,Z2130⟩,⟨(R u101 Z2738 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z778,Z3668,Z7648,Z778⟩,⟨Z1527,Z5020,Z1527,Z1527⟩,⟨(R u37 Z2294 37),Z5852,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2934 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3175,Z7023,(R u65 Z66 65)⟩,⟨Z1019,Z3875,Z1019,Z1019⟩,⟨Z1758,(R Z5180 u78 78),Z1758,Z1758⟩,⟨Z2465,Z6332,Z2465,Z2465⟩⟩,⟨⟨Z484,(R u120 Z3298 120),Z7182,Z484⟩,⟨Z1232,Z4288,Z1232,Z1232⟩,⟨(R u37 Z1909 37),(R Z5433 u86 86),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2630,(R (R Z6746 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨Z679,Z3515,Z7447,Z679⟩,⟨(R u91 Z1422 91),Z4580,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2168,Z5671,Z2168,Z2168⟩,⟨(R u120 Z2790 120),(R (R Z6826 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z810,Z3729,(R Z7697 u104 104),Z810⟩,⟨(R u27 Z1566 27),(R Z5074 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2342,(R (R Z5968 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u57 Z2950 57),Z6898,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3197,(R Z7074 u104 104),(R Z139 u68 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4080,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨Z1812,(R Z5221 u86 86),Z1812,Z1812⟩,⟨Z2545,(R Z6544 u108 108),Z2545,Z2545⟩⟩,⟨⟨(R u27 Z531 27),Z3321,Z7232,(R u27 Z531 27)⟩,⟨Z1330,(R Z4360 u86 86),Z1330,Z1330⟩,⟨(R u37 Z1960 37),(R Z5465 u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2663,(R (R Z6763 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z697,Z3578,Z7476,Z697⟩,⟨Z1477,Z4652,Z1477,Z1477⟩,⟨Z2224,Z5712,Z2224,Z2224⟩,⟨(R u120 Z2840 120),(R (R Z6842 u4 4) u68 68),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z883,Z3760,(R Z7746 u104 104),Z883⟩,⟨Z1620,(R (R Z5095 u78 78) u86 86),Z1620,Z1620⟩,⟨(R Z2378 u78 78),(R (R (R Z5998 u4 4) u68 68) u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z2982 121),Z6922,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3099 u108 108),Z6971,(R u1 Z7 1)⟩,⟨(R Z931 u86 86),Z3814,Z7795,(R Z931 u86 86)⟩,⟨Z1649,(R Z5133 u78 78),Z1649,Z1649⟩,⟨Z2431,Z6044,Z2431,Z2431⟩⟩,⟨⟨(R u8 Z355 8),Z3246,Z7131,(R u8 Z355 8)⟩,⟨Z1173,(R Z4160 u78 78),Z1173,Z1173⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5344,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2574,(R (R Z6716 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨Z603,Z3432,(R Z7299 u104 104),Z603⟩,⟨(R u27 Z1377 27),Z4460,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2093 121),(R Z5500 u86 86),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2693,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z761,Z3637,(R Z7542 u104 104),Z761⟩,⟨Z1513,(R Z4913 u78 78),Z1513,Z1513⟩,⟨Z2244,Z5787,Z2244,Z2244⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R (R Z6862 u4 4) u68 68) u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3144 121),Z7004,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z3854,(R Z7826 u108 108),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5158 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2447,Z6196,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z437 65),Z3280,(R Z7157 u108 108),(R u65 Z437 65)⟩,⟨Z1199,Z4232,Z1199,Z1199⟩,⟨(R u101 Z1891 101),Z5388,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2592,(R (R Z6733 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z3464,(R Z7376 u104 104),(R (R Z665 u69 69) u78 78)⟩,⟨Z1394,Z4528,Z1394,Z1394⟩,⟨Z2140,Z5601,Z2140,Z2140⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6802 u4 4) u68 68),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u8 Z785 8),Z3691,(R Z7664 u104 104),(R u8 Z785 8)⟩,⟨(R (R Z1547 u78 78) u86 86),Z5039,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u101 Z2310 101),Z5860,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2938 121),(R (R Z6878 u4 4) u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3181,Z7039,(R u65 Z70 65)⟩,⟨Z1030,Z3880,Z1030,Z1030⟩,⟨Z1762,(R Z5190 u78 78),Z1762,Z1762⟩,⟨(R (R Z2486 u104 104) u108 108),Z6454,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z499,Z3302,Z7192,Z499⟩,⟨(R (R Z1248 u72 72) u86 86),Z4308,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u37 Z1913 37),(R Z5444 u86 86),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2644,(R (R Z6750 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z683,Z3539,Z7455,Z683⟩,⟨(R u91 Z1426 91),Z4592,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2175,Z5677,Z2175,Z2175⟩,⟨Z2806,(R (R Z6830 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z3745,Z7703,(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1580 91),(R Z5081 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2351,(R (R Z5972 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u57 Z2954 57),Z6903,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨Z247,Z3201,Z7084,Z247⟩,⟨Z1108,Z4096,Z1108,Z1108⟩,⟨Z1818,Z5256,Z1818,Z1818⟩,⟨Z2553,Z6564,Z2553,Z2553⟩⟩,⟨⟨(R u91 Z546 91),Z3341,(R Z7250 u108 108),(R u91 Z546 91)⟩,⟨Z1347,Z4384,Z1347,Z1347⟩,⟨(R u37 Z1970 37),(R Z5470 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2672 u56 56),(R (R Z6768 u4 4) u68 68),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z728,Z3593,Z7506,Z728⟩,⟨(R u85 Z1487 85),Z4671,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2228,Z5736,Z2228,Z2228⟩,⟨Z2850,(R (R Z6846 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨Z896,Z3767,(R Z7770 u104 104),Z896⟩,⟨Z1627,(R (R Z5100 u78 78) u86 86),Z1627,Z1627⟩,⟨Z2382,(R (R Z6006 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6926,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3103 u108 108),Z6979,(R u1 Z11 1)⟩,⟨(R Z935 u86 86),Z3820,(R (R Z7801 u104 104) u108 108),(R Z935 u86 86)⟩,⟨Z1653,(R Z5139 u78 78),Z1653,Z1653⟩,⟨Z2435,Z6060,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z362 8),Z3260,(R Z7138 u108 108),(R u8 Z362 8)⟩,⟨(R u85 Z1177 85),(R Z4180 u78 78),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1875 37),Z5356,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2580,(R (R Z6721 u4 4) u68 68),Z2580,Z2580⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3437,Z7309,(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1381 91),Z4476,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2106 121),(R Z5508 u86 86),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u37 Z2706 37),(R (R Z6789 u4 4) u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z770,Z3644,Z7554,Z770⟩,⟨Z1517,Z4981,Z1517,Z1517⟩,⟨Z2276,Z5805,Z2276,Z2276⟩,⟨(R u57 Z2916 57),(R (R (R Z6866 u4 4) u68 68) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3160,(R Z7010 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,⟨Z1733,(R Z5164 u78 78),Z1733,Z1733⟩,⟨Z2451,Z6286,Z2451,Z2451⟩⟩,⟨⟨Z455,(R Z3289 u56 56),Z7167,Z455⟩,⟨(R u8 Z1204 8),(R Z4256 u86 86),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1896 101),Z5406,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2600,(R (R Z6738 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨(R Z670 u69 69),Z3475,Z7384,(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z4548,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2160,Z5612,Z2160,Z2160⟩,⟨(R Z2774 u56 56),(R (R Z6818 u4 4) u68 68),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u8 Z792 8),Z3708,Z7675,(R u8 Z792 8)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5064 u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u101 Z2317 101),(R (R Z5955 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2942 121),(R (R Z6882 u4 4) u68 68),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3186,Z7047,(R u1 Z101 1)⟩,⟨(R Z1038 u68 68),Z3886,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1773,Z5199,Z1773,Z1773⟩,⟨(R u121 Z2516 121),Z6494,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z507 u78 78),Z3306,Z7199,(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4328 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1937 101),(R Z5451 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2649,(R (R Z6755 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z687,Z3566,(R Z7464 u104 104),Z687⟩,⟨(R u91 Z1430 91),Z4612,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2195,Z5691,Z2195,Z2195⟩,⟨(R Z2829 u56 56),(R (R Z6834 u4 4) u68 68),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z3750,(R Z7733 u104 104),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1590 91),(R Z5086 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2355,(R (R Z5984 u4 4) u68 68),Z2355,Z2355⟩,⟨(R u121 Z2974 121),(R Z6909 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z3205,Z7091,(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1112,Z4120,Z1112,Z1112⟩,⟨Z1823,Z5282,Z1823,Z1823⟩,⟨Z2558,Z6590,Z2558,Z2558⟩⟩,⟨⟨(R u91 Z555 91),Z3376,Z7260,(R u91 Z555 91)⟩,⟨Z1353,Z4400,Z1353,Z1353⟩,⟨(R u37 Z1974 37),(R Z5475 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2677,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z745,Z3602,Z7519,Z745⟩,⟨Z1501,Z4688,Z1501,Z1501⟩,⟨Z2232,Z5761,Z2232,Z2232⟩,⟨(R u120 Z2887 120),(R (R Z6850 u4 4) u68 68),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z905,Z3780,(R Z7776 u108 108),Z905⟩,⟨Z1631,(R Z5108 u78 78),Z1631,Z1631⟩,⟨Z2401,(R (R Z6012 u4 4) u68 68),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6935,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3112 57),Z6986,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z3824,(R Z7807 u104 104),(R u27 Z954 27)⟩,⟨Z1657,(R Z5148 u78 78),Z1657,Z1657⟩,⟨Z2439,Z6080,Z2439,Z2439⟩⟩,⟨⟨(R u8 Z369 8),Z3265,(R (R Z7145 u104 104) u108 108),(R u8 Z369 8)⟩,⟨Z1184,Z4192,Z1184,Z1184⟩,⟨(R u37 Z1880 37),Z5362,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2584,(R (R Z6725 u4 4) u68 68),Z2584,Z2584⟩⟩,⟨⟨Z621,Z3445,Z7343,Z621⟩,⟨(R u91 Z1385 91),Z4492,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2121,Z5552,Z2121,Z2121⟩,⟨(R u101 Z2729 101),(R (R Z6794 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z774,Z3661,Z7643,Z774⟩,⟨Z1521,Z5014,Z1521,Z1521⟩,⟨(R u37 Z2285 37),Z5841,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),(R (R Z6870 u4 4) u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3170,(R Z7014 u104 104),(R u1 Z42 1)⟩,⟨(R Z1013 u4 4),Z3866,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1750,(R Z5175 u78 78),Z1750,Z1750⟩,⟨Z2458,(R Z6318 u104 104),Z2458,Z2458⟩⟩,⟨⟨Z475,Z3293,Z7178,Z475⟩,⟨Z1212,Z4272,Z1212,Z1212⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5411,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2619,(R (R Z6742 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨Z675,Z3496,Z7435,Z675⟩,⟨(R u27 Z1402 27),Z4563,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2164 u108 108),Z5651,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2778,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z796,Z3721,Z7693,Z796⟩,⟨(R u27 Z1559 27),(R Z5070 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2329,(R (R Z5959 u4 4) u68 68),Z2329,Z2329⟩,⟨Z2946,Z6891,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3193,(R Z7060 u104 104),(R u65 Z126 65)⟩,⟨(R u85 Z1079 85),(R Z4052 u78 78),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1788,(R Z5214 u86 86),Z1788,Z1788⟩,⟨(R u121 Z2529 121),Z6534,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z511 u78 78),(R u120 Z3310 120),Z7209,(R Z511 u78 78)⟩,⟨Z1321,(R Z4340 u86 86),Z1321,Z1321⟩,⟨(R u101 Z1941 101),(R Z5461 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2656,(R (R Z6759 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z691,Z3572,(R Z7468 u108 108),Z691⟩,⟨Z1470,Z4628,Z1470,Z1470⟩,⟨(R Z2219 u108 108),Z5705,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u120 Z2834 120),(R (R Z6838 u4 4) u68 68),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3755,(R Z7742 u104 104),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1597 91),(R (R Z5090 u78 78) u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2366,(R (R Z5992 u4 4) u68 68),Z2366,Z2366⟩,⟨(R u121 Z2978 121),Z6914,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z300,Z3209,Z7112,Z300⟩,⟨(R Z1116 u21 21),(R (R Z4131 u78 78) u86 86),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1830,(R Z5314 u86 86),Z1830,Z1830⟩,⟨Z2563,(R Z6636 u108 108),Z2563,Z2563⟩⟩,⟨⟨Z565,Z3390,(R Z7269 u104 104),Z565⟩,⟨Z1357,Z4424,Z1357,Z1357⟩,⟨(R u101 Z1998 101),(R Z5487 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2682,(R (R Z6776 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z752,Z3615,Z7528,Z752⟩,⟨Z1505,Z4708,Z1505,Z1505⟩,⟨Z2236,Z5771,Z2236,Z2236⟩,⟨(R u120 Z2894 120),(R (R Z6854 u4 4) u68 68),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z911,Z3789,Z7782,Z911⟩,⟨Z1636,(R Z5115 u78 78),Z1636,Z1636⟩,⟨Z2407,(R (R Z6020 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3069,Z6942,Z3069,Z3069⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3076,(R Z6951 u104 104),(R u1 Z4 1)⟩,⟨Z925,Z3810,Z7789,Z925⟩,⟨Z1646,(R Z5129 u78 78),Z1646,Z1646⟩,⟨Z2427,Z6036,Z2427,Z2427⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3233,Z7122,(R (R Z349 u69 69) u72 72)⟩,⟨Z1168,(R Z4148 u78 78),Z1168,Z1168⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5324 u86 86),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2570,(R (R Z6713 u4 4) u68 68),Z2570,Z2570⟩⟩,⟨⟨Z588,Z3417,Z7279,Z588⟩,⟨(R u27 Z1371 27),Z4444,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u8 Z2029 8),(R Z5494 u86 86),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u120 Z2690 120),(R (R Z6782 u4 4) u68 68),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z758,Z3632,(R (R Z7539 u104 104) u108 108),Z758⟩,⟨Z1510,(R Z4910 u78 78),Z1510,Z1510⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z3138 121),Z6998,(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z3837,(R Z7815 u104 104),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5154 u78 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2444,(R Z6140 u104 104),Z2444,Z2444⟩⟩,⟨⟨(R u1 Z415 1),Z3274,(R Z7151 u104 104),(R u1 Z415 1)⟩,⟨(R u85 Z1190 85),Z4212,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1888 37),Z5379,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2589,(R (R Z6730 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z644,Z3456,Z7365,Z644⟩,⟨(R u91 Z1391 91),Z4520,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2132,Z5591,Z2132,Z2132⟩,⟨(R u101 Z2740 101),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z779 8),Z3670,Z7649,(R u8 Z779 8)⟩,⟨Z1530,Z5022,Z1530,Z1530⟩,⟨Z2299,Z5854,Z2299,Z2299⟩,⟨(R u121 Z2935 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3176,Z7024,(R u65 Z67 65)⟩,⟨Z1022,Z3876,Z1022,Z1022⟩,⟨Z1759,(R Z5181 u78 78),Z1759,Z1759⟩,⟨Z2471,Z6364,Z2471,Z2471⟩⟩,⟨⟨Z485,(R u120 Z3299 120),Z7184,Z485⟩,⟨(R u120 Z1234 120),Z4292,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u37 Z1910 37),(R Z5441 u86 86),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2639,(R (R Z6747 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨Z680,Z3531,Z7448,Z680⟩,⟨(R u91 Z1423 91),Z4584,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2169 u108 108),Z5673,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u120 Z2791 120),(R (R Z6827 u4 4) u68 68),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z813,Z3739,Z7699,Z813⟩,⟨(R u27 Z1570 27),(R Z5076 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2345,(R (R Z5969 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u57 Z2951 57),Z6899,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3198,(R Z7075 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4084,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1813,Z5249,Z1813,Z1813⟩,⟨Z2548,Z6552,Z2548,Z2548⟩⟩,⟨⟨Z534,Z3326,Z7238,Z534⟩,⟨Z1331,(R Z4364 u86 86),Z1331,Z1331⟩,⟨(R u37 Z1961 37),(R Z5466 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2667,(R (R Z6764 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z724,Z3579,Z7501,Z724⟩,⟨(R u85 Z1481 85),Z4656,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2225,Z5714,Z2225,Z2225⟩,⟨(R u120 Z2841 120),(R (R Z6843 u4 4) u68 68),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z888,Z3762,(R Z7751 u108 108),Z888⟩,⟨Z1621,(R (R Z5096 u78 78) u86 86),Z1621,Z1621⟩,⟨(R Z2379 u78 78),(R (R (R Z5999 u4 4) u68 68) u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6923,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3100,Z6972,(R u1 Z8 1)⟩,⟨(R Z932 u86 86),Z3816,(R (R Z7797 u104 104) u108 108),(R Z932 u86 86)⟩,⟨Z1650,(R Z5135 u78 78),Z1650,Z1650⟩,⟨Z2432,Z6046,Z2432,Z2432⟩⟩,⟨⟨(R u8 Z356 8),Z3247,Z7133,(R u8 Z356 8)⟩,⟨(R Z1174 u21 21),(R Z4163 u78 78),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5347,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2577,(R (R Z6717 u4 4) u68 68),Z2577,Z2577⟩⟩,⟨⟨(R Z612 u68 68),Z3433,(R Z7300 u108 108),(R Z612 u68 68)⟩,⟨(R u91 Z1378 91),Z4464,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2096 121),(R Z5502 u86 86),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2697,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z764,Z3639,(R Z7543 u104 104),Z764⟩,⟨Z1514,(R Z4914 u78 78),Z1514,Z1514⟩,⟨Z2245,Z5788,Z2245,Z2245⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3150 121),Z7006,(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z3858,Z7836,(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5159 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2448,Z6252,Z2448,Z2448⟩⟩,⟨⟨(R u65 Z441 65),Z3283,Z7160,(R u65 Z441 65)⟩,⟨Z1201,Z4244,Z1201,Z1201⟩,⟨(R u101 Z1892 101),Z5401,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2593,(R (R Z6734 u4 4) u68 68),Z2593,Z2593⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z3465,(R Z7377 u108 108),(R (R Z666 u69 69) u78 78)⟩,⟨(R u27 Z1395 27),Z4532,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2148,Z5606,Z2148,Z2148⟩,⟨Z2753,(R (R Z6803 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z786 8),Z3692,(R Z7665 u104 104),(R u8 Z786 8)⟩,⟨(R Z1549 u78 78),(R Z5057 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u101 Z2311 101),Z5861,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2939 121),(R (R Z6879 u4 4) u68 68),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3182,Z7042,(R u65 Z71 65)⟩,⟨Z1033,Z3881,Z1033,Z1033⟩,⟨Z1763,(R Z5191 u78 78),Z1763,Z1763⟩,⟨(R (R Z2487 u104 104) u108 108),Z6456,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z501,Z3303,(R Z7194 u104 104),Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4312,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1914 37),(R Z5445 u86 86),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2645,(R (R Z6752 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z684,Z3540,Z7458,Z684⟩,⟨(R u91 Z1427 91),Z4596,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨Z2817,(R (R (R Z6831 u4 4) u68 68) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z826 u78 78),Z3746,Z7704,(R Z826 u78 78)⟩,⟨(R u91 Z1584 91),(R Z5082 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2352,(R (R Z5974 u4 4) u68 68),Z2352,Z2352⟩,⟨(R u57 Z2955 57),Z6905,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3202,Z7085,(R u8 Z261 8)⟩,⟨Z1109,Z4100,Z1109,Z1109⟩,⟨Z1819,Z5257,Z1819,Z1819⟩,⟨Z2554,(R Z6570 u104 104),Z2554,Z2554⟩⟩,⟨⟨(R u91 Z548 91),Z3372,Z7251,(R u91 Z548 91)⟩,⟨Z1350,Z4388,Z1350,Z1350⟩,⟨(R u37 Z1971 37),(R Z5471 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2673 u56 56),(R (R Z6769 u4 4) u68 68),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z733,Z3595,Z7509,Z733⟩,⟨(R u85 Z1493 85),Z4672,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2229,Z5754,Z2229,Z2229⟩,⟨Z2852,(R (R Z6847 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z898,Z3775,(R Z7771 u104 104),Z898⟩,⟨Z1628,(R (R Z5101 u78 78) u86 86),Z1628,Z1628⟩,⟨Z2388,(R (R Z6009 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6927,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,Z6982,(R u1 Z12 1)⟩,⟨Z936,Z3821,(R (R Z7802 u104 104) u108 108),Z936⟩,⟨Z1654,(R Z5140 u78 78),Z1654,Z1654⟩,⟨Z2436,Z6064,Z2436,Z2436⟩⟩,⟨⟨(R u8 Z363 8),Z3262,Z7139,(R u8 Z363 8)⟩,⟨(R u85 Z1178 85),(R Z4183 u78 78),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1876 37),Z5357,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2581,(R (R Z6722 u4 4) u68 68),Z2581,Z2581⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3439,Z7311,(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1382 91),Z4480,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2112,Z5543,Z2112,Z2112⟩,⟨(R u37 Z2708 37),(R (R Z6790 u4 4) u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z771,Z3645,Z7562,Z771⟩,⟨Z1518,Z5003,Z1518,Z1518⟩,⟨(R u37 Z2278 37),Z5816,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2918 57),(R (R (R Z6867 u4 4) u68 68) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨Z35,Z3166,(R Z7011 u104 104),Z35⟩,⟨(R Z1010 u4 4),Z3862,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1734,(R Z5165 u78 78),Z1734,Z1734⟩,⟨Z2452,Z6288,Z2452,Z2452⟩⟩,⟨⟨Z459,(R Z3290 u56 56),Z7173,Z459⟩,⟨Z1206,Z4260,Z1206,Z1206⟩,⟨(R u101 Z1898 101),Z5407,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2606,(R (R Z6739 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨Z672,Z3489,Z7400,Z672⟩,⟨(R u27 Z1399 27),Z4552,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2161,Z5616,Z2161,Z2161⟩,⟨(R Z2775 u56 56),(R (R Z6819 u4 4) u68 68),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z793,Z3716,Z7683,Z793⟩,⟨Z1553,(R Z5065 u78 78),Z1553,Z1553⟩,⟨(R u101 Z2320 101),(R (R Z5956 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2943 121),(R (R Z6883 u4 4) u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3187,Z7052,(R u1 Z103 1)⟩,⟨(R Z1039 u68 68),Z3888,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1782,Z5205,Z1782,Z1782⟩,⟨(R u121 Z2519 121),Z6496,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z508 u78 78),(R u120 Z3307 120),Z7203,(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4331 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1938 101),(R Z5452 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2650,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2650,Z2650⟩⟩,⟨⟨Z688,Z3568,(R Z7465 u104 104),Z688⟩,⟨Z1446,Z4616,Z1446,Z1446⟩,⟨Z2207,Z5693,Z2207,Z2207⟩,⟨(R Z2830 u56 56),(R (R Z6835 u4 4) u68 68),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z830,Z3752,(R Z7734 u108 108),Z830⟩,⟨(R u91 Z1591 91),(R Z5087 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2356,(R (R Z5986 u4 4) u68 68),Z2356,Z2356⟩,⟨(R u121 Z2975 121),(R Z6910 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3206,Z7092,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1113,(R Z4123 u78 78),Z1113,Z1113⟩,⟨Z1824,Z5283,Z1824,Z1824⟩,⟨Z2559,Z6592,Z2559,Z2559⟩⟩,⟨⟨(R u91 Z557 91),Z3378,(R (R Z7265 u104 104) u108 108),(R u91 Z557 91)⟩,⟨Z1354,Z4412,Z1354,Z1354⟩,⟨(R u101 Z1995 101),(R Z5478 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2678 120),(R (R Z6773 u4 4) u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z747,Z3603,(R Z7523 u104 104),Z747⟩,⟨Z1502,Z4692,Z1502,Z1502⟩,⟨Z2233,Z5765,Z2233,Z2233⟩,⟨(R u120 Z2889 120),(R (R Z6851 u4 4) u68 68),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z906,Z3783,(R Z7778 u108 108),Z906⟩,⟨Z1632,(R Z5109 u78 78),Z1632,Z1632⟩,⟨Z2403,(R (R Z6014 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3052,Z6936,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3118 57),Z6988,(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z3825,(R Z7809 u104 104),(R u91 Z964 91)⟩,⟨Z1658,(R Z5149 u78 78),Z1658,Z1658⟩,⟨Z2440,Z6084,Z2440,Z2440⟩⟩,⟨⟨(R u8 Z373 8),Z3267,(R Z7146 u104 104),(R u8 Z373 8)⟩,⟨(R u85 Z1186 85),(R Z4196 u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1881 37),Z5368,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2585,(R (R Z6726 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z639,Z3446,Z7347,Z639⟩,⟨(R u91 Z1387 91),Z4504,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2122,Z5557,Z2122,Z2122⟩,⟨(R u101 Z2732 101),(R (R Z6795 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z775,Z3663,(R Z7644 u104 104),Z775⟩,⟨Z1524,Z5015,Z1524,Z1524⟩,⟨(R u37 Z2287 37),Z5845,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2931 121),(R (R Z6871 u4 4) u68 68),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3172,(R Z7016 u108 108),(R u1 Z43 1)⟩,⟨(R Z1014 u4 4),Z3868,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1751,(R Z5176 u78 78),Z1751,Z1751⟩,⟨Z2460,(R Z6320 u104 104),Z2460,Z2460⟩⟩,⟨⟨Z478,Z3294,Z7179,Z478⟩,⟨(R u8 Z1213 8),Z4276,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1906 37),(R Z5421 u86 86),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2621,(R (R Z6743 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z676,Z3508,Z7438,Z676⟩,⟨(R u27 Z1403 27),Z4564,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2165 u108 108),Z5652,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2779 u56 56),(R (R Z6823 u4 4) u68 68),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u8 Z797 8),Z3722,Z7694,(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),(R Z5071 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2332,(R (R Z5960 u4 4) u68 68),Z2332,Z2332⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3194,(R Z7061 u108 108),(R u65 Z127 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4060,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z1798,(R Z5215 u86 86),Z1798,Z1798⟩,⟨Z2537,Z6536,Z2537,Z2537⟩⟩,⟨⟨Z512,Z3313,Z7228,Z512⟩,⟨Z1324,(R Z4344 u86 86),Z1324,Z1324⟩,⟨(R Z1957 u104 104),(R Z5462 u86 86),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2657,(R (R Z6760 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨Z692,Z3574,(R Z7469 u108 108),Z692⟩,⟨(R Z1473 u21 21),Z4640,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2220 u108 108),Z5709,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u120 Z2836 120),(R (R Z6839 u4 4) u68 68),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u65 Z866 65),Z3756,(R Z7743 u104 104),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R (R Z5091 u78 78) u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2367,(R (R Z5994 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2979 121),Z6917,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3210,Z7115,(R u8 Z308 8)⟩,⟨(R Z1119 u21 21),(R (R Z4132 u78 78) u86 86),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1832,(R Z5317 u86 86),Z1832,Z1832⟩,⟨Z2564,Z6664,Z2564,Z2564⟩⟩,⟨⟨Z569,Z3393,(R Z7270 u104 104),Z569⟩,⟨Z1358,Z4428,Z1358,Z1358⟩,⟨(R u101 Z1999 101),(R Z5488 u86 86),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2684 120),(R (R Z6777 u4 4) u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z753,Z3616,Z7529,Z753⟩,⟨Z1506,Z4724,Z1506,Z1506⟩,⟨Z2237,Z5772,Z2237,Z2237⟩,⟨(R u120 Z2896 120),(R (R Z6855 u4 4) u68 68),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z913,Z3792,Z7784,Z913⟩,⟨Z1640,(R Z5116 u78 78),Z1640,Z1640⟩,⟨Z2414,(R (R Z6022 u4 4) u68 68),Z2414,Z2414⟩,⟨Z3072,Z6947,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3077,(R Z6952 u108 108),(R u1 Z5 1)⟩,⟨Z929,Z3811,Z7791,Z929⟩,⟨Z1647,(R Z5131 u78 78),Z1647,Z1647⟩,⟨Z2429,Z6038,Z2429,Z2429⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3234,Z7124,(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),(R Z4152 u78 78),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5334,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2571,(R (R Z6714 u4 4) u68 68),Z2571,Z2571⟩⟩,⟨⟨(R Z590 u4 4),Z3420,Z7280,(R Z590 u4 4)⟩,⟨(R u27 Z1372 27),Z4448,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2032 u56 56),(R Z5496 u86 86),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u120 Z2691 120),(R (R Z6783 u4 4) u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z759,Z3633,(R Z7540 u104 104),Z759⟩,⟨Z1511,(R Z4911 u78 78),Z1511,Z1511⟩,⟨Z2242,Z5780,Z2242,Z2242⟩,⟨(R u120 Z2907 120),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3142 121),(R Z7001 u104 104),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z3840,(R Z7818 u108 108),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5155 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2445,Z6168,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z417 1),Z3276,(R Z7152 u108 108),(R u1 Z417 1)⟩,⟨Z1193,Z4216,Z1193,Z1193⟩,⟨(R u101 Z1889 101),Z5381,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2590,(R (R Z6731 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z656,Z3460,(R Z7371 u104 104),Z656⟩,⟨(R u91 Z1392 91),Z4524,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2134,Z5596,Z2134,Z2134⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6800 u4 4) u68 68),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z780,Z3689,(R Z7653 u108 108),Z780⟩,⟨Z1533,Z5029,Z1533,Z1533⟩,⟨(R u101 Z2304 101),Z5855,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3178,Z7028,(R u65 Z68 65)⟩,⟨Z1026,Z3878,Z1026,Z1026⟩,⟨Z1760,(R Z5184 u78 78),Z1760,Z1760⟩,⟨Z2477,Z6365,Z2477,Z2477⟩⟩,⟨⟨Z488,Z3300,Z7188,Z488⟩,⟨(R u120 Z1236 120),Z4296,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u37 Z1911 37),(R Z5442 u86 86),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2641,(R (R Z6748 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z681,Z3536,Z7450,Z681⟩,⟨(R u91 Z1424 91),Z4588,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2170,Z5674,Z2170,Z2170⟩,⟨Z2796,(R (R Z6828 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨Z822,Z3742,Z7700,Z822⟩,⟨(R u27 Z1571 27),(R Z5078 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2348,(R (R Z5970 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u57 Z2952 57),Z6901,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3199,Z7076,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,Z4088,Z1106,Z1106⟩,⟨Z1814,Z5250,Z1814,Z1814⟩,⟨Z2551,Z6554,Z2551,Z2551⟩⟩,⟨⟨(R u91 Z541 91),Z3337,Z7242,(R u91 Z541 91)⟩,⟨Z1344,(R Z4368 u86 86),Z1344,Z1344⟩,⟨(R u37 Z1962 37),(R Z5467 u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2668 u56 56),(R (R Z6765 u4 4) u68 68),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z726,Z3589,Z7502,Z726⟩,⟨(R u85 Z1482 85),Z4664,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2226,Z5716,Z2226,Z2226⟩,⟨Z2845,(R (R Z6844 u4 4) u68 68),Z2845,Z2845⟩⟩,⟨⟨Z892,Z3763,(R Z7753 u108 108),Z892⟩,⟨Z1622,(R (R Z5097 u78 78) u86 86),Z1622,Z1622⟩,⟨(R Z2380 u78 78),(R (R (R Z6000 u4 4) u68 68) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3101 u108 108),(R Z6974 u104 104),(R u1 Z9 1)⟩,⟨Z933,Z3817,(R (R Z7798 u104 104) u108 108),Z933⟩,⟨Z1651,(R Z5136 u78 78),Z1651,Z1651⟩,⟨Z2433,Z6048,Z2433,Z2433⟩⟩,⟨⟨(R u8 Z357 8),Z3258,Z7134,(R u8 Z357 8)⟩,⟨(R u85 Z1175 85),(R Z4164 u78 78),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1873 37),Z5349,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2578,(R (R Z6719 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3434,Z7301,(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z4468,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2100 121),(R Z5506 u86 86),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2700,(R (R Z6787 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨Z765,Z3641,(R Z7544 u104 104),Z765⟩,⟨Z1515,Z4942,Z1515,Z1515⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R (R Z6864 u4 4) u68 68) u108 108),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3155,Z7007,(R u65 Z32 65)⟩,⟨Z985,Z3859,Z985,Z985⟩,⟨Z1712,(R Z5162 u78 78),Z1712,Z1712⟩,⟨Z2449,(R Z6264 u104 104),Z2449,Z2449⟩⟩,⟨⟨(R u65 Z443 65),(R Z3285 u56 56),Z7162,(R u65 Z443 65)⟩,⟨Z1202,Z4248,Z1202,Z1202⟩,⟨(R u101 Z1894 101),Z5403,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2594,(R (R Z6736 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3470,(R Z7378 u108 108),(R (R Z668 u69 69) u78 78)⟩,⟨(R u27 Z1396 27),Z4536,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2150,Z5610,Z2150,Z2150⟩,⟨Z2758,(R (R Z6804 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z789,Z3694,(R Z7667 u108 108),Z789⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R Z5058 u78 78) u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u101 Z2313 101),(R (R Z5953 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2940 121),(R (R Z6880 u4 4) u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3183,Z7043,(R Z87 u68 68)⟩,⟨(R Z1036 u68 68),Z3882,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1765,(R Z5192 u78 78),Z1765,Z1765⟩,⟨(R u57 Z2490 57),(R Z6464 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z505,(R u120 Z3304 120),Z7196,Z505⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4316 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1915 37),(R Z5447 u86 86),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2646,(R (R Z6753 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z685,Z3563,(R Z7462 u104 104),Z685⟩,⟨(R u91 Z1428 91),Z4600,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2193,Z5679,Z2193,Z2193⟩,⟨Z2824,(R (R (R Z6832 u4 4) u68 68) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z3747,(R Z7712 u108 108),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1585 91),(R Z5083 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2353,(R (R Z5976 u4 4) u68 68),Z2353,Z2353⟩,⟨(R u57 Z2956 57),Z6906,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z272,Z3203,(R Z7087 u104 104),Z272⟩,⟨Z1110,Z4112,Z1110,Z1110⟩,⟨Z1820,Z5261,Z1820,Z1820⟩,⟨Z2556,Z6578,Z2556,Z2556⟩⟩,⟨⟨(R u91 Z550 91),Z3373,(R Z7257 u104 104),(R u91 Z550 91)⟩,⟨Z1351,Z4392,Z1351,Z1351⟩,⟨(R u37 Z1972 37),(R Z5472 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2674 120),(R (R Z6770 u4 4) u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z737,Z3596,Z7512,Z737⟩,⟨Z1496,Z4676,Z1496,Z1496⟩,⟨Z2230,Z5755,Z2230,Z2230⟩,⟨Z2858,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z901,Z3776,(R Z7773 u104 104),Z901⟩,⟨Z1629,(R Z5103 u78 78),Z1629,Z1629⟩,⟨Z2389,(R (R Z6010 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6928,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3106 57),Z6983,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z3822,(R Z7803 u104 104),(R u27 Z941 27)⟩,⟨Z1655,(R Z5143 u78 78),Z1655,Z1655⟩,⟨Z2437,(R Z6070 u104 104),Z2437,Z2437⟩⟩,⟨⟨(R u8 Z367 8),Z3263,Z7140,(R u8 Z367 8)⟩,⟨Z1180,(R Z4184 u78 78),Z1180,Z1180⟩,⟨(R u37 Z1878 37),Z5360,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2582,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2582,Z2582⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3441,(R Z7312 u104 104),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1383 91),Z4484,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2117,Z5545,Z2117,Z2117⟩,⟨(R u37 Z2712 37),(R (R Z6791 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z772,Z3647,Z7633,Z772⟩,⟨Z1519,Z5012,Z1519,Z1519⟩,⟨(R u37 Z2281 37),Z5820,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2928 57),(R (R (R Z6868 u4 4) u68 68) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3168,(R Z7012 u104 104),(R u1 Z40 1)⟩,⟨Z1011,Z3863,Z1011,Z1011⟩,⟨Z1735,(R Z5171 u78 78),Z1735,Z1735⟩,⟨Z2453,Z6304,Z2453,Z2453⟩⟩,⟨⟨Z471,Z3291,Z7176,Z471⟩,⟨(R u8 Z1207 8),Z4264,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1899 101),Z5409,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2616,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2616,Z2616⟩⟩,⟨⟨Z673,Z3491,(R Z7426 u104 104),Z673⟩,⟨(R u27 Z1400 27),Z4556,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2162,Z5636,Z2162,Z2162⟩,⟨(R Z2776 u56 56),(R (R Z6820 u4 4) u68 68),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u8 Z794 8),Z3718,Z7688,(R u8 Z794 8)⟩,⟨(R u27 Z1554 27),(R Z5066 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2322 101),(R (R Z5957 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2944 121),Z6885,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3188,Z7057,(R u1 Z104 1)⟩,⟨(R Z1040 u68 68),Z3890,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1786,(R Z5212 u86 86),Z1786,Z1786⟩,⟨(R u121 Z2523 121),Z6500,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z509,(R u120 Z3308 120),Z7205,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4332 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1939 101),(R Z5454 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2651,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z689,Z3569,(R Z7466 u104 104),Z689⟩,⟨Z1447,Z4620,Z1447,Z1447⟩,⟨Z2214,Z5695,Z2214,Z2214⟩,⟨(R Z2831 u56 56),(R (R Z6836 u4 4) u68 68),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z833 1),Z3753,Z7740,(R u1 Z833 1)⟩,⟨(R u91 Z1592 91),(R (R Z5088 u78 78) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2358,(R (R Z5988 u4 4) u68 68),Z2358,Z2358⟩,⟨(R u121 Z2976 121),Z6911,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86),Z3207,Z7108,(R (R (R (R Z297 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1114,(R Z4124 u78 78),Z1114,Z1114⟩,⟨Z1826,Z5296,Z1826,Z1826⟩,⟨Z2560,(R Z6618 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u91 Z558 91),Z3380,(R Z7266 u104 104),(R u91 Z558 91)⟩,⟨Z1355,Z4416,Z1355,Z1355⟩,⟨(R u101 Z1996 101),(R Z5479 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2679 120),(R (R Z6774 u4 4) u68 68),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z749,Z3613,Z7525,Z749⟩,⟨Z1503,Z4700,Z1503,Z1503⟩,⟨Z2234,Z5767,Z2234,Z2234⟩,⟨(R u120 Z2890 120),(R (R Z6852 u4 4) u68 68),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z908,Z3784,(R Z7780 u108 108),Z908⟩,⟨Z1634,(R Z5112 u78 78),Z1634,Z1634⟩,⟨Z2404,(R (R Z6016 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3064,(R Z6938 u104 104),Z3064,Z3064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3132 121),(R Z6993 u104 104),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z3830,(R Z7810 u104 104),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5150 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2441,Z6092,Z2441,Z2441⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3268,(R Z7147 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u85 Z1187 85),Z4200,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1882 37),Z5374,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2586,(R (R Z6727 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨Z640,Z3447,Z7349,Z640⟩,⟨(R u91 Z1388 91),Z4508,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2128,Z5570,Z2128,Z2128⟩,⟨(R u101 Z2734 101),(R (R Z6796 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z776,Z3665,(R Z7645 u108 108),Z776⟩,⟨Z1525,Z5016,Z1525,Z1525⟩,⟨(R u37 Z2290 37),Z5850,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2932 121),(R (R Z6872 u4 4) u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3173,(R Z7017 u108 108),(R u1 Z44 1)⟩,⟨(R Z1015 u4 4),Z3873,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1752,(R Z5177 u78 78),Z1752,Z1752⟩,⟨Z2461,(R Z6324 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z480,(R u120 Z3295 120),(R Z7180 u104 104),Z480⟩,⟨(R u8 Z1215 8),Z4280,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1907 37),(R Z5431 u86 86),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2623,(R (R Z6744 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨Z677,Z3509,Z7440,Z677⟩,⟨(R u27 Z1404 27),Z4568,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2166 u108 108),Z5656,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2781 120),(R (R Z6824 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z800,Z3726,Z7695,Z800⟩,⟨(R u27 Z1564 27),(R Z5072 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2336,(R (R Z5962 u4 4) u68 68),Z2336,Z2336⟩,⟨(R u57 Z2948 57),(R Z6893 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3195,Z7062,(R u65 Z129 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4072,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨Z1800,(R Z5219 u86 86),Z1800,Z1800⟩,⟨Z2541,(R Z6540 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u27 Z518 27),Z3317,(R Z7230 u104 104),(R u27 Z518 27)⟩,⟨Z1327,(R Z4348 u86 86),Z1327,Z1327⟩,⟨Z1958,(R Z5463 u86 86),Z1958,Z1958⟩,⟨Z2661,(R (R Z6761 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨Z694,Z3575,Z7474,Z694⟩,⟨(R u85 Z1475 85),Z4644,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2221 u108 108),Z5710,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u120 Z2837 120),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3757,(R Z7744 u104 104),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,(R (R Z5092 u78 78) u86 86),Z1606,Z1606⟩,⟨Z2376,(R (R Z5996 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u121 Z2980 121),Z6920,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨Z326,Z3211,Z7118,Z326⟩,⟨Z1148,(R Z4136 u78 78),Z1148,Z1148⟩,⟨Z1835,(R Z5320 u86 86),Z1835,Z1835⟩,⟨Z2565,Z6684,Z2565,Z2565⟩⟩,⟨⟨Z578,Z3412,(R Z7271 u104 104),Z578⟩,⟨(R u27 Z1363 27),Z4432,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2000 101),(R Z5491 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2685 120),(R (R Z6778 u4 4) u68 68),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z754,Z3617,(R Z7531 u104 104),Z754⟩,⟨Z1507,Z4728,Z1507,Z1507⟩,⟨Z2238,Z5773,Z2238,Z2238⟩,⟨(R u120 Z2898 120),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z918,Z3793,Z7785,Z918⟩,⟨Z1641,(R Z5126 u78 78),Z1641,Z1641⟩,⟨Z2415,(R (R Z6024 u4 4) u68 68),Z2415,Z2415⟩,⟨Z3073,Z6948,Z3073,Z3073⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3096,Z6953,(R u1 Z6 1)⟩,⟨(R Z930 u86 86),Z3813,Z7794,(R Z930 u86 86)⟩,⟨Z1648,(R Z5132 u78 78),Z1648,Z1648⟩,⟨Z2430,Z6040,Z2430,Z2430⟩⟩,⟨⟨(R Z352 u69 69),Z3245,(R Z7129 u104 104),(R Z352 u69 69)⟩,⟨(R Z1170 u21 21),(R Z4156 u78 78),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5342,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2573,(R (R Z6715 u4 4) u68 68),Z2573,Z2573⟩⟩,⟨⟨Z592,Z3428,Z7296,Z592⟩,⟨(R u27 Z1374 27),Z4452,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u57 Z2067 57),(R Z5497 u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2692 120),(R (R Z6784 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z760,Z3635,(R Z7541 u104 104),Z760⟩,⟨Z1512,(R Z4912 u78 78),Z1512,Z1512⟩,⟨Z2243,Z5782,Z2243,Z2243⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3143 121),Z7003,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z3841,(R Z7822 u108 108),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5156 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2446,Z6194,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z434 65),Z3277,(R Z7153 u108 108),(R u65 Z434 65)⟩,⟨Z1194,Z4220,Z1194,Z1194⟩,⟨(R u101 Z1890 101),Z5383,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2591,(R (R Z6732 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z660,Z3463,(R Z7375 u104 104),Z660⟩,⟨(R u91 Z1393 91),Z4527,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2135,Z5599,Z2135,Z2135⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6801 u4 4) u68 68),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z783,Z3690,(R Z7662 u104 104),Z783⟩,⟨Z1539,Z5033,Z1539,Z1539⟩,⟨(R u101 Z2307 101),Z5856,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3180,Z7037,(R u65 Z69 65)⟩,⟨Z1028,Z3879,Z1028,Z1028⟩,⟨Z1761,(R Z5185 u78 78),Z1761,Z1761⟩,⟨(R (R Z2482 u104 104) u108 108),Z6366,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z495,(R u120 Z3301 120),Z7191,Z495⟩,⟨(R u120 Z1245 120),Z4304,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1912 37),(R Z5443 u86 86),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2642,(R (R Z6749 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z682,Z3538,(R Z7454 u108 108),Z682⟩,⟨(R u91 Z1425 91),Z4591,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2171,Z5675,Z2171,Z2171⟩,⟨(R Z2804 u86 86),(R (R Z6829 u4 4) u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z3743,Z7702,(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),(R Z5079 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2350,(R (R Z5971 u4 4) u68 68),Z2350,Z2350⟩,⟨(R u57 Z2953 57),Z6902,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3200,Z7083,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,Z4092,Z1107,Z1107⟩,⟨Z1817,Z5251,Z1817,Z1817⟩,⟨Z2552,Z6556,Z2552,Z2552⟩⟩,⟨⟨(R u91 Z544 91),Z3339,(R Z7249 u104 104),(R u91 Z544 91)⟩,⟨Z1345,Z4380,Z1345,Z1345⟩,⟨(R u37 Z1969 37),(R Z5468 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2670 u56 56),(R (R Z6767 u4 4) u68 68),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z727,Z3591,(R Z7504 u104 104),Z727⟩,⟨Z1483,Z4668,Z1483,Z1483⟩,⟨Z2227,Z5735,Z2227,Z2227⟩,⟨Z2847,(R (R Z6845 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨Z894,Z3764,Z7756,Z894⟩,⟨Z1626,(R (R Z5099 u78 78) u86 86),Z1626,Z1626⟩,⟨(R Z2381 u78 78),(R (R (R Z6002 u4 4) u68 68) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6925 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3102 u108 108),Z6978,(R u1 Z10 1)⟩,⟨(R Z934 u86 86),Z3818,(R (R Z7800 u104 104) u108 108),(R Z934 u86 86)⟩,⟨Z1652,(R Z5137 u78 78),Z1652,Z1652⟩,⟨Z2434,Z6056,Z2434,Z2434⟩⟩,⟨⟨(R u8 Z361 8),Z3259,(R Z7137 u104 104),(R u8 Z361 8)⟩,⟨(R u85 Z1176 85),(R Z4168 u78 78),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1874 37),Z5354,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2579,(R (R Z6720 u4 4) u68 68),Z2579,Z2579⟩⟩,⟨⟨(R Z614 u108 108),Z3436,Z7303,(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),Z4472,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2102 121),(R Z5507 u86 86),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u37 Z2703 37),(R (R Z6788 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z768,Z3642,(R Z7549 u108 108),Z768⟩,⟨Z1516,Z4980,Z1516,Z1516⟩,⟨Z2249,Z5800,Z2249,Z2249⟩,⟨(R u57 Z2915 57),(R (R (R Z6865 u4 4) u68 68) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3158,Z7008,(R u65 Z33 65)⟩,⟨Z989,Z3860,Z989,Z989⟩,⟨Z1726,(R Z5163 u78 78),Z1726,Z1726⟩,⟨Z2450,Z6272,Z2450,Z2450⟩⟩,⟨⟨(R u65 Z450 65),(R Z3288 u56 56),Z7165,(R u65 Z450 65)⟩,⟨Z1203,Z4252,Z1203,Z1203⟩,⟨(R u101 Z1895 101),Z5405,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2595,(R (R Z6737 u4 4) u68 68),Z2595,Z2595⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z3472,Z7383,(R (R Z669 u69 69) u78 78)⟩,⟨(R u27 Z1397 27),Z4544,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2152,Z5611,Z2152,Z2152⟩,⟨Z2771,(R (R Z6805 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z791 8),Z3696,(R Z7670 u108 108),(R u8 Z791 8)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5061 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u101 Z2316 101),(R (R Z5954 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2941 121),(R (R Z6881 u4 4) u68 68),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,Z3184,(R Z7045 u104 104),Z88⟩,⟨Z1037,Z3883,Z1037,Z1037⟩,⟨Z1771,Z5196,Z1771,Z1771⟩,⟨Z2511,Z6472,Z2511,Z2511⟩⟩,⟨⟨(R Z506 u78 78),(R u120 Z3305 120),Z7198,(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4320 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1936 101),(R Z5448 u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2647,(R (R Z6754 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z686,Z3564,(R Z7463 u104 104),Z686⟩,⟨(R u91 Z1429 91),Z4604,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2194,Z5686,Z2194,Z2194⟩,⟨(R Z2827 u56 56),(R (R Z6833 u4 4) u68 68),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z828 u72 72),Z3749,Z7728,(R Z828 u72 72)⟩,⟨(R u91 Z1586 91),(R Z5085 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2354,(R (R Z5982 u4 4) u68 68),Z2354,Z2354⟩,⟨(R u121 Z2973 121),Z6907,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),Z3204,(R Z7088 u108 108),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨Z1111,Z4116,Z1111,Z1111⟩,⟨Z1821,Z5276,Z1821,Z1821⟩,⟨Z2557,Z6580,Z2557,Z2557⟩⟩,⟨⟨(R u91 Z554 91),Z3375,Z7259,(R u91 Z554 91)⟩,⟨Z1352,Z4396,Z1352,Z1352⟩,⟨(R u37 Z1973 37),(R Z5474 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2676,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z739,Z3598,Z7513,Z739⟩,⟨Z1500,Z4684,Z1500,Z1500⟩,⟨Z2231,Z5760,Z2231,Z2231⟩,⟨(R u120 Z2886 120),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z904,Z3778,(R Z7774 u104 104),Z904⟩,⟨Z1630,(R Z5106 u78 78),Z1630,Z1630⟩,⟨Z2392,(R (R Z6011 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6934,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3111 57),(R Z6985 u108 108),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z3823,(R Z7806 u104 104),(R u27 Z945 27)⟩,⟨Z1656,(R Z5145 u78 78),Z1656,Z1656⟩,⟨Z2438,(R Z6072 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R u8 Z368 8),Z3264,Z7142,(R u8 Z368 8)⟩,⟨Z1182,(R Z4188 u78 78),Z1182,Z1182⟩,⟨(R u37 Z1879 37),Z5361,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2583,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2583,Z2583⟩⟩,⟨⟨Z618,Z3443,Z7337,Z618⟩,⟨(R u91 Z1384 91),Z4488,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2118,Z5550,Z2118,Z2118⟩,⟨(R u37 Z2714 37),(R (R Z6792 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z773,Z3649,Z7640,Z773⟩,⟨Z1520,Z5013,Z1520,Z1520⟩,⟨(R u37 Z2284 37),Z5821,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2929 57),(R (R Z6869 u4 4) u68 68),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3169,(R Z7013 u104 104),(R u1 Z41 1)⟩,⟨(R Z1012 u4 4),Z3864,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1737,(R Z5172 u78 78),Z1737,Z1737⟩,⟨Z2454,Z6308,Z2454,Z2454⟩⟩,⟨⟨Z472,(R u120 Z3292 120),Z7177,Z472⟩,⟨(R u8 Z1209 8),Z4268,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1901 101),Z5410,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2618,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2618,Z2618⟩⟩,⟨⟨Z674,Z3495,Z7428,Z674⟩,⟨(R u27 Z1401 27),Z4560,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2163,Z5641,Z2163,Z2163⟩,⟨(R Z2777 u56 56),(R (R (R Z6821 u4 4) u68 68) u104 104),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u8 Z795 8),Z3719,Z7691,(R u8 Z795 8)⟩,⟨(R u27 Z1558 27),(R Z5067 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2325,(R (R Z5958 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u121 Z2945 121),Z6890,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3192,Z7058,(R u65 Z125 65)⟩,⟨(R Z1041 u68 68),Z3891,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1787,(R Z5213 u86 86),Z1787,Z1787⟩,⟨(R u121 Z2525 121),Z6512,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z510 u78 78),Z3309,(R Z7207 u104 104),(R Z510 u78 78)⟩,⟨Z1307,(R Z4336 u86 86),Z1307,Z1307⟩,⟨(R u101 Z1940 101),(R Z5458 u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2655,(R (R Z6758 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨Z690,Z3570,(R Z7467 u104 104),Z690⟩,⟨(R Z1469 u21 21),Z4624,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2217 u108 108),Z5700,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 Z2833 120),(R (R Z6837 u4 4) u68 68),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u65 Z859 65),Z3754,(R (R Z7741 u104 104) u108 108),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R (R Z5089 u78 78) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2361,(R (R Z5990 u4 4) u68 68),Z2361,Z2361⟩,⟨(R u121 Z2977 121),Z6913,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3208,(R Z7110 u104 104),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1115,(R Z4128 u78 78),Z1115,Z1115⟩,⟨Z1829,Z5310,Z1829,Z1829⟩,⟨Z2562,(R Z6624 u104 104),Z2562,Z2562⟩⟩,⟨⟨Z560,Z3382,(R Z7267 u104 104),Z560⟩,⟨Z1356,Z4420,Z1356,Z1356⟩,⟨(R u101 Z1997 101),(R Z5481 u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2680 120),(R (R Z6775 u4 4) u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z751,Z3614,Z7526,Z751⟩,⟨Z1504,Z4704,Z1504,Z1504⟩,⟨Z2235,Z5768,Z2235,Z2235⟩,⟨(R u120 Z2892 120),(R (R Z6853 u4 4) u68 68),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z909,Z3786,(R Z7781 u108 108),Z909⟩,⟨Z1635,(R Z5113 u78 78),Z1635,Z1635⟩,⟨Z2406,(R (R Z6018 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3066,Z6940,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3136 121),Z6995,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z3833,(R Z7811 u104 104),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5151 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2442,Z6124,Z2442,Z2442⟩⟩,⟨⟨Z406,Z3270,(R Z7149 u104 104),Z406⟩,⟨(R u85 Z1188 85),Z4204,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1883 37),Z5376,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2587,(R (R Z6728 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨Z642,Z3449,(R Z7354 u104 104),Z642⟩,⟨(R u91 Z1389 91),Z4512,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2129,Z5574,Z2129,Z2129⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6797 u4 4) u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z777,Z3666,Z7646,Z777⟩,⟨Z1526,Z5018,Z1526,Z1526⟩,⟨(R u37 Z2291 37),Z5851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),(R (R Z6873 u4 4) u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3174,Z7022,(R u1 Z45 1)⟩,⟨Z1016,Z3874,Z1016,Z1016⟩,⟨Z1753,(R Z5178 u78 78),Z1753,Z1753⟩,⟨Z2464,Z6328,Z2464,Z2464⟩⟩,⟨⟨Z481,Z3297,(R Z7181 u108 108),Z481⟩,⟨(R u8 Z1218 8),Z4284,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1908 37),(R Z5432 u86 86),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2626,(R (R Z6745 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z678,Z3512,(R Z7445 u104 104),Z678⟩,⟨(R u91 Z1421 91),Z4572,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2167 u108 108),Z5661,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2784,(R (R Z6825 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z809,Z3727,Z7696,Z809⟩,⟨(R u27 Z1565 27),(R (R Z5073 u78 78) u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2341,(R (R Z5966 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u57 Z2949 57),Z6895,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3196,Z7067,(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4076,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z1801,(R Z5220 u86 86),Z1801,Z1801⟩,⟨Z2544,(R Z6542 u108 108),Z2544,Z2544⟩⟩,⟨⟨(R u27 Z522 27),Z3319,(R Z7231 u108 108),(R u27 Z522 27)⟩,⟨Z1329,(R Z4352 u86 86),Z1329,Z1329⟩,⟨(R u37 Z1959 37),(R Z5464 u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2662,(R (R Z6762 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z695,Z3577,Z7475,Z695⟩,⟨Z1476,Z4648,Z1476,Z1476⟩,⟨Z2222,Z5711,Z2222,Z2222⟩,⟨(R u120 Z2839 120),(R (R (R Z6841 u4 4) u68 68) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3758,(R Z7745 u104 104),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1616,(R (R Z5093 u78 78) u86 86),Z1616,Z1616⟩,⟨(R Z2377 u78 78),(R (R (R Z5997 u4 4) u68 68) u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z2981 121),Z6921,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3219,Z7119,(R (R Z347 u69 69) u72 72)⟩,⟨Z1154,(R Z4140 u78 78),Z1154,Z1154⟩,⟨Z1847,(R Z5321 u86 86),Z1847,Z1847⟩,⟨Z2567,Z6694,Z2567,Z2567⟩⟩,⟨⟨Z581,Z3413,(R Z7272 u108 108),Z581⟩,⟨(R u27 Z1364 27),Z4436,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2009 u104 104),(R Z5492 u86 86),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2686 120),(R (R Z6779 u4 4) u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z755,Z3619,Z7535,Z755⟩,⟨Z1508,Z4732,Z1508,Z1508⟩,⟨Z2239,Z5774,Z2239,Z2239⟩,⟨(R u120 Z2900 120),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z923,Z3795,Z7786,Z923⟩,⟨Z1642,(R Z5127 u78 78),Z1642,Z1642⟩,⟨Z2418,(R (R Z6026 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3074,Z6949,Z3074,Z3074⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40452 ok40452)
