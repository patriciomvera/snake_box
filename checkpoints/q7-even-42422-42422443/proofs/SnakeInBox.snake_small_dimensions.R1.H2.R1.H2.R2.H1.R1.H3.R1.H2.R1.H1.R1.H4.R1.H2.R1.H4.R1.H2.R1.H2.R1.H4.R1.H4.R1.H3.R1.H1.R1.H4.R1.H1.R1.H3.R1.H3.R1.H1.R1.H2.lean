import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 9445795923012080205892) (lf 57349)) (node (lf 125906229436579) (lf 1035920282600914984) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1144000075715575836) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 1112511166368432188) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 927828394254614662) (lf 3408193) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819226767) (lf 963869285632622644) (lf 12819226767) (lf 12819226767)) (node (lf 1925325) (lf 9298185926231953539112) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 103364830920736) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3244397) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1144024264971190339) (lf 1368215) (lf 1368215)) (node (lf 12544308438262509879364) (lf 9298023803242437673012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131093) (lf 130856648556636) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014166282395) (lf 1116999920173121560) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 9298059816646293913624) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555767837) (lf 9150621013826612281444) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 8191291202118238208026) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335431) (lf 3408153) (lf 9445804936808404729936) (lf 1335431)) (node (lf 11745435815) (lf 900814492802809900) (lf 11745435815) (lf 11745435815)) (node (lf 125907840344261) (lf 8412490003615593103390) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 129754385449064) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 900822189384204346) (lf 1466419) (lf 1466419)) (node (lf 6241755205) (lf 7084387488397454164012) (lf 6241755205) (lf 6241755205)) (node (lf 9298226494919463764140) (lf 122056797306916) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590831888008332066826) (lf 3252619) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1035945571368353878) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 9298185936127558189114) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 8191075022739054264334) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104918) (lf 878307490923020316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 7822176177757792567324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135028616763703452) (lf 10738393120) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9335178535360133824700) (lf 8191291205416773091360) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 12416524453) (lf 810743599766863918) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093634) (lf 9371720700947792756776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720846534) (lf 129751902421006) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 83418980840616371656237060) (lf 3359063) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568007182266614972436) (lf 954870336271843392) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5302181903) (lf 9371909854331165917228) (lf 5302181903) (lf 5302181903)) (node (lf 16040960209) (lf 108864268189756) (lf 16040960209) (lf 16040960209))) (node (node (lf 51129505521691) (lf 3383707) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001394393243) (lf 138551552344160) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868617) (lf 9150539933640156676168) (lf 16711868617) (lf 16711868617)) (node (lf 13872496543863466164280) (lf 8117261028144852451348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830173) (lf 810734803673841694) (lf 6509830173) (lf 6509830173)) (node (lf 12953575599) (lf 8412499009715336232988) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664121374) (lf 13959299123) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 8117450188125295378468) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668231) (lf 3391797) (lf 2751668231) (lf 2751668231)) (node (lf 59927477723173) (lf 1116988373153112110) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 7822320299542938452008) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 140747421515796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417815) (lf 1144021520621748288) (lf 417815) (lf 417815)) (node (lf 6510223433) (lf 8412553062806469427246) (lf 6510223433) (lf 6510223433)) (node (lf 2007267) (lf 114362497499206) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682645) (lf 837753102903230488) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 1135033563021803622) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376087579) (lf 9298276015816687157320) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8117450179329202356244) (lf 17114816699) (lf 17114816699))) (node (node (lf 1335331) (lf 810740301231980584) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601568) (lf 8486403079600620503068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 70925010329633) (lf 17180917879) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249067257) (lf 8781532987974186729532) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 9445669823322025230406) (lf 548871)) (node (lf 125906229436549) (lf 1134999474403246120) (lf 125906229436549) (lf 125906229436549)) (node (lf 811075) (lf 9371972895929856196636) (lf 811075) (lf 811075)) (node (lf 59930430971941) (lf 1112519962998456388) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 270351) (lf 3547567) (lf 270351) (lf 270351)) (node (lf 131404458745999) (lf 1026919680415924276) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925327) (lf 9371981909726180720680) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845393964) (lf 120957017227296) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 88520954929301) (lf 3162479) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 116561319559252) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 9371972909123995729972) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 130856782774366) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282383) (lf 1144021517937393688) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 1143997876692320280) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718491165) (lf 9372063007504822370404) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719037) (lf 8191093047033168429088) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3162395) (lf 9445795936206219739228) (lf 1597579)) (node (lf 15503515811) (lf 94567328907308) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 8486403080700132130846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099004218327990436) (lf 81373390077966) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46730922074131) (lf 3260747) (lf 46730922074131) (lf 46730922074131)) (node (lf 417811) (lf 102263910301754) (lf 417811) (lf 417811)) (node (lf 14832771277) (lf 864785692898099244) (lf 14832771277) (lf 14832771277)) (node (lf 13503516619794991923246) (lf 140748495257636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1135024766928781398) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 9298276008120105762874) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974951) (lf 7305757407988951777294) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 107212853477404) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 9150341751067296202780) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 1466410) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 8707854082677108604960) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 878307492130979886) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 9297942731852075089960) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 87970862596116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 105559559266368) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448519) (lf 1135001672419639340) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 12617318460) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477269) (lf 3277185) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 139651063988320) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14295834777) (lf 1026930672914923592) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 7231844334202947633172) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 86870747512862) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 7084360458003596869660) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 14765416540) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 990882084955062308) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4899282969) (lf 3522869) (lf 4899282969) (lf 4899282969)) (node (lf 15906349229) (lf 1135014320159031342) (lf 15906349229) (lf 15906349229)) (node (lf 630851) (lf 9150485872852442087464) (lf 630851) (lf 630851)) (node (lf 7449976939) (lf 103364428267546) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 109957605818435) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1728595) (lf 9150485876150976970798) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 129755660517446) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489084564) (lf 900803497686532120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221912093) (lf 1135043458626453624) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853203) (lf 8486529211176512684116) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 8707800032884510294036) (lf 2072701) (lf 2072701))) (node (node (lf 15235063971) (lf 864783496760524840) (lf 15235063971) (lf 15235063971)) (node (lf 12953575585) (lf 954848889352650780) (lf 12953575585) (lf 12953575585)) (node (lf 70925010214945) (lf 1112511164086730778) (lf 70925010214945) (lf 70925010214945)) (node (lf 17249050817) (lf 7674737355146901635140) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 8191345275000580702288) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 783720902490964012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 9298275991627431346204) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304280612) (lf 1062958375723958342) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 12953444521) (lf 1116999922052169780) (lf 12953444521) (lf 12953444521)) (node (lf 1925339) (lf 8412499018511429255212) (lf 1925339) (lf 1925339)) (node (lf 16980484331) (lf 130852622024736) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805780629) (lf 3285391) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 1117009268907638868) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 8486403096093294919738) (lf 14832804037) (lf 14832804037)) (node (lf 16980582645) (lf 17180917864) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 8412426952121298173980) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121531399715726917660) (lf 12013649934) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139104664527069) (lf 999887084515049504) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3293467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1035922481624170540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 6420241649148895789096) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 9529802766) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 46731190542357) (lf 3211601) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 1116999922454822970) (lf 1466515) (lf 1466515)) (node (lf 15906611405) (lf 900814489917128748) (lf 15906611405) (lf 15906611405)) (node (lf 17114718443) (lf 13959299114) (lf 17114718443) (lf 17114718443))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 125357412614240) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430134423) (lf 1026926274868412480) (lf 14430134423) (lf 14430134423)) (node (lf 2023655) (lf 7674737325460087685134) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 1116999920441557020) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 6862963500321660567580) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701911) (lf 12617441340) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 1153009474127855648) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 963865987097739310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 9297969753449839362088) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 107762072190996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516071190661) (lf 3244381) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 1035933476740448320) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966972615) (lf 9298185928430976794668) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 108864805060676) (lf 1007733) (lf 1007733))) (node (node (lf 10478164998020239958036) (lf 878287699444989976) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 35738222026797) (lf 1117018065000661092) (lf 35738222026797) (lf 35738222026797)) (node (lf 117661972889752) (lf 1144024264971386952) (lf 117661972889752) (lf 117661972889752)) (node (lf 8389615675) (lf 7231862348601457147924) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910169) (lf 1116999920575774750) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 7822257242551085383708) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 1466472) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70926889590849) (lf 936856480001851434) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 221195) (lf 3506487) (lf 221195) (lf 221195)) (node (lf 34637770743823) (lf 837768496066019380) (lf 34637770743823) (lf 34637770743823)) (node (lf 647179) (lf 9298113868637915480104) (lf 647179) (lf 647179)) (node (lf 7449960491) (lf 120956614574106) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3457383) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 1035937872303685643) (lf 1515671) (lf 1515671)) (node (lf 14430134419) (lf 1116988373153349678) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 122059750096976) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 963853892469833752) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1144052856904466556) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846151899) (lf 1117018059967332448) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 999880488116797460) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528357437477) (lf 900827139132686376) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559201) (lf 9298113862040845713436) (lf 12953559201) (lf 12953559201)) (node (lf 6913040483) (lf 936847139790258212) (lf 6913040483) (lf 6913040483)) (node (lf 3195139) (lf 936856481612562500) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 9445732879214366670928) (lf 1335429)) (node (lf 3154452519) (lf 837764093187670060) (lf 3154452519) (lf 3154452519)) (node (lf 97926090784102505085681668) (lf 7379454321087469649950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 1062963873282097232) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 1417385) (lf 1144013269854871604) (lf 1417385) (lf 1417385)) (node (lf 1679437) (lf 7084360466799689891884) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 107763145932836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 1144030866671910996) (lf 3825541145) (lf 3825541145)) (node (lf 14295802005) (lf 1026922976333529146) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 5903624714399380570126) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 878300893853155356) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 6346436651858344083484) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766813) (lf 12013748250) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 882793494874718240) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 565253) (lf 3195173) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 1135001673426501676) (lf 3825541157) (lf 3825541157)) (node (lf 113812943986823) (lf 774711501327269928) (lf 113812943986823) (lf 113812943986823)) (node (lf 108203214782563847118798886) (lf 114358739402766) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 1144021520219095098) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747535) (lf 9371846803936382615596) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 15838576682) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 3416479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67623924883483) (lf 136347495694403) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076798001593970114710) (lf 1144019866924875840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 8781650056275731136526) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 53330676293663) (lf 1144000076588236828) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 8412490002516081475612) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938719) (lf 13288128563) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099734106302) (lf 7231970443788607258660) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 1026916381881040942) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 9150422822457658785832) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 122055723565076) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 1135012668542779456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966972559) (lf 9298276000423524368428) (lf 14966972559) (lf 14966972559)) (node (lf 811091) (lf 13154189380) (lf 811091) (lf 811091))) (node (node (lf 103914386186389) (lf 774702708119928856) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 1144039662764933220) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 9371972920119112007752) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 990873288056324116) (lf 16980599003) (lf 16980599003))) (node (node (lf 864779649745649816) (lf 774711504212951080) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 9150422815860589019164) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010329693) (lf 15972810803) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421270592) (lf 1062970465587003434) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 900818890849321012) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99740291233317385855844362) (lf 1134999473396383784) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16040943843) (lf 130852219371546) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3228009) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 1117002671837872200) (lf 1466519) (lf 1466519)) (node (lf 46734814781461) (lf 9371981913024715604014) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 140751448047696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 1026927927625547800) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 864774697781821464) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956933029675162) (lf 1135033558256894048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 6936696432321592819738) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274378863047984037892) (lf 92368305651752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 1026906483659112476) (lf 17248559289) (lf 17248559289)) (node (lf 15504007331) (lf 135804584968234) (lf 15504007331) (lf 15504007331)) (node (lf 3326211) (lf 8781641078763290329156) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8191291226307494019142) (lf 548869)) (node (lf 99517413531813) (lf 1035935127954047016) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 8486529180390187106332) (lf 565315) (lf 565315)) (node (lf 55531981545509) (lf 1112497972765573188) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 927837190347636870) (lf 3440961) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16040583343) (lf 963877534721294388) (lf 16040583343) (lf 16040583343)) (node (lf 1679499) (lf 9371972902526925963304) (lf 1679499) (lf 1679499)) (node (lf 13429788191944845590604) (lf 107762877497376) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2214797333) (lf 3260781) (lf 2214797333) (lf 2214797333)) (node (lf 2023591) (lf 1144024269602144328) (lf 2023591) (lf 2023591)) (node (lf 12544308438262509879316) (lf 8486403092794760036404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 140752253354076) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326811) (lf 1134990678310223896) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 9371846792941266337816) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555702301) (lf 9298194966416557129828) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180221) (lf 936833391868379162) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597575) (lf 3424537) (lf 8707863122861712195676) (lf 1597575)) (node (lf 11342766215) (lf 900827139401121836) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 9150359766565317345310) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 140749501890664) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 954865384912748602) (lf 434227) (lf 434227)) (node (lf 7315497029) (lf 8486340038001930223660) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 11006705700) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 3375481) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 1117010364661170262) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9371972912422530613306) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 7231862345302922264590) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104910) (lf 954870333855924252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 756690505747988508) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1135028616763637916) (lf 16577200160) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445872510601273245884) (lf 936836690403262496) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 878300895061114926) (lf 101166412513444) (lf 101166412513444)) (node (lf 7896134315035445444742) (lf 7379481348182792060968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846502) (lf 130851414065166) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 963875882702389312) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449862223) (lf 1026915279752134700) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 114361826410556) (lf 1958125) (lf 1958125))) (node (node (lf 33537051025429) (lf 3408255) (lf 33537051025429) (lf 33537051025429)) (node (lf 855787295844221082) (lf 139646433230859) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430052505) (lf 9371900862525073948744) (lf 14430052505) (lf 14430052505)) (node (lf 13872528070710259417144) (lf 6051252713483388846100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 53330676293661) (lf 864777999202385950) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 9150368772665060474908) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424395685918) (lf 13960110160) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841401) (lf 8191237164420267802660) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 335897) (lf 3424565) (lf 335897) (lf 335897)) (node (lf 1351139265865949220) (lf 1116999921649516590) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14027399367) (lf 900812290893873192) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757367775272) (lf 87971265249306) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7822230220957885309060) (lf 3440993) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516119) (lf 954873081494143048) (lf 516119) (lf 516119)) (node (lf 12396644407632502292552) (lf 9150422825756193669166) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007251) (lf 120959567364166) (lf 2007251) (lf 2007251))) (node (node (lf 121508719763613) (lf 837753098071392280) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 1144040758518464614) (lf 35738221977645) (lf 35738221977645)) (node (lf 6107586587) (lf 9372062992111659581512) (lf 6107586587) (lf 6107586587)) (node (lf 16846250171) (lf 882786897804951572) (lf 16846250171) (lf 16846250171))) (node (node (lf 2885984291) (lf 878300894658461736) (lf 2885984291) (lf 2885984291)) (node (lf 11806492703664705568800) (lf 9150485866255372320796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313297) (lf 17181892736) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249067201) (lf 9445615774628938547260) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 8707854103567829532742) (lf 286739)) (node (lf 6641602578041397330052) (lf 1135014319756378152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 9150620974244193681436) (lf 1614019) (lf 1614019)) (node (lf 57731139018789) (lf 936857586157355078) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 663567) (lf 3178821) (lf 663567) (lf 663567)) (node (lf 1071961176664227982) (lf 1026927929504596020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695883) (lf 9298275998224501112872) (lf 1695883) (lf 1695883)) (node (lf 110016824868412175078228012) (lf 122056528871456) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893333) (lf 3211631) (lf 10268893333) (lf 10268893333)) (node (lf 4362543157) (lf 1026937272601968724) (lf 4362543157) (lf 4362543157)) (node (lf 14295916693) (lf 9298023806540972556346) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 140752387571806) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606352326799) (lf 878288799225069596) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 6862900449926877265948) (lf 106115557138605) (lf 106115557138605)) (node (lf 105181121531399715726983244) (lf 9372081021903331885156) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653533) (lf 738678306798600224) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3195163) (lf 8781713150650979549278) (lf 1335443)) (node (lf 11745419399) (lf 107213927219244) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 9150485867354883948574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 84671925010446) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004465171) (lf 3293515) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 107214866743354) (lf 1482931) (lf 1482931)) (node (lf 15906513101) (lf 9150449846254446313516) (lf 15906513101) (lf 15906513101)) (node (lf 13503584176538449985582) (lf 12616957994) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 1144031962425442390) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856248573974) (lf 900825485033406528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974935) (lf 846754802251038734) (lf 974935) (lf 974935))) (node (node (lf 2214846493) (lf 1026906486276390940) (lf 2214846493) (lf 2214846493)) (node (lf 1564735) (lf 9297915703657241051164) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 2023466) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 8781641058972081029152) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 122887) (lf 3244331) (lf 122887) (lf 122887)) (node (lf 58826892337187) (lf 900815587818102830) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 6862999535715749363752) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 90169885884436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657349) (lf 3539287) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 107215269396544) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966989007) (lf 1144008871808598060) (lf 14966989007) (lf 14966989007)) (node (lf 1941713) (lf 129754989428796) (lf 1941713) (lf 1941713))) (node (node (lf 51129505521685) (lf 3309953) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126004372998078618) (lf 1035953267949748324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711852185) (lf 1035937872303882312) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 8117288049742616723476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6510092321) (lf 107212987695134) (lf 6510092321) (lf 6510092321)) (node (lf 17114325179) (lf 810733701276532764) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530088654) (lf 16577691740) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023808577) (lf 999889284209819684) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657146372) (lf 3359031) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 130304812884133) (lf 1144009972192886830) (lf 130304812884133) (lf 130304812884133)) (node (lf 745549) (lf 9298059825442386935848) (lf 745549) (lf 745549)) (node (lf 8255283307) (lf 107762474844186) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838675991) (lf 3457381) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 109964249792584) (lf 1515699) (lf 1515699)) (node (lf 5839167571) (lf 9371846805035894243374) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 130855172161606) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853224602) (lf 900827138058944536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311917) (lf 1144050654123114616) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846135515) (lf 9298185950421209350228) (lf 16846135515) (lf 16846135515)) (node (lf 70926889607261) (lf 9445669795834234535956) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1017911383462019235) (lf 878307491728326696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17248559295) (lf 8412670146501176623132) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600452128) (lf 1112511164489383968) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018049) (lf 8117459212916736180292) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 8707854109065387671632) (lf 1106053)) (node (lf 8412526040113556504708) (lf 810742500255236140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9372062967922403770396) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 1112518863621029958) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (node (lf 1433769) (lf 1135006071473012788) (lf 1433769) (lf 1433769)) (node (lf 1794187) (lf 9150368781461153497132) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 140748226822176) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416393365) (lf 3309935) (lf 12416393365) (lf 12416393365)) (node (lf 4362543145) (lf 1135023663659057236) (lf 4362543145) (lf 4362543145)) (node (lf 16443482325) (lf 9150485882748046737466) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 130857722298476) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 878296495806578716) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 8486213928416270598172) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121517887267174711324) (lf 9530433550) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104664527037) (lf 7305757417884556427296) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3326235) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1035935128222482476) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 7084324435803647606824) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 103363622961166) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801155093) (lf 3244369) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 1135009370007896122) (lf 1482805) (lf 1482805)) (node (lf 1062970472298815684) (lf 8412616112101741101100) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718439) (lf 14764703786) (lf 17114718439) (lf 17114718439))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 126453166162016) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 1035933474257371200) (lf 14967038151) (lf 14967038151)) (node (lf 2023639) (lf 8191246159524894654478) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 1134992877333479452) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 7084324429206577840156) (lf 8523358271) (lf 8523358271)) (node (lf 53332690001951) (lf 16577429564) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204578824415) (lf 846766893926006820) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4764852231) (lf 3440941) (lf 4764852231) (lf 4764852231)) (node (lf 90068884532267570048622602) (lf 95666840535086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416071) (lf 7084387486198430908456) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 108861583835156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1035935129564659776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040714439) (lf 9371972904725949218860) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 114362363281476) (lf 958563) (lf 958563))) (node (node (lf 88521223397525) (lf 711652313336627224) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 1135032459752079460) (lf 35738222026781) (lf 35738222026781)) (node (lf 136353804877976) (lf 8486529204579442917448) (lf 136353804877976) (lf 136353804877976)) (node (lf 8523833403) (lf 8117306064141126238228) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677893785) (lf 1134993976845107230) (lf 106113677893785) (lf 106113677893785)) (node (lf 9371810785588751483038) (lf 837755299040804892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144036915261587614) (lf 2023528) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70926889394241) (lf 107759119401002) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 352267) (lf 3522871) (lf 352267) (lf 352267)) (node (lf 61027123585067) (lf 837768491234181172) (lf 61027123585067) (lf 61027123585067)) (node (lf 745539) (lf 1026913080728879144) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 122056126218266) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3539303) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 1035937874786959432) (lf 2023609) (lf 2023609)) (node (lf 8043744303020015894674) (lf 9150611976940543574062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 13959495760) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 83572212629528) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 9297861658262689251352) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070875) (lf 1135032458745249888) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 1062930883168501780) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894308389) (lf 954855489308098600) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559293) (lf 963856088607408156) (lf 17248559293) (lf 17248559293)) (node (lf 15504023779) (lf 1062947929356861476) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 8191345268403510935620) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1153035862406922320) (lf 1597573)) (node (lf 6912548903) (lf 878304193461829676) (lf 6912548903) (lf 6912548903)) (node (lf 97926681079912863791333380) (lf 9150341752166807830558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079493) (lf 1112519963803762768) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 1581229) (lf 1144021519816441908) (lf 1581229) (lf 1581229)) (node (lf 5436448837) (lf 9150395803058917769260) (lf 5436448837) (lf 5436448837)) (node (lf 16980484301) (lf 108862657576996) (lf 16980484301) (lf 16980484301))) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 117657073090646) (lf 8120639529) (lf 8120639529)) (node (lf 16443416725) (lf 1116994970223116346) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 8117261024846317568014) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592719) (lf 837755301926486044) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 6420223628153316507676) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053717661) (lf 16577151002) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 8781532972581023940640) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 7046766629) (lf 1135014320024813612) (lf 7046766629) (lf 7046766629)) (node (lf 127008023060679) (lf 8412490009113151242280) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 120955809267726) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 900825487919087680) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465167) (lf 8486457131592242069548) (lf 5436465167) (lf 5436465167)) (node (lf 17114718383) (lf 15972810794) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 136352529055840) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430150857) (lf 8486529200181396406336) (lf 14430150857) (lf 14430150857)) (node (lf 13872528070710259515496) (lf 1062927584633618446) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 35736342732825) (lf 1144021518205829148) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 8486276978811053899804) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 13289021510) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 7674692301558441803812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898341) (lf 1026927929101942830) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047028805) (lf 9297996775047603634216) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 9932963860) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 1135014321366990912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040714383) (lf 9372062976718496792620) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 129755526299716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230805) (lf 878297595049787416) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 1117019160754192486) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376104027) (lf 9150620998433449492552) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 105563922088092) (lf 878296496611885096) (lf 105563922088092) (lf 105563922088092)) (node (lf 11806208975238779568160) (lf 9371783744745506291740) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 53332690051105) (lf 15973376110) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002361) (lf 7305793462074738245692) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 3154370575) (lf 3178813) (lf 3154370575) (lf 3154370575)) (node (lf 11142328850567594819598) (lf 900827139937992756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695949) (lf 1144006672785342504) (lf 1695949) (lf 1695949)) (node (lf 16846282987) (lf 140747824168986) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3309929) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 1135017066589290568) (lf 1564839) (lf 1564839)) (node (lf 64327672045637) (lf 9298276001523035996206) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 122060555403356) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 1035911486507892760) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 9150449835259330035736) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810525) (lf 1135043453861691488) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 8191075029336124031002) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 107213658783784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695649) (lf 1035913683048071196) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 135805524607018) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 1062957271447568452) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8707800060372300988486) (lf 155655)) (node (lf 125906229469349) (lf 1116985075893731368) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9150611967044938924060) (lf 581699) (lf 581699)) (node (lf 64328745951333) (lf 1112511166905303108) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 927837191354310794) (lf 3473729) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16040452239) (lf 98965375418420) (lf 16040452239) (lf 16040452239)) (node (lf 1695939) (lf 9150620980841263448104) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 108862389141536) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410069) (lf 3309933) (lf 3825410069) (lf 3825410069)) (node (lf 2023575) (lf 963886877818667092) (lf 2023575) (lf 2023575)) (node (lf 12544308438262509764628) (lf 9371846808334429126708) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566565) (lf 14899019870) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 1135014318682636312) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 1035911484024815640) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725987057693) (lf 9371981942711529554020) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 738678302637850656) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1204363) (lf 3490073) (lf 9445732885811436437596) (lf 1204363)) (node (lf 15503532199) (lf 954857688331354156) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 9371720695450234617886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260004) (lf 1112519965682810988) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 15944596496403) (lf 3195211) (lf 15944596496403) (lf 15944596496403)) (node (lf 483379) (lf 954870335869190202) (lf 483379) (lf 483379)) (node (lf 7315628109) (lf 9150422824656682041388) (lf 7315628109) (lf 7315628109)) (node (lf 69826438291503) (lf 129753378816036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957988797898440714) (lf 3408249) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 1117010368419266646) (lf 12953526441) (lf 12953526441)) (node (lf 52232641372183) (lf 9150620990736868098106) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 738668411193950222) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843072142) (lf 963877533110681628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 8412471988117571960860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298154428528259072156) (lf 12013830180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 9445669802431304302624) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503907) (lf 864786795295408174) (lf 25841543503907) (lf 25841543503907)) (node (lf 8486430125394151096454) (lf 8412499016312405999656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 140747018862606) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 963877535526600768) (lf 103916265447573) (lf 103916265447573)) (node (lf 6375989263) (lf 1035922479141093420) (lf 6375989263) (lf 6375989263)) (node (lf 2105583) (lf 120958896275516) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069845) (lf 3473791) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004373065261234) (lf 139647305891936) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711868569) (lf 8486466154184659615816) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 720657307058569236) (lf 17249018101) (lf 17249018101))) (node (node (lf 4362346521) (lf 878307491057238046) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 9371729701549977747484) (lf 17114341567) (lf 17114341567)) (node (lf 105785658223678075989245982) (lf 13959618640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023841377) (lf 882795693897973796) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 598041) (lf 3473717) (lf 598041) (lf 598041)) (node (lf 12684992677) (lf 1135002772938129454) (lf 12684992677) (lf 12684992677)) (node (lf 14027399365) (lf 8412616109902717845544) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757233557544) (lf 90170288537626) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 319511) (lf 963880280748900424) (lf 319511) (lf 319511)) (node (lf 14027432137) (lf 8412580084404233699374) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 122059079008326) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730837) (lf 864774700667502616) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221977629) (lf 1144040762276560998) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255135771) (lf 9372081006510169096264) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 2886000675) (lf 837761898996252712) (lf 2886000675) (lf 2886000675)) (node (lf 11806492703664571351072) (lf 9298059818845317169180) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 53332555735073) (lf 98416223141908) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050873) (lf 8191246184813662093372) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 8781650087062056714310) (lf 548883)) (node (lf 8412526040113757855906) (lf 1144006673658003496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9298194926834138529820) (lf 1630403) (lf 1630403)) (node (lf 59930162274341) (lf 1112503470458011718) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5436088335) (lf 3195205) (lf 5436088335) (lf 5436088335)) (node (lf 12953444525) (lf 1035926879670681652) (lf 12953444525) (lf 12953444525)) (node (lf 1794243) (lf 9372080988917983051816) (lf 1794243) (lf 1794243)) (node (lf 13429788191944442740780) (lf 10738270240) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10805780631) (lf 3244399) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 1035944471856726100) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 9371810782835944980538) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564533) (lf 15838576744) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365609119) (lf 756690508633669660) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 7895918118056491204636) (lf 106115557138589) (lf 106115557138589)) (node (lf 105180088500219139439820828) (lf 1466487) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224653501) (lf 936836688792338464) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3244315) (lf 1153051255569743976) (lf 1597587)) (node (lf 15503581351) (lf 1026915282369413164) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 9371846796239801221150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820014244) (lf 87970459942926) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46731190509587) (lf 3342667) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532083) (lf 1026922978950807610) (lf 1532083) (lf 1532083)) (node (lf 14832738501) (lf 9298023798844391161900) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538181550126) (lf 13153894442) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 1144031966183538774) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 8486403099391829803072) (lf 14967038163) (lf 14967038163)) (node (lf 2040055) (lf 882783599270068238) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 1035913685531148316) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 9371702679952213475356) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701915) (lf 12616958003) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711701987074490430) (lf 9445723845626832846880) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 32438747488291) (lf 900827139535339566) (lf 32438747488291) (lf 32438747488291)) (node (lf 57729259987013) (lf 7084360464600666636328) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 9932455956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339658901) (lf 3178845) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 1026926277485690944) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040730831) (lf 8486529189186280128556) (lf 16040730831) (lf 16040730831)) (node (lf 2105553) (lf 130854501072956) (lf 2105553) (lf 2105553))) (node (node (lf 51131384602653) (lf 109964249595915) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 1035953271707844708) (lf 1548349) (lf 1548349)) (node (lf 16711753881) (lf 1117002666804510792) (lf 16711753881) (lf 16711753881)) (node (lf 2056315) (lf 8707583860102396117012) (lf 2056315) (lf 2056315))) (node (node (lf 88521357631641) (lf 1026907585788018718) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 7084387479601361141788) (lf 12819226783) (lf 12819226783)) (node (lf 1004422578034032798) (lf 14899634270) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70927023611969) (lf 1153011673151111204) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 129754989961380) (lf 1144009971319988270) (lf 129754989961380) (lf 129754989961380)) (node (lf 876621) (lf 9371846801737359360040) (lf 876621) (lf 876621)) (node (lf 7315742763) (lf 108861986488346) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838659603) (lf 3359079) (lf 5838659603) (lf 5838659603)) (node (lf 1564857) (lf 1026930675532202056) (lf 1564857) (lf 1564857)) (node (lf 14430150867) (lf 9150539919346505515054) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 140750776959046) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651873428) (lf 954846693215076376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723839311901) (lf 1144050657881211000) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853147) (lf 9298194957620464107604) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 8191345242015231868948) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1351717) (lf 900812293779554344) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 8486457122796149047324) (lf 12953559225) (lf 12953559225)) (node (lf 12987084341976450695200) (lf 882803944261713956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157564759124410560) (lf 891820485338775620) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 9445723872015111913552) (lf 1138821)) (node (lf 8412526040113757855876) (lf 878300894926897196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 9372080982320913285148) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 999913478498795600) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 1581231) (lf 1135014320561684532) (lf 1581231) (lf 1581231)) (node (lf 1925259) (lf 9371729710346070769708) (lf 1925259) (lf 1925259)) (node (lf 16980484325) (lf 11006197796) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416458905) (lf 3342703) (lf 12416458905) (lf 12416458905)) (node (lf 4362543129) (lf 1135023667417153620) (lf 4362543129) (lf 4362543129)) (node (lf 14832803989) (lf 9371846811632964010042) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 140753327095916) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 878297595318222876) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 9150296715071022415900) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715324264476) (lf 16577052686) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139104664395965) (lf 8191201133424225517600) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 172037) (lf 3391773) (lf 172037) (lf 172037)) (node (lf 57727112241189) (lf 1116987274916986924) (lf 57727112241189) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 7379472340983537303592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 107761669537806) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509573) (lf 3260753) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538930286613) (lf 1135014320964337722) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465223) (lf 8486403088396713525292) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 14898937898) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539944263818) (lf 3375485) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064422427) (lf 126456924258400) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038103) (lf 1116998268757999680) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 9445723835731228196878) (lf 2039929) (lf 2039929))) (node (node (lf 4362346527) (lf 1134992876326379548) (lf 4362346527) (lf 4362346527)) (node (lf 4228341807) (lf 7379472334386467536924) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701855) (lf 13154803780) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 882795691481841700) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 95663954616366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7047028807) (lf 7379535391378320605224) (lf 7047028807) (lf 7047028807)) (node (lf 57731273269289) (lf 114359142055956) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117110136348821) (lf 3293533) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 1116998270033264704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13893165199) (lf 9150620983040286703660) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 120959433146436) (lf 958515) (lf 958515))) (node (node (lf 103914654638235) (lf 878288798956634136) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311931) (lf 1135032463510175844) (lf 68723839311931) (lf 68723839311931)) (node (lf 136353804779672) (lf 9150611991234194735176) (lf 136353804779672) (lf 136353804779672)) (node (lf 17114833147) (lf 738671709728833556) (lf 17114833147) (lf 17114833147))) (node (node (lf 864779649745649816) (lf 1144001176099864606) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 8412553052910864777244) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 15839158380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 1071964470836232234) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171595) (lf 3359035) (lf 1171595) (lf 1171595)) (node (lf 61026049810447) (lf 864790093830291508) (lf 61026049810447) (lf 61026049810447)) (node (lf 876611) (lf 1035920280117837864) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 10335617050) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546515) (lf 3178857) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 1035937878545055816) (lf 1564851) (lf 1564851)) (node (lf 1744981) (lf 9371972905825460846638) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 129756331606096) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 107212585041944) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 6420178589958019465240) (lf 68723570745373) (lf 68723570745373)) (node (lf 14698569883) (lf 1144039658134208608) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 1071938082557460500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528894341157) (lf 954870334661230632) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728417) (lf 9150548916650155622428) (lf 141300197728417) (lf 141300197728417)) (node (lf 15772459235) (lf 1153019921904435236) (lf 15772459235) (lf 15772459235)) (node (lf 3293443) (lf 990899677141106756) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 8781713142954398154832) (lf 1138823)) (node (lf 6912598055) (lf 864785695783780396) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 7895981169550786134046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134706081079461) (lf 1153035865829670992) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161207443) (lf 3260743) (lf 14161207443) (lf 14161207443)) (node (lf 1581225) (lf 864793392365174842) (lf 1581225) (lf 1581225)) (node (lf 6241787981) (lf 9297969755648862617644) (lf 6241787981) (lf 6241787981)) (node (lf 16980484269) (lf 114360215797796) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707987) (lf 3506547) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526453) (lf 117660831187030) (lf 12953526453) (lf 12953526453)) (node (lf 134705007206597) (lf 8486529196882861523002) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 9445426598155821203470) (lf 16980549813) (lf 16980549813))) (node (node (lf 7010483411371519295630) (lf 878304192388087836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 6862945485923151052828) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135028616763703500) (lf 10737836064) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872513900345000124) (lf 7674737335355692335136) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 1144008872681259052) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 127007083520135) (lf 8486276985408123666472) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407143526599) (lf 122055320911886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840614172431630340) (lf 3424597) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 900827140743299136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6375989319) (lf 9150539918246993887276) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 17180917802) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236565) (lf 3539325) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665754) (lf 138547794247776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711868629) (lf 9298185939426093072448) (lf 16711868629) (lf 16711868629)) (node (lf 113643749955258445950943288) (lf 5903651739295679725588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528777241) (lf 756691608145297438) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 9150359765465805717532) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664186958) (lf 13288529990) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881518900173848766) (lf 846766896878944292) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 1035935128356700206) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047094345) (lf 864783493874843688) (lf 7047094345) (lf 7047094345)) (node (lf 66527500509225) (lf 129752305074196) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309074) (lf 3293535) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516153) (lf 1144019867797536832) (lf 516153) (lf 516153)) (node (lf 1712209) (lf 9372080991117006307372) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 130855037943876) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 810731505138958360) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 1117019164512288870) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241869851) (lf 9298194951023394340936) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 8117414150532183326740) (lf 17114816747) (lf 17114816747))) (node (node (lf 105563922088088) (lf 783718703467708456) (lf 105563922088088) (lf 105563922088088)) (node (lf 11806492703664705601592) (lf 864776896805077020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329681) (lf 16577839214) (lf 70925010329681) (lf 70925010329681)) (node (lf 17249067261) (lf 8117450201319434911804) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 81605370723245044522893318) (lf 3350935) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 954862086377865268) (lf 11745419407) (lf 11745419407)) (node (lf 1679555) (lf 8486529186987256873000) (lf 1679555) (lf 1679555)) (node (lf 1126030764565946594) (lf 90170691190816) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429642887) (lf 3178861) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 1135017070347386952) (lf 1564823) (lf 1564823)) (node (lf 51132995510293) (lf 7084387492795500675124) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 14764802140) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615255) (lf 1035935126880305176) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 9371810764144247308312) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 1144050653250650208) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768221) (lf 846761396367867930) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044026257412) (lf 1026913083346157608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559265) (lf 1116978477548699676) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 990895284127760444) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 1071964470836527172) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 8781587036667273412678) (lf 286727)) (node (lf 125906229502117) (lf 1116999921246863400) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9298185919634883772444) (lf 680003) (lf 680003)) (node (lf 59930430971973) (lf 135802840219716) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7600842271574514024582) (lf 3522881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 107214464090164) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794255) (lf 9298194933431208296488) (lf 1794255) (lf 1794255)) (node (lf 13429720636300764741676) (lf 114359947362336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330428900450345598996) (lf 3342701) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 116557561462868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832804051) (lf 8486529193584326639668) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 129757271130206) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326807) (lf 1143997877564981272) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 1134990677303361560) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556701) (lf 9298276031209849946212) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 7231862355198526914592) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3522841) (lf 8781713149551467921500) (lf 1335435)) (node (lf 11745419427) (lf 954870334929666092) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 783713203023888414) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062975421309026468) (lf 1153057310131617900) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 29138736029715) (lf 3244363) (lf 29138736029715) (lf 29138736029715)) (node (lf 417827) (lf 963872584167505978) (lf 417827) (lf 417827)) (node (lf 14027432133) (lf 9297996777246626889772) (lf 14027432133) (lf 14027432133)) (node (lf 13503584176538450182222) (lf 130852890460196) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85232590957989897410068490) (lf 3424633) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 1135024763170685014) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672278) (lf 9298194943326812946490) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040503) (lf 8707601871202370748430) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140077751713934) (lf 85771235885084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 8486258964412544385052) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135028616360984732) (lf 16577232932) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023726687) (lf 8191345248612301635616) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 107763146588293) (lf 3162411) (lf 107763146588293) (lf 107763146588293)) (node (lf 32438747504683) (lf 864786790463569966) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489704943750) (lf 9150368779262130241576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 84672327663636) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 105562445185088) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449731087) (lf 1116987273641721900) (lf 7449731087) (lf 7449731087)) (node (lf 1958097) (lf 122058407919676) (lf 1958097) (lf 1958097))) (node (node (lf 51131384569883) (lf 3178881) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 139646433230915) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852233) (lf 9371909869724328706120) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 6936696429023057936404) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509830169) (lf 900806796221415454) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 6862999529118679597084) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 16577593424) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841345) (lf 9445615761434799013924) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 598057) (lf 3506485) (lf 598057) (lf 598057)) (node (lf 15906218149) (lf 1135002771931029550) (lf 15906218149) (lf 15906218149)) (node (lf 114362699792580) (lf 8486403086197690269736) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925227) (lf 10335109146) (lf 1925227) (lf 1925227))) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (node (lf 974871) (lf 109960491696200) (lf 974871) (lf 974871)) (node (lf 114912791199944) (lf 8486403089496225153070) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056439) (lf 13288407110) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228692) (lf 878307490654584856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311925) (lf 1135043454868357240) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967087323) (lf 1026937269984690260) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 8191291198819703324692) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11208532131) (lf 837761894164414504) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 9371846795140289593372) (lf 12953575613) (lf 12953575613)) (node (lf 70925010313249) (lf 846758101792555028) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224751809) (lf 8781541995173441486908) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 1153030364848783430) (lf 548899)) (node (lf 8412490009117514285188) (lf 1144021519011135528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 9371981903129110954012) (lf 1728707) (lf 1728707)) (node (lf 64328208785445) (lf 1112511167039520838) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 663585) (lf 3227973) (lf 663585) (lf 663585)) (node (lf 1433773) (lf 1116991672963498036) (lf 1433773) (lf 1433773)) (node (lf 1925315) (lf 7084333445201925619756) (lf 1925315) (lf 1925315)) (node (lf 15906726117) (lf 129753110380576) (lf 15906726117) (lf 15906726117))) (node (node (lf 101715631349909) (lf 3260783) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 1117009265149542484) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785941) (lf 900822186498523194) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 15972810856) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 711654509474201628) (lf 139101174472885) (lf 139101174472885)) (node (lf 105181121531399715726983196) (lf 9529876494) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224522429) (lf 990879885126090784) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1026927928967725100) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 1026907583170740254) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 1116994971498381370) (lf 1466531) (lf 1466531)) (node (lf 15906480325) (lf 9371810775139363586092) (lf 15906480325) (lf 15906480325)) (node (lf 16040943847) (lf 13288128554) (lf 16040943847) (lf 16040943847))) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 125353654517856) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 9371846814931498893376) (lf 14430134471) (lf 14430134471)) (node (lf 2089207) (lf 8707745986390446866446) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 1116978478823964700) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592303) (lf 6641602571436743295004) (lf 4362592303) (lf 4362592303)) (node (lf 53332690034719) (lf 12617932860) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304358887647) (lf 9445732852826087604256) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543626759) (lf 3309867) (lf 1543626759) (lf 1543626759)) (node (lf 90067113590792198824411146) (lf 954870335063883822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 7379508369780556333096) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 103364025614356) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108525703317) (lf 3195229) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460757) (lf 1026927930309902400) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448463) (lf 9150611975841031946284) (lf 14027448463) (lf 14027448463)) (node (lf 140753462198480) (lf 140750105870396) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 51131384569877) (lf 125353654517827) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 1117018061242564708) (lf 35738222026805) (lf 35738222026805)) (node (lf 136353804878024) (lf 1135017065582428232) (lf 136353804878024) (lf 136353804878024)) (node (lf 8523849851) (lf 6936714443421567451156) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910173) (lf 1116979578335592478) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 7379535384781250838556) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 16577708126) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590881) (lf 9445795905419894161444) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 122891) (lf 3424567) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 1144021519413788718) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 9150539916047970631720) (lf 745551) (lf 745551)) (node (lf 8255299691) (lf 114359544709146) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3424615) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 1026930679290298440) (lf 1515687) (lf 1515687)) (node (lf 14698586323) (lf 1026916379263762478) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 120960238452816) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853224596) (lf 954870333587488792) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33538661785629) (lf 1144052853146370172) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967070931) (lf 9298276022413756923988) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 990873288862040084) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29140078370853) (lf 900812289283219496) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171361) (lf 9150539909450900865052) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 1112496871106445348) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 9445624786226239815748) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 8781650092559614853200) (lf 1204357)) (node (lf 1368103) (lf 837764098019508268) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 6641584558137745408030) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 130307497681061) (lf 114361222627408) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 12953428137) (lf 1144013270727770164) (lf 12953428137) (lf 12953428137)) (node (lf 8634058124478226382986) (lf 6862999537914772619308) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906676941) (lf 103365099356196) (lf 15906676941) (lf 15906676941))) (node (node (lf 828750302635278484) (lf 3482023) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120705081) (lf 1144030862913814612) (lf 8120705081) (lf 8120705081)) (node (lf 16443416773) (lf 9150539925943575281722) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 140753461313646) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592731) (lf 810733704162213916) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 9371657643955939688476) (lf 103915996946589) (lf 103915996946589)) (node (lf 121510733455517) (lf 12013699092) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 7305793446681575456800) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 1116999921515298860) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 7822194198753371848744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 108861181181966) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801187861) (lf 3293521) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 1144016569262653498) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376005711) (lf 9150485875051465343020) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 852010) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618171440365453450) (lf 3391869) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 136348770959456) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430036119) (lf 1135012667535917120) (lf 14430036119) (lf 14430036119)) (node (lf 70926621122665) (lf 999877189581914126) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509830175) (lf 1135014318951071772) (lf 6509830175) (lf 6509830175)) (node (lf 4228341791) (lf 7822194192156302082076) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451415) (lf 16577495108) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106334) (lf 990882084149346340) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 107214061436974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 8412553059507934543912) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 120956211920916) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136283269) (lf 3162463) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1116999922857476160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040845519) (lf 9298194935630231552044) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 122058944790596) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682651) (lf 756688309610414104) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504365) (lf 1144039659006836836) (lf 33539064504365) (lf 33539064504365)) (node (lf 136353670561944) (lf 9298185943824139583560) (lf 136353670561944) (lf 136353670561944)) (node (lf 16980599019) (lf 846758097832984596) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521290514584) (lf 1144021518340046878) (lf 88521290514584) (lf 88521290514584)) (node (lf 70922862583841) (lf 8486340029205837201436) (lf 70922862583841) (lf 70922862583841)) (node (lf 53332690051153) (lf 16577822828) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680482238421467232) (lf 108858631045162) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 1269899) (lf 3391803) (lf 1269899) (lf 1269899)) (node (lf 11142112669538808283150) (lf 878307492533633076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 876635) (lf 1116985074618466344) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 129752707727386) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3211625) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 1117002668079775816) (lf 1466535) (lf 1466535)) (node (lf 51132995625029) (lf 9150620984139798331438) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 130855843250256) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 1026904287253135384) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 7379535382582227583000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846119067) (lf 1117019159478976608) (lf 16846119067) (lf 16846119067)) (node (lf 68726792364093) (lf 720660605593452570) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88253503491431971867082756) (lf 963862688562855976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526433) (lf 9371909845535072895004) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 114361222430762) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8707854102468317904964) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 9445795929609149972560) (lf 1204359)) (node (lf 11342766243) (lf 878307491996762156) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 774706003769131038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497435301) (lf 1112518865231642718) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161240211) (lf 3293511) (lf 14161240211) (lf 14161240211)) (node (lf 105564794618024) (lf 878307492936286266) (lf 105564794618024) (lf 105564794618024)) (node (lf 7315529805) (lf 9371756731943835041836) (lf 7315529805) (lf 7315529805)) (node (lf 139104127590573) (lf 120957285662756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85231410240267290920763402) (lf 3539315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 1026938372113596502) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 9150611983537613340730) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 720654008523685902) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191075032088930599054) (lf 864776899690758172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7084401006900703232156) (lf 7379454319987958022172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 995415378645057692) (lf 12013797408) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9445872513899808129212) (lf 8117504229121800667168) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 1144021519279570988) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044231) (lf 9150359772062875484200) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143297191) (lf 9530310670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371454885892) (lf 3490133) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 954868683447631936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449731143) (lf 963864884700430380) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 107764756545596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477275) (lf 3359103) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 138546787385411) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430150809) (lf 9371972915721065496640) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 6936669407425293664276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4362346525) (lf 774706006654812190) (lf 4362346525) (lf 4362346525)) (node (lf 12953575611) (lf 9371720694350722990108) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 16577511494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 7674728330355460833316) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335879) (lf 3375413) (lf 335879) (lf 335879)) (node (lf 59927477723179) (lf 1116988374428614702) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614661) (lf 9298023796645367906344) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 130851816718356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466967) (lf 1144019866924638272) (lf 466967) (lf 466967)) (node (lf 6510223437) (lf 8412526041208705155118) (lf 6510223437) (lf 6510223437)) (node (lf 2056437) (lf 140750642741316) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638229) (lf 878300893584719896) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 1135033559263707238) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255168603) (lf 9371981927318366765128) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 846758100785922068) (lf 17114816731) (lf 17114816731))) (node (node (lf 105563922071704) (lf 878297596123529256) (lf 105563922071704) (lf 105563922071704)) (node (lf 96718788228421268288241696) (lf 900805693824106524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332689952801) (lf 17181335680) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 882808888037507132) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 783713206178758790) (lf 3375425) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452263) (lf 954870335466537012) (lf 16040452263) (lf 16040452263)) (node (lf 1794253) (lf 9150611973642008690728) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 10737762336) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 1144024265844047944) (lf 2023615) (lf 2023615)) (node (lf 64327135043605) (lf 9297996781644673400884) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 129757136912476) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615247) (lf 1116976279800709144) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 900803494800850968) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 1144052852273938528) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 8191246166121964421146) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274414894044227608580) (lf 1026927928699289640) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545760) (lf 1134992876326617116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264581) (lf 1112510066856788028) (lf 57731139264581) (lf 57731139264581)) (node (lf 3482023) (lf 1153029265337155652) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p34814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb924b4c88305cf24a442142e58e5a1d2c19790cd0e5a1d2c197855106460ca417882ed00ee01d44e982e514ea25743e680e9152e42e44e042e58e5a1d2c197832905ca27dc4b242e58e5a1d2c17382e505c60bb43e689c70f9a0cbc18482ed05d61cb403b905912d2261c32a875506961ee43dd89610d4614b42e486f912a60d3c2f781b907b618e443f8aed928223b24e3c0e9138e01a457f49c78eaa1eec2e48069138d274e03b8075214e03a45768ad913a61f340d385c916dd2bb63e989f695cb2c4c3e98abe94a32a4c3e98a7492db14ac38b896d150215042a28a0194f201a44ae496d804e1c5c00a871304221c54388852b0926120c0128a510a8215142ce80df219a2b94500896c95cb2b940f9897700d22bb2572cae512ee260c4b4857f0cb63f22572c0b31ea615fc86b4ae3930e1f144c14aa1804e00743dc87bb0d761acc29a90c094a3009c38b80150e26084438a87110dbe1cb4295849309062c1458f8b2703e62c6c2ce87d30f8a15fc5618b2b1f920f1432787b90d662c82316c52b065e18b42a388258a7a2b9403489708c5b14ac412832f0c5a25b45828541140301a4571482586460cbc4ae8a810a8201a453c462d8a5618b4394806320b118b619482ef05da14ac03a8aa1104a2b0c553862d043242a452848258a56280482c83290a8220944fb4a058c52188c34c820a904b15042958aa114024164059870f06120bbc3968a050dda190c86586b30fa61f34412875b16dd2a86500832f1541281617682eb00ee0d2c2958a0120b202cc387830905de01d45028825155218b410c8a5321531adc145482585461f340e48ab7020e0d3c41282bf1002219a502c2ed0e5a281282cc32f06520bb4396896512f62bce4b990a70f9a261c3aa8a058d661ee2500c32f06520bb41758077043628043168a05154f0bb41758077154e0d2c3b0875b16561f1c5934aa192f62c842a0806915e528165028961214e1d6c1a54a0585da0bac03b854100d22b9c55087cd06961d8457f4a01865e0ca456189650a8227de0348aba8c5b1c3c151832f0e8e0ca41848483005200541d6834f05d221ac402885f057e0af405981ed03de07cc4b8895912ee150421490a70d3e18b2295c077140a1cb44fc905913d242a43e68711141a1d2c3aa82eb05da0c2419783230f761ee41a5895713c216a435d86b313ca072415189dd14020eb4394821d0a5627dc29e85c913e626f405980e9020e27b61749051103d14ae39480eb05d221c440088c9208214ac4f984330a8e27b282cc9f90e5a01dc013801d06521d2c36f86e50df61c4c38887150e2e27f450489f313c21f141518a0d078a1eec3dc834b0b521aec35989e5140208c43a887290be20c1c072853513ee13ac82c9040a1d308b435b8646a1cf208c4948882a1cb1c443a550e3878a1d54870d0d30f75437e0318986a1bb019c57f4f7d80ee26e44ea8a6b147a2adc08d835d048e3df286dc6f1060d23ce817880311e54366012801d0a6a061c07f50d780d22bea86acb1b166610cc57350d38926122c03b80750052009c00e80150b9a03c40e8819ca15b018c85650d18e5e0f3c3dd87bd0de209fc18350cf92fe01a457b50cd92e6432e0348ae6a19302bc7a750c7833a1732862c0631305430e3aa879904d21e72860c231060d42fe72481411cad42f64008824a177018c4bf50b98b92069a85bc543216b2cdc249848b15aa25143e9872f16ce1d543db87b907a21732859c2ad0e5e1d8437c50b1a16207c40f78a88a16328b40f98a12a15f2b340f88a1ca15b019c4b450ab85560b5216cc2ab05b142a650489e90fa627e2853c97313061f4c4b250a5876a428e123875106770a9419d50a18fa62d9a84fca0500ce2bda84ec1f10479426e717808b1d3942664a088c0a12f1d543dc509580ce2812849c11102c2077a848c0c501a600c4241842ea11f079c118508d91222076488881ca11715b40995089855a0d14373830685a70aac16947a38f461b7c3cf5087855a1d6c1a45085862e0c4462650838dda1892840c2ad068541fe716808f1c7141f61d783e305d2414443f507b8e6208a42fc86428c4f189c370862ca0f30bb417d8242a0ef1c7c31143f987f20fac18350758a66110a839d0670c0e23ee44986610fef1fdc47d5071a0ca419c686c901111f2484447427b84f60ba442d892910dd11162068444928b2dac59b87cd15a921761d783b5077a34323d6c727077a1eb413d8945122e2172837c2250c8d03c607980f10b9a124c018506d80ea020a835c22d0be6190a834ca310ca62762128c07304a1211e4988846a0cf100c25186070072106a832c4a30c0e1a1a831c31d07fd418648888d2a0bf100c251860d007e106a427c7f7109d4176449883d91be20f2424c933109141268248848a0b7149c82cc6db1186415e49c891a912f24c444b5055907224cc404505385d2217c828c94110d5413e3198cb4901f24c4407504d926220a2825c82b209324cc408483b924220ea823c4cf010541162bf87070ef1239647388e4a0870eb4152824706a20cea820c4eb0a4d032e2c081c10bd9030e06180cb006140fe1e58761068d40f626d8086a0770ec40dc83e2a07308b43245037844a190a81ac30b054607d41b182bc99c70eb41d78ce2a067016c223503186160d3c1ee502f8be218e239dc7250e75) (ReplayFast.packedGroup 6 0x2cdc59188670afe13ac40088bf0a0537e6170909e961b2c3c5478025002a26bc07080b70b0e29f2502c027002a2812360c2e1161a1b046f4c543213d2c9e38c86950c462b9637687988d832c341708b370916120c014801d002a2b9456a8945216a1f4c5b386b30eaa111c590854f0d821e6438c842f0d8e119a360c4830052005434a86c1085e119a590c71b162f1b0c3cc4ae5966e074c0e889af15ca16045878b138a92427a586c2e1217614aa57dc53b15ed23c61e888f094a30d3418682a305760afc0f78709146a2d9c1c981de86330b8403b8a51135e2bec18c816d07360e34463cb6715aa1f4c59b431995f60b8452889af06320aac2498483004e005453c81630b3a1c7416b82db063a25143aa88c70f352c167bd83351f212bee29582e114a226bc06690ba910f200c4434a5182760c6424984830b3e2942551ce551c9202347144a5185c20c645878a5115452bce09e8e7094fb01dc53e4a5185c20c645878ae305c2294457b82ab0a56009c00e806312fe0c842a1810d15ca074485b89450e5e0f4435986bb21812b965918b370926122c4e785cd0b663bea551caa315c7160459b4aa7a17e391a551ce8903822cda53ed0bf1e8129e6249848300ee05a40b3839b0b3929461709094904724a44114a01877e0d0a18cc2e10a560c64591853b0a7e433a479c06912fd23c603b807501f642e21ebc31d0e460aac013801511e10c661708b370556124c24580770a460c6417f86e70e5e0d2c2e58b6b128a2abc3e285b116ce37e46f4838f066a380218cc2e1166e1c8c155852b004e00541eb831d06322dac3e28b6711e30e3c16a82d70a2a1e8c463c6950d3a083a18cc72b0a461c8c1e288c712fe03ac47987b90ec22abc18c829514bd0c661528319063a0aac10c83b505d221ac43688050ff6207c43b88f107fe0b5c0d489718146041a479c55512fe2cdc249848b090600a400e86b30d76111c52f88f3071e0e2c1c6837916ce28d44d785a3155e091c0de858507e23e3a479c31d0e460aac16b86c70a32119a478c3b5069a0e3c1c58b67214628d2463c3c5063a148c39182ab091600a400e80d30a92434c16b8af708861ef41c583790d661aec51a8aaf16b6297c12384330caa3f5a1ebc523166e1c8c155848b0052007456a8945216a1f4c35986bb16ce2d6c2238a5f07ae018c4bf80d30a920b5c57b8399070610cc32a8a35155e091c7eb43d7864242ea170c52b07ae1dac17085470a962802170c76b07ae0b84291872d0a56124c245807700ea2a1446387130e960bb4178832914ea29443e68a970d2a1d543cc879b0f762a0486348c78ed62a1453e85230052009424984f30e5a12540138a8911e615344ae80eb118e1d2c17582ed065229d452887cd152e1d5437c87b90d6617ea463c72b0e5a1b7c3888a5115261f1454b83c50f721eec35186b30b522a34820821b0c9e40bc463891711e123ce3b58a890052120c00a842f150a29f439684930aa229e4197865b082a1d2c3888a930b3a15fc7fa476b8e5a1c5c191874a87af009c15980150e5a25c43a5871304221c5438886fb0dca1b7c295830d05460b84395807707ae1dac5538b1316161f140f98b17078a0d2c3dc8aa30d461acc1ad8b0d057a086c32788f310d12a9e29582e10e5a25c43a586fb0e261c4438a802705660054108876b07ae120c249859d005210bc36f830d0a4600945718b530f8a2d5c1e287bb21a6037c4bb8aa7053642c2571c48309261674291872d03e62c84571854d15f61f1457f83c521c12b8e0f9830d0566009400a80df154e260c571857f078a1ee47e4864f12f71acc4bd4aa785461cac07580b305823d4c42f85d9100a2bca3b5c483092616740148015085e0c3415982a30e5600945838b2f167a13ac0f98b2115ce153406f897301660b047a98f551ea2217c3b585ff12310f5e0148483002a10bc18682b305461cac0128aa715ca2c1c5978b3d03e60d9c15e88610ff620845908ae70a9a037c85380eb01663d5408383d7046d2b96553802909060054217830d0fa62b945a981f3160a429c2a68afb1643196c20a8fc4960b0a8c07580b303920b044fb8106954f120c249859d0052005421782b3004a2afc5638acd15b207cc2bf8fc1082a2aec2a680df214e02cc7a949718a560c3415982e10e56148c3968493091601dc03a8025002a0bac17682f106521d1c19789710a8e037c5538abf158e259438780b301d62c1454e8b2115ba2c9c3aa87bb0b521734820819d118206a4402881f020d2c9e55f870f158e124c24180770b3a2b642bf8f6f1e823d6419b823696431cac291849309161e942d883b90b9608dc7b84b0580ee0d2c3ad876115b21f1456e4aa78a460bc417682eb00c62a9a48cc80512321b6a579c8c120812a06249848315012a9e0148025092613cc24a848b090601dc03a8027214e25cc57987cd130e1d5437c87bb0bf6173434a819d0f321e6c540c1630b3d27de316882093a70bbc17687b90dda190a4e3c5f30c892706359864692e30cbc856852a92db2204316c93910c10b963b087ba846f0c34151823b046e414c16042e3900a21ac17442e18e5a25b43a5862d05c60b84191832f06520c2417285470a822c145408ac312e22c6c38780b3154e07241a782bf104b21843fd888107b50b96396896d0e9618b4197852b104a)) (q (ReplayFast.packedGroup 6 0xc7416b43199bce0c62421c493090601dc42181670b46421c5028af71bd2379c7008f3d15f60a6c4c84f3d85362562700c29b142537a603b8167150a25cc4d38aa9015e0d647274af780ee421c0b3807505560b5c17682f1063a06746f38973134e2aa456389c903760d4c57b4de78f921f5456e8a1d161f1d5434e879a940b01dc241849302ce168c8438075004e005412c8a0505560b6c16b820f05da0bc418e819d161e1f243ea8add16d71d545b3c6950f352c3e03b8973134e2aa456389c906d206ec57bc11b1ef1281612c80770906124c0b385a3210e009c00a820b140a27e45428973134e07bc58990c8940b09640138015041601dc84381670f921f5457b8a05161e29d44b28afb133d28163aa8781152e2c4c5024b0f80ee421c0b3879b161e07bc73e85e916261b2c7dd4b1386de0d5c4cd4b0f952e1b0c39783c50f712bde03b816712ae26344f081bd06de02bc7a348439276166c3c287971086255c4fc898d0faa06f44f4838f15ee2782421c34d0e4a0c6c4218ad9161e2a144b98a29134e0a8c38180af07260afc563886103761fec7a28f491e9a2494336874100d241c2587c31b0f921f544108393132225645098afb837a2bde0578e4890430d3403b807514ea287456e8965133e0a8c3818387015e06f454e82bf1e7a218408d87fb138620841e8819d01ca041a56cc38f0732294650e87d51451210e18d834d092a00a4013825914a20aac1c7838315b225cc5548ac7134e1f2c0dd83ad168a0f6c39788830df21ff44218af705b20bb43dc86b30c4e17ea57bc31b004e00540f6820f0be62ccc329821b04792b661558259004e00543e487d515ba259454e899f0e5e06f437c8ad905b2083c2f98ad10ca63a3256cc72f00ee01d417682f10f72067435d89c3148a2a9e08d82471eed294612c834d004e00541058aa70faa281453a837d14a12a9e54288010cb2189c5974a518f9228144ae8a71132e2a5c0de872f078a1ee435d8a411473091c73f4a0583de200432c8627135625dc0de80af1e8524ee1a684930906168c295839105c223cc1c688c691e727e43e78a08918f207c15d8800903f2a143e78a9290030c6c39282a30e0607bc360c741057a18b4492452b86322cf43e88ac686331f3c3ea8ad885c328a43e78a388577194c32c82bb0f9e2cbc5028b3285772d4c5028b5e846b01dc01380150a560b8418c8a8f05460c34360857b046a0aec4008b37103e14542cd851102ce2d9c1a687090fa62b541c8837b146a082c55781ef0ea20af443187fd12761dec33f86810c4e2d3a40fcb3712fe2a3c249848300ee009c0128015161e037c2ce80b302ce0e541ce8ad5146a082c0e481ef1e85200629582e106322a3c36082350576124c24180771002207c435c1670a2a167240fc6c1100221ac1708319151e2d9c29582350576124c2418027002a207c51a820b03de2cdc2ce87c50fa6144c29f854916d62b5457b83c5154e434c7c585e11f95207e11a8391103d21ae24984830a22167240fc2e1118e200629582e106322a3c360823505760c34151807700ea166c59b8b0f0e1e20041a6839507120e7456a8945155e28d41d681ef057a21843fd888107b606e44e780f307a20672400c2e106322a3c03b9087155e20041a7835715aa0a6c51a480185c201dc11a852b06322a3c36082bb02ce028c2cd8b0f0e1e15ec18682a3057e219c40088bf0a0613ac6f48b2285770c3415180770352058c59b90bb039a074c4e78ad50fa60ec45b3859b210e2c3c557870f069e0f6c44087fb10c20af40f681ef03e628d45a7869f04d908d6360852b05c20c64547830d0926120c4d78e0111e606a42cf85a30a22144c589897f015e08d452888610ff6208408380eb00d22bec5914235951e02bc18682a300ee421c55783591ebe379c7ab8f3f154e0cdc57b853b164603ac083881f104220143fd886b10c20ba411a82ba96271b0424184930b3e0b845894e01804a005428a80e091e70b844d7807700ea23cc59b81bd035e070c4bf89cf15aa03cc586c3c30339068e24984830b3d067e0cf82fd034523ce17089af0d820c6454788f31c912a9e32a865b16b62d3c502c5f3140923ce2458029003a02dc0578b0f12fe144429f854908862bdc7428e8d089a3a0a360c2e100ee1b044798169135e29f459b8aa715e73a24571c1451cc52a9e03b85e715e529f603b8aa691e729f4170852b15c62bdc479852b05c20c643608a7d15c62bdc5868a8f0926122c03b8075004a00544d780d90a7e042c59b8b231ea637e470085cb16d6421c0cf85b1155e273c1ac81af1f293d4e29f90b5128a1d545904e0196462cdc5478493091601dc03a8027002a0e4c51a820b03de37e42e58b6b033e16c44e781af1f1137e639790e2961b009400a8b6711e6036429f8113166e1f143e98b6b15aa1cbc1e283ff21a61eec14d8761074d23ce06788f295c729f429582e10a9242ea53ec6c10a560b8418c8df9151e0c34587870f14fa028c1518077004a0054070816b069a0afc42f880510ae2c345b3839515aa0e7451a8389155e0eb406f8543216a1a8c4a28e0116b6086c35d8a5f048e09e253ec07702d226bc05b8ae314f9380603b8025002a037c070854302d60e5485a86b312892c365478b0f0e1e0a8c03b8025002a2c340b4816b0146037c1a68543057e) (ReplayFast.packedGroup 6 0x1ee40de8237046a1cd40138025002a1acc4c385530e360f5c3ce879912ba0e4c34a80d913222564834820b142642c40578f54930f1e7c1e2872f0eaa1ee435981bd046e08d447889ad1642261a4d6c3c50e5e0aac18e8aa0930f01dc0138025002a037c4c387a302da1a7434a8a25132241a41058a13216202dc7aa498780ee25741be8393144a264450b89bf1426208605b858102363d023cfc2350faa1f240de82370e6a009400a852b143a27a456e869d06361d543cf8799073a2b6438d80d90aa6208447881d8837b08d40de8af7130e266e56e87d51689261e11a81bd0a5608dc39a87550bde27e44b98ac71336197432c898715ce2cbc2a98423164d266e18d872510862a1438e879d0f320d341c1839b0d2a2aa44d38b2f075a06ec37f83db0e82255e44188e99252249a421c363100117be11a852b0eaa096403b87d513d217bc53a863910020d341ab9087153918e639786530cb22b4456686118d6617cc32182fb0f7117be18d87550e5e1c94249848b05561c743cc867f0d2a42bc56686590dfe1d0449287fb11d218442f785f10df22b4435987b90f6e0f4429685cc837b08dc11a88430c72266c3e78957071a0de40de89b292af260c14a8a65078a1cbc479831b10860d3440f895705461c0c0f7880113660af4329837b10be2d7c55988050d66091c1da88750f721d3419d499b846a18e44c188f3046e210c1a687351336207c400865d0cb2261c5738b2f0aa61c7c21188c693370e341bc81bd134d261e397865d0ca619645738b33165e1acc2f9843b0c81260e4c18b450f862cf24c1c7cf0f922dba0decde70f9e260c55981bd052a29944bdc24707e239fa4b0c027003a1acc35d823092af04ec4798843069a09640138025002a082c06c881f074e25ec4b083bf0e5e1d843dc4639846a08dc421834d04b2009c0128015072a0e3c1be820b01b2255c4bd872f078a1d5431c87b913362584538497b802a009406c88ef130e1f244b9897b1509261e4c38a9712f702bc0f78e4a91df269c3e489b88c73005401280d90e5e0f143aa87b90c7220044b086530d6626b231cc6a306361c9435986bb151a2904329821b048e0ed413c885710b620143fe892311de1d04369863892c307bc40086531c9602bc4bd4957802a009411a823710860e541c780d906fa255c4fc898d13c21f240578a0d14fa0f143aa83ef13b9210e12c8077004e00545008de70f9e1f244b08a0913ca28343d1875510861a543ce816d041e27f438e898d13c20d740fa8e9692c3379c3e787c9140225845598ab7078a29e24b0cde70f9e1f244b08a31078a431453cc72f04b2009c00a87a30eaa1a543ce87b9041e1c7435990b11d46194c32c8b4a94630964013801513722dbc1ae87a30d2a083c5ab8a1183e23a5a4b0d0df00ee05b48628843804a00543aa879d0e361c7406f4237846a1cd42498483004a0054421859f0b3a154c11b816502c2037c38e8a1114620c741ff83c51bce1f244b04a3184b2009c00a8af714621f544f4896515ba1d54478879b13861a540d9820f215e39f2518caf704b2009c00a89f912e62b1c5a2875511e21e6c4e486950362083c59781f11cf9284624184930b3a1c745088af714a228a45878b4494230c741ff83c51bce0ede3e4829b147908de11a87351086154c3998483092616742cf872500ee08dc4ae8167210e29e40e78de70f920a6c4ec8959142e28f44df831b054a1d541e287b901d20edc35186b30d7628c4508821b00f609ea53ccaf714a22d1447881dc94a3009c00a87d50632287438e87190f220844136495d872a0e745284237846a1cd442185530906124c2ce859f00ee009c00a825912ba059c53c834d072a0e241058af7046e1f5453a8abf13d2259456e81ef016623c47a189978366270a11bc7350aa61c944fc8b0712e62d145548a85158e1c04478880101660eb44e480e9046d25764ae87c91bcd257624184930b3a2a046f387d512ba1d544b0d0df1419257603b908704b2009c00a8de90f22257434a820f132e0b6e15582da92bb01dc8438259004e0054502820b12ba018c4f289e113e60d5c34a80b31c0227f24aec95712ba25841ab88010d2a19644bb4de980ee421c3cd871d0e323cfc4ab895d12c237a44bb4f3f84b2009c00a820b00c627944f089f313fa0d5c0598e0183ea3d3a6f4c6591bcb0d5c400499784b2009c00a820b157e27a44b28a9d14ea42bc05983571e9d210e11a85070a2a14442898843132e2dae0b18b1387e2077a57bc7c90f962b1a4eec027003a255c4f289e1141a263439787bb015e1ee486c86b30d7608c44ee8307048e37924cbc027002a2bdc12c8de9140a082c5008e010f9e1f245898a0913c228344cb87550f363a5c34a81f513f92c4e12c8027002a082c5898b6b132e3a5a589ca93118d280603b82ad1401265e03b859b210e2c4c79f8996952701dc5498b6f06ae0f148408ab29e7f0d745384b6b84b207bc8588b6b152d3cf63aa879a9c0309640138015041627e44b98aa9150a07bc1ab8f4f118e02bc2cd89a69bd314ac2cd81d91bd22b1c3e58b450e5e1d541e8879b0d861ee26f4c077210e096401380150f921f5456e89e9153a267c3aa835d0f361a5410790af159a19647de4af795ee379e4b9806313f12bee422891712552bde18c829b1e7a018c4ec4a058556))) (q (q (ReplayFast.packedGroup 6 0xf5c529463b802a009c1098a9d14ea29145668a1d048e07d41ab8fb28c7300540138213155e2a3c52f8ad5169e28d41ebc247069e07d47d943b78e322d9a18cc169053a0b864108944846f1cb4196874a846b1cb43a541bd950a1f5453a416980ee08d439281bd02d20b8411b87d50c720edc41089e90eaa0c6c1eb9087153a184453a87030e8224943fd88610ffe267c31d83590e36200418c47ff8e061f5403b9087153a0a944f4831b02ce05ac0518a5103de0b0231dcabf14ea124c2418025002a267c2cf80e106b2160405b8f5c8c23124c24182ab0e3a0c8416b879d019a17be069859e87af05a411a83b710421d5439782370faa27a431c82e1037a124c24584830052009c00e801507ae29d4155871d06420e6c56c83990bde167c28385150a7e152437c82d91586110c55d820f0be62b442198ee687af0d3418d87250926120c38188010e822574492899f0ff6218415f8a090b3e152450b43b78c7208d411b87c905c205a43b481bd0926120c03b863b141a18444ee83d7071e0334843859f156e28c41db46118f9228343088a97069a0e4c50946d3937e230231cc235046e1f543e482e102d206f4249848b00ee01d431c863b141a1974329865915fe2d8c5ab85430e6217cc38c86950b962cac311819f08c2275487485b314d606dc03d8f208c770c9c1e2863b072a0ffa31dc3270926120c3978df9078a1d5429f88f10f722a342cf8b168c2301dc84386108c7320844f487550c7118463e48027002a0c9c1ff83c50782283454b8ab7076e29ac14d835703de091c1058fb2846f05a411a8027002a27e430882370da6194c32c8b33165e17cc38c86950c4a0a6c1054237846a06f40b482e113f2184431d83270926120c013801505561c744ee83d7071e033416a859f046e276410746d393f22a143698a0105362aa46f28a288da70d341c98801145118ee1938df9078a150c1ff8ae7069a0e4c1c7865d145220045424611846a27e418d8169037a1c944108ac70e5e1d5447986110c761d04493892b0ffa1ffc4418845047a1b4c542884303e628a4597828f0d3a1c64529879b069a0e744d381bf075e0f6a369c1ed0926120c155871d0642260c16a80cd01a62b642cf81f10f321a54597463b86361c9436986fb0dfe1c043818b2f160e2a1434a853f0a920aac19080d313061e640f68507047a1be442085f3100a2ccc86a88ed0c750b860b481bd046a0b8441088ef13f22b1c46388ba92770ba4828884091771d5445d86118e5e194c32c8b330c222cba45dc8f30636044408a87250e822494493892b00ce1fec3fe87ff15ce22ec44188450a92150c11e8b07163607b4275893b1306258454249838e3a0b624b0c84303e628a45978719218524ee0f68b07035201dc2bd8a810a060b4c8438a8515520adc1d683da918f23bc11a89f9037a1c045838549118d23ce03a82170436086459989ad14a523be0b4823505c220840de87d513d223bc2a18a1691df1d544f486390e5e043408a88ef07a21ee44b08dd1060d23be5618493091601d44e185cd0b664344522807b1e6d208657b899a85c30fc4170481f8a86139a170c1bd03a2074c08a8169046a124c24182e111de37e41e287550a7e2a342cf879c85c306f40e981690222277411a84930906207c6fc82e10b3e152441089f90f922832410c821118f019c57348218f924372170c7a310420b8450648218f920b844fc481f940206f40e881d302d204444ee8493090614fc2cf881f00ee27e44f989e1137a20844f2481f82d2120c0de81d3092614fc2cf87a302222774170423784b20edc11b42e180ee009c00a86950d3a08448588e971c960aee0a1814f1ce105a60de82350926122c29588f313060c9c39787a5078a24ec0b489b314fa231c56e81d1151a2acc18382ab0de2207c15d87bb0b9a150c1f8829b05c228841ba8a92956708d44c181bd0a560f1456e81d1052a1cbc249848b004e00745594add837a24ec11a81691366231c2958983078a256414a872f064e124c245807700ea009c00e83ff033a0a6c1d382ab060e2ace11889610f7a1ee42e686ed0a661902463c10d0216231a53ec3c50e5e0c9c53e810d1542434c3dd87bd0de225841834aa1890600a400a853f0a8610a253ec3c512b20a543978327090600a4013801d002a0ffc14d83a70556231c069810b212210a41838461046225842f986409367269c3e789b2918f282453e4169927608d42958983078a1cbc0de832711e6120c03b80750052009c00a81d302d605a41a6838d0722033c08582e10416067454688c7085e10a42a190d30f761ef437686c30c492a36397849309161b7c37287bb1542173249dc2350a56260c1e281bd064e124c24185a30b3a144428981d312760ffa510c80100ce2882434c3cb12b1200e4018868857f0a8c15f4a798e5e1d543db4a718f361bb43114a65924a290649c88ba947b3bbc512c08b1c75285e0338aba941301dc57980771411284e4008a3c941304f40a58e7093bb0aac1c7831d0e3a0b5a4ecc6950f4526fe4a089229373439c08349ad8d660f3c1454991922e21124acc077055a1d841a5479f9cfe3acc0a08e66837b06f46f3423793062d144c88af6837b06f411b82350f9e1e7c4d68959076d26b650489d913230e4c4c3c69d0f45256611a87cf218a1e7c1e2872f0eaa) (ReplayFast.packedGroup 6 0x1dbc7f149a780ee269a568c2ad207d2b1e5658ae10f922b5a469c8d312222242561c5670b3d2a065408132957f3bec0a38e728ebf1d7c3dd4abb8eee1a2255bc4a708ca139a559cc8b18f21f246464aa99ee613f47fd4347855a0f241a34aa7954e04fc0a68e70954f3a240a38e62953b071c5be87c916f52a5e2f3859095270ab41a34345855a0d12547c2b301bd2a160098a849237246c36d4a8d8042083a542c02104152a0600f808094fb04fc7374a758046125a535c58d14a7233c4584a31895a28c240cc933103128c6205859d0a3a1434518481b9242206a528c8e911c520a64148931111529162b385a29463125c514c67b0cf21be2042c075010928861088a1d858e0c1a50bca13200e130c8014a13897212dc8064a0d820600d404980b89367159c4d98f3d0ba128260b0859e93f300b424b49f38f6a17424f4c599092d27963ad834493c3125c4ecc4110df10dde19a837693ab316c1a78c50939f04540ee49c98bb216424e1c51f01b5218619a8eae88e3211c47e446f88e211bc43049c189ea164a4dfc5110b3d233e49988ce937b159c2e849b38ace25ca4d6c077012e422a4d3c0970ae604ca2eac7330e5e17524cfc7330e5e172a4cdc6071e1d265e17b86f50c8525fe397874913a523ee01c860b047623ec20d482f922220ba4b9c7af0ba11e263bf87890df125963a4855492c304444aec51901b52566132829e92a7044428c80970086036a4a2c8ff11a924fe15882af0061249e02184ad0a3e10a2482c18503120c1a47fc8df1209174e022842c8b9f174c24385ce8d73122424885cc8d631ae4358849685cb1cbc1e582e48f771cbc3dd48f38556033419082d691e301dc1a1c2ad068521d608881de8a5721d429590a1166d23be17882ed034d22b6456847891db216c458434387920d0a405c9211015231e49988fe8ff725b415f46c18ff62b1c36089728ff7231c3fd8964918f07244cb48c5892601dc24580750ba2172c29a8b0c867b0a9419e48c180ee01d417882ed033922ee43f888d928224fa43ac52b15a9218e2b0817b02411d2e3a582e090c3024c090485b92662232422c89711f92106075907c903f235c49888ae81e306a403b8029004e005400e848b00ea207c0cf85c907a2067407881c5039625ca40fc1b503962722402c92910c5200605982be8fff250443a47fb8372254a360c1b10392272231dc0770706421a112c2250c89184601280150222036a18cc3ff05fa045a16ac0ef09d614a20dec72d21c906ce0b4829d0c2205a431c82d500ea0b8411088690c760c641e887fb100206cc351816905aa184403a863905c20884434863b06320bec1e887fb108a0bf4176834d0c720b84434863b054a25740de87190eaa1a543cc8165073a1b0403a8221022e20120d9c16905aa184403a863905c20884434863b06320bec1e887fb108a1b041528755069a124c245848314f2173414c839f12ba06f438c86950d9e1e642cd8165103e21044b28ac7148a270c0d987fe908b1cbc249848b0d66270453c87fd8a6617323fdc39b15b21fec0ed80770ffa2b1c52289c3048e06bc08d8f768ffb01dc3ea89c914a606b4553431982d218e417087550e5e184416a84950926120c01480270f721acc3fe86c10e3a0e6c4228319162d1b0631c82e110d218ec152875510020d340b1895d0d8206f23fec1690c720b8439787550f761ee4249848b0ffa173429685350532216a422c7550e5e0aac38e88450df21a542fd485b82d218e417086b30d4621a431d82a500ea08843aa861105aa0d3424a8493090600a401386c3108a0e7c402895d06562a840de8b2702ca045a422c7550e5e0aac38e839b0df21e642fd859f0a2208143134805854a0d341cf895d037a1c643cc859b02ca21045688a45043a2012420c0750faa2a1458389731392294c05981b100f63c62402c2a50e4a29d4522896513860c4403d83b501d209ea0dec8050faa2b3453a81bd15a120165428b2f166606f638181f50c9606f23fec1690c720b843aa872f0f721acc245807700ea00a400e88f1033a111c07985550aa61c6c36186c70f32144423347fb934e1f544cf461182d218e416a834d00ee01d459b861105c22b543aa822114be1ff4434863b100a273c1e8819d01e625fc0e487fb108120160b48639166e184456a81b90ffa01d4170822114be2014420c2991469208628386f8900b01d43ffc24700f63c7a3fec1690c7201d430882e10442297c3aa82d5069a06a43ff839b07320e0c51a863b03b61fee1238ad5075e0b8439788f107a242d459187bb0d461acc39585a916b6087413c885710b2216c40287fb0ffa21fc43b88c507b6410c16f86d70a4d1ffe0b486390c2201d4170822114be0b5454787ff03b60f444ac880185320e7a3ffcad5061606a41d782e10eaa0d340b1839d071228d431d83db10fe220440287fb10ea218482186d1206a2d3c360c7190d2a1e62308c29d02d106f60de83d78e4a0c4436043198926120c283859e84430f3c35d822105150b561eb876b02d20f5c155831f0e3a0b5410282d7090600a400a83190eaa18443ce879b0a2a10bc2ab85530d861b2c53c853308cd18ee5578a9d0faa2aa21ebc16907ae18e6396832d21c90f5e03b908702d2009c00a83190eaa0a741498299076e084c31c863b0faa2aa45428b2f1452)) (q (ReplayFast.packedGroup 6 0x230a865c3cb0ec20d12864c4af0a3210a2863c0210421042e089810b060d25ce0ad8972a18b017418350c38a5a13ca860c6690d0d0cde2ec858a841b0cdc19c820ca17f145406e4a1389b6284a85dc6770cea1be285cc0d901b61c8c85550b78e420b6a85ac6c90f393ece33881e31f6542c633888a2a15f228c46c50ad881612bc24b503f897e40fa854c04101b52576021895c966712bc59950a78056083a599c61f15b1038e59982d681bb038c00b80dca14304540ef46938962187430b90a0884712bc30a861b08462c342d28693092d2b763c88781161a2b7437c50a382fe3eea850cb0d0b46167c3c08820a13f0f1c473496180862582845c4a1211513be2158429092e185430d84ef0ae21be284bc4d520d9425627e80baa123182c20d508b89fa1062842c0450c3e10ba83ac3cb0ec21efa839c5f30c8541c64828081010a01541408306a0df020402a8306a0d7146421740a7814e01aa834c82f08f1419e26c85d0a0b3158445688330241415e33b867520a3142428b86f8a097156c2c65049886a411c20c503f8c16113481f5047912e222a820c60b08b6106a81fc41b0c66222c44b8436a07b12bc30d86a10e3610ba81cc71b0f39201e44b8806a00f401c81950378f5e172a81ac8ff0fe940ce0498145024103e607a80f9006140c60498120a05f239c2d150178ed21a2a806c07d20920942803c8291eb93fee0f182509feb222c2ae886e9fc7029c0fb4fdda09601f27ebc53308813f2e33681e30ff222b27e4cfc504a115f6252857c9f8b21444564fbd87fa07727ddc15315013ece13a82509f2b21dc4404f91890e1d94042828106893e3e2ad88ac9f13079c0184f7b8aba048a7bcc76f0b253dde021842e9ee7054c4b94f5f8c32188437c49318ae624c27aec4fd083d3d6638985f30c4915f646388a30afa1a227abc9130d513d4e826855d1ea604827aad04d0aba04947a9c00d10dd3d3e2ae8f4d812604927a3c633086d3d1621b8f438d522a76489889e9503025c0994a17895a010c28f842e94270a1483649f38212043c18349e589a6110a4e9c28509b602124e7c3fd03b526ce26a8059010d25ce04b80da9297135402c808092930c1c4a0c3f7139d24e626b89b28e971f043a5493783962a7247dc45b11f50f5e38183d69267116c839493189ae25ca494c4d713e50b5639582d490c701c443149218e5e274a48fc4d120e9093e039824e84ab01cc12a491d8e5240ba20cc4030831095e039825684a701cc129441d8806107220fc403083d105e20184168837100c20d45278e56149a48dc72b20811cfe392873e8e871c943a1473d8e4a1cf23a0c7250e8114a639585288f571c9c3d547a98e4e1ea2093c071024d047e038811e824b01c4092412380e2048a21bc405086d04860388120857b0a8c15e42c185460b0203ec06f00f910d62028434922f0eb481848e7855a2792444c889142d22f626c8a80911312d450948279112209a3f8c9290fe121f649488bc8ff321f43fc485190fa214241fc87d107d20ce43e8832902f21f440b48a39266228a008c933002120e649988389193239c46448bf91ce22fa475c91711d5215648b8854922324e448d4909927224da43bc93910ed20d649c883490af250442b48df91be252a47cc91112911fce49087f291af248447c489b9242226a437c93110dd1fbe49887ee915724c448448a99262235a36dc91f0db5229e48e86da88f322a423c48a5914e11e2451c8a508f121c6455847890df228c23c42e990e20ba23f8c86f05d100463f880108ff31fe400847f58fea00423f9c7f300211fbe3f780109e8301dc03a819e9e7f100c22d860700722c862518b20844b1cc41124f378e5e425a2e9c40b0ba5271e39889c69e4301dc8454f1f8636421278cc73120d53806398906e826b01dc09a413180ee04c209bc077026d04e603b81389bff116c8334447881a111a220c40d088101fe03a807e9bfb01d481e408780ea021a6fcc40d20651ede39787b686970ab41a54349855a0d223dfc72f0f7d1ee639787b8826701dc09944f3881e13ca214c40b08511ef639787bc81430ac405042d785560b5a322c7310c8937a639890388c931cc432446418e6219026f3c70d2069379639890368c871cc432146478e62191a221c40d088517ee20885fa884f102c213442f881610ba216c40b085910ae205842a83d70abc0f5408180ea0202628c075208d14e6399853896df102c5b7408389b6020a4cbc6eb132d249e205892696fb1f9431c41b38f8206ca0b4c7c102d12dee35585c1121e236e48888da96df0114256851d0c4210ba586c56b16192d9e2068461124d26fe25689be96c711ec243859e96bf09f48474b5b80ea05fc84581db003e026c1f483f700fe2d2e13e83069227237c4894b45895a102c288842e967b1e9c3554b3784de1aa2599c041041d2cae33486aa964718cc32f4b2188362c6e686868690db181c764480d90fa2032143c08b1d85085620584ad0a220114214420d85d21b6c82b886c8033085400c820c810701d402b828701052c5e38c87a0961f063c1834b0d8ad21be250bca17097a12fc80b4a7d94fa3a1a439c2e9111221ca415c93310552c1e20584a708512a0603a8573032a2a0257bce8115e739a40a08ec495cf37f46ff830695bb103c24b4ad9881601142154ad59fba) (q (ReplayFast.packedGroup 6 0x37406d82ab2239463e29c843b0aad463633484b910dd170e0b885230b85462e02c891ea313216c84551878aba16428c2c55b096e228a883c073220d169e02984368b43168423f85a6a3071d6c1a35181899e139a8bfc7a70b8145f61958242a2f7055c790517980a610d28bbc5730306173205fcf4f017e0d6c2c950338aba40ca8bac8d30b2545ce1fa81dea2e30cd4456885104a545be20c88d30b1945b624d8418a2d70b1406c51698cda09528b3c04d086945963b5820aa2c71adc8b0c22d0c85457e2b98134844f00c449f8227060d25a64b483e28eb31d5c3ac8496a193010c23090c8a2bb1a5c8adc4210c4545661de87a8923b192c48e5157802600841094289851245560c48084a2a7102c2568496a2a31c0c3a0433d8ea60cf28a7c7070b0e1de279ad01501163cd284bc059212d45363a787a890031c1c18a83671001452e3ee83cf0d763cda8a4c3b307bd451e1d883de8d631ac43dc5145873623ca6aac71d11e531a60598106868f04a41a34c659aaa31a4633864b18c935566aa86590ca6354a6aacd5b0c9e355240fc4b709c6207c2de51438fa20c5c39f895707bd27262ad89c8a283159c26b8496a27f2c343c0859c8ccb011433240a9880a02a289ec5d709c544ee33091398fee227a89bc5e309c544d63b4859ca26723f4344513189121ae635c85cb07a21ee20f2c1e5043a094287cd0f9150144be1e488e6a25b062c0ee4b5b82ae2d6a894c1570ada167a892c4910b3d448e28385132175448608a810d060d40de26b9036a19b11e4830858aa0cf054c0c18a809b63055c6d8505989b2062c0404fe784de02126d8c18303b520fe1fe81de8a3b19dc33a851d0a1a1be2274c1e30021137e43788ae884b024c2ae8fca850f097424f866d0c121a1c1068105907e241a054cb0f0cd2443a053c7af0b9d00ce23384491d8604140098033008601142128e4f1d563a5c6d681e31d9208ec0398ec1009a1014054808b1c66284c05340a983c63b2411d80731d820134202825d1d961b0c7668b0f1fce2264450849d00222034762809300d639a426f80a50152055c5f441059d92119c0828519085e17f414384491d863aac76580730c3e3a5c0f184e91b5b023c74044e9847600dc760804d080a14640888a8f11322c3c2744a8f907200440fd8091151d0416892810491ef1e2c2ce47378c3e4332332c61f168904160828ec889d31b0c76640a79d9a2c3c44c88a11072004440680a703ed08360f181f8820b0a1c23384491d02393c7558ecb1d82013401a80731d8612d42028db11b5a36bc6d98fe708d612747628b450a2217f430d86150c3e2c3474b89bf0b3a078c11d813b02ae1e2c3c08e691d9e43cc04984e900221fcc404889911ee20b40358435086e1994092810501d618c431b873704193f9e760804d00e612d40458e330d863b343388fe7161e138c7f2c89b11653ca65098057224d0a1e23384491d860a1c28c842f0bfa023c28c8ec9093e3ca47408ec11d56101425a80730cda013434388fd11fe225c43788b7161e10d42718ecd011616ac719912b1d8d3ca624f82591b663a046d78ec11d56044420284b5009a01cc336825d1d2e022c719912100ae007c89380db1d9a05840a98b0f1d8a39a444c857d8aba228a143cec9224a448c7618eab00e619b489482871c9e3b0c7948049093e3a047198ec100ae101482c84e3116222bc46388970d0e2c3c2fe8ecd168a274c2be8fe4a0b310146d78db31fce3b344e989051fca0fdc08a813b03bd3f9e2028633161e226444f88a31226419c3534fe582e2062c0bf8ec71cd23e4e04990589e5312d425b84b91f263f9c7948fe52257062c4e95129893e3aac336807300920964045825d1b663a046d78e331d823a5c02b8405096a449c7668633161e226444f889b1146244c35390671166138a833c7a50ab216b4763818b20cd449e4e98285120a0fdc120829ea24b023c7615123a2463b0a2becec11d8a10142be51239d92022c7559121893e01cc3368e331d82284c20284b5009a3b3458786331132227c44b90b1122622bc35486a709c609bc2d6906d09b23b1a590c4031641447e2b981a4a1bb437424b49a7832a269a884c7212211447604a83069eaf3d5c438511ba0d20492549c75b1525446682e81f884f70ed413d50b1897e42c288bd047083544565a5819983320202889c5710ade43ca888c66d10dd443e44d88a4a21b14dc221510b8ed6154a884c2072155441e33688a2a1db146487651058cda0942825c4a109fa422c469904aa2070c4439e4b218c0e2c82880c5330c86111a87fc4a3083143f645488cca1f7168c2cf871b0eae1be2869c09321a50f2e3b083cb0f7143e61e48136a11700f4845500d84ea403287bc05d0c86110287ac5770aea43ce30a861b0df143c68308478902b244c40a50ef8a2243b6230842893c31e0485d89e0a1d71c6431250e98cda4192873c4c310dd2d2e0408b4b20d9439619082d6a1c70f1c1a250e18332066c1834b4b879a2d2a825c5db2095437e0ad8097026d437609b8763068943662b3859ca1af080401850d585da0682869c17521a3158409050cf80aa015c1834f47808a11fc2bb85751ebe10ba587c4bf1e8d229e0c98b0e8acb025c54085a5026e064c47345638ac6159428188bf114d433613380188a4f13ac29385031482) (ReplayFast.packedGroup 6 0xa74566406d83662d4c4348a0116ae1f1c566404f80da09c4516804f04ca3b3a036c271145a013c13280772492080c4fe806d155a48b490e9081069223c45a98acd05da0eac36f89cd06da0c4c16b89ab014603344bb80e9036226e2036cebd066a01b2027cebd04e228b403b804f069a0ae456692471512208c55683351cf5208e03b921e857309c414d8a2c809f09c4516804f05362b32027c04f075a0ecc928404f84e228b40278a89057226ac1cb8ece857301b40278a891d7a09c451682b91106220441189091d9e0e641bf8b53155a0ce408d89cd229e2c2c39188c122862d3c191854b0a7a0b644bb8b1f01460c5492a48c1835206ec4609252857306fc1f0406d80ee39ea027c0771cf60c2c1ee88811212220c474880505463af41388a2d129e01b403a8ecf1c8a37847548269009e3c5415c89ab070a0e745568b5306721c243bc82bf094a024c01d9034857304ec15c82bf239602dc0578b4f1616152c4bb42b98566005401287030e1e0ae45a78b0b1cc2495e2a580d8a4ab03ac0835249804e00545448211248e0a5c56642719d7a096424a848300ee09c4350924914b2091c556863b210e1d6c1a58a89069a0df417683ab159a06f41858b4f07ba48be381922ea493492414989fd1d5208ec788524984b2125424182710d42009c00a8213041e18ec556824705262962138d2491d523c54013801504b2084c155820f00ee01d412f8ecf1bc6391473d823f05961dac7308b4f04e22d4c31d839b155a26ac123811b028a04f452c89cd1e063a4c1e6912116d509c612f8293053a2964566808904e2450a924c25d1e29491e1a79246a47f28b491f9248a4a7467c4bb5251955a21a45ab524f8e060af2926c31d24971c748555249804e00541098e7ca48f0d9c556922d16a549165448a2d048e0d5c7555243819a059a920c06312ed48fe73f923d84ba3a3a91dc08b1c6540d633681e3206a1a1a91cc7032395453645d914ca46f3af478a825d1d5148d63e3874f0f5548ce03189fca4630f1c1a5496d87b625b415e522f92ae472a916c077070e421a212c03b0849093e423904d04a6093c23b800b0249450e37e9142a4571e3c2d149c3802a00944e1522986020a2a913c7530f551fc618f8721040a0b62028c7530b6a1eaa027c04f00a21fc27a0c3c307fd26e64dc83e28d8306a47a086c092d30c4c4b4823ca44b0c8c16b522386461c5c855522183c607da90fd08106920bb436f90aa940b1c8c06a8a04a43b0de450048a5911e22923d8c7b1031a174290dc81711c148663ca86f8a42f01640185215891e1afa8c5c40d2315484e3388f42a423135402c894b088605c429185bea41f0c8416946ad80b222dc356891308ee1a9a7ebc4d11fad471e29991c6a30b12748c2520d80a62c3a7aac071066a19c47aa4a5394a61642905c285212d137e26f84e2a4130a04890520784b20a7a902c4c30f4e156c5bd4a8d80262a32901c02120f61112900c4bf086d3d0e25f8f43086d47fe4288914a3f317cc3204807900e01aa23ac10103b911ce239800d08ea47e419a91fd906247ee4278254a3f30cd40a3812482fb026c0be8132a3ef0b2c10551f582b2269a8e4c671239147ce30e86170df147c639a876b0cc6197c11985fd00312dee040906d02e209bc5bd46ad89aa22dc4578913115217042de81710a46021c223826f0c5e1ab28f7c4b90936422c4769136a3db18f422249f980ee15dc1a089f895b3129c56c51eb841e00640f482cd0df147a6038866d04be0cd423c8871105e213c092800b22d1479e2ae814102413f9e0b88fe6a2db00e422c916ca3cb12c424886910b49475626491d4886f013421b51e39bfe181c8ef51e1a24207728efc89311fe1a0a8eed0531001476e0bf894aa3b31bcc37091d9094e14828ecc6f30dc217cc2158520a3af11fc27351d588c6139a8e9c18b129547462068461123d473e2b388f7896223da13dc27b04a931a61878c68a39b03bc48d45058afe1c1c28251cb86221cfa862c05b218947263d386a6a38f159c26885caa383118c8e051c5847a470e57d8740a38314cc2a751bf89d6140a8dec05909aa110a8ddc32707fd27e64fc8136a18f004c86351b98996139a18cc327063146de256842ea36b010406f91b38056084279dc4c122f13cbe04988629e4f12b42134f258e021cfa791c3d10f79326664c8f231e4a181c7934c999932182c3068f3a99333cbc3048f2c992f3d7c5d9c045085d0dbe1b4836f06ba33f25d7cc9706b22ebc1a78bb286b3325c1a9835919313286251849b1de9325e5d88c9706ca32828d5c2ad055646aa653c163074932768d98cad193a0d3c65351b3a36632841ad8c98a3670d541b38c968a4f16cc293519f81a6467a346c17103b51a16342846d0d1946c60b0851f008603828d7c039006e37b27f4c45d1fd146b60b1878f0b4146ae0b183f50f1e0e8a45ac82f116946a6251860708ae106a82ec41b20ba07fa8d3c7330e5a154a8d2ce2b012638a28d1c0f7006123ee20188faa3431cc439786bea33f1c8c16c519d9d461834786519b9de6126c76c49438e9e45343bc8909128546662898b0c8db7200c36d51978b62246a83ec21920f9465602984c100f93fa622d84551fd12f2e5e58bd306b62ffa881c7032205464e02080d8812b025406c51918c0e18246f6511d8082))))) (q (q (q (ReplayFast.packedGroup 6 0xaac1578212a4f709041638018a4f3455c546824105ad49de0b7923302d5066602a8198a4eb0b2c0af927387e20ea2838c04120e200648ab8213047e090493582af20dd41c615582c720e20c045a5c057169549c61408084a4df01644a58185169549b6398873300b2111a8f2c17f026940be25891e50d413c860bf856d02ae3c8409a801f205e49ae140818900fd20a68458829206549a61f883fd1d9d499e2e485529f5f175c2f18faea4cb12e42715263896e49862b0886ea4bf00648ab829320d9439e2ad867121cd4976026909ea46b090491a4f818aba156c7c0525b8ac205d4091525985560ab41d3525585620ab409b50258bbe17a481252538102063c5a5525189b20654040524f82ae05fc790924d803e0202924c47f09221a82854c1112151491e26c818b010949163198f42a483006c017820aa47f1e5c1d2523585860062919c097027148b623d84890d41489e39090aaa0df2414837521f8e6603ec183521d874204a41d451f7961607da8e5c31d1e81472631988faa33f12c43cb816314892cf62618b3ca32f03cc5a5518d859600624bbc03f12ed3d560a38f54a0fb0c4c83e5007807a401a7a9c0711ea518ee53c863a84431c3c110436f898647221acc36f06b145e624f918ca16301cc8585151897244da81fc03f207d44062689100929f13044a7406d8e0a01b2239c00f08e5410601b90409ebb00f47ae43d785460f5a434c3c310d1453e188924e8b4f13042d351458772489a8a1c31122a10cf61dc833c8513136c14450c38ade430a876c04321d924c60c189309e9f05147a74b1b89462c6c20d4a05871a281288dc38f24994466190919ea1df1c748a250e58e2608da869c67104a9038e0718018a13f11345875099889e106a842c56d02ae168a835c55b0b7d419e2ec917ea097044c8b550458e42188a48fc40d123d40ee0c083e903b537962f98de4a06b01048fb49ad82b626b27c4c4b508a610da78fc4a9230137862b6815d0b49355647684e296af052c8254b5382aa0cfc0c08130969f060c2b9815502652cbe25491d488df04f42374b1f8896417a585c83b109528760628030926b1dfc50e4919923224d43bc4af7892e276620789d8959b04f48694287806e0a1a556c05923a12a26202855b097a21ba52cc45501510a1e11d8286945b010c83549fd8ae6419a4e6c56d02ae26fa4dcc4af210926ae25690ee92ef446420d494f889e45e2478c5330aa123062ad90e691771144587486b88aa2c3a434c1d1237521061c3909e904701c419a867122351ea604b81308eff103402e8f888d8318a425786248a6b14d42e6463b8f7a0b941e283a489171d443bc43ab80ee0d265538af685bf16cc8e64221816e16048df419f8e46034c87240f18dfe196418d873c80db0dc40fa82bc809f01dc0368b5301e20d348438aad009e28b41a882211599013e0368b53009e067c3f48acc833f01b45a980f1069a01dc8438aad069e2a241a989ab1aaa25dc14c923281e301b45a9804f05be013c0368b5301e21e343bf8221159a01dc0cf8aad245a18ec1c4834b13560f244e681ad03b648fa0cfc221159a0ecc02780f10f8201dc03a819f0ea621fc44692270f5216a4351834914b20eac4e683cd2452069a1d5c5b5165d0d263a9804f0f82088456683b301e2067c43f87ff0676220c474806d16a6091c51687e505320e645a78a891e3e1c0c39f40f184422b3403b806d16a6421c55683ad009e1f0403a80f110fe1ffc4468b2f06922d5c3a9922706761ea42d485b50b62273458f80fb034e0f3452c82751c650d260368b530fba013a16fc7dd16ad0ae628a82d68443013c03687e916a5067e0368b53009e1f041d6891707c22a24597839b038626aa078c07700da2d4c8438aad009e1f041d683dd06260c5c4fe8b7d169d01461dc805080db013c03680f10fc62b32078c06d009e1f840368869155a0eb41aa8b4f01e2450a036c19f14b201b4566822106260a4c4fe419f80da2b340cf82b906d60a6451642b9809e01b43b487ed165e2b345ab874f0f82088416f831512ee152c2a28b0b163e41148cb8271a13224d2110c04f00da1da43f68b2f16ae2b341d9874f0f82088458582b907ba40ec13842b996ae01b456683b30e9e013c3e0887f110222344849235208a16d4138c34d06aa27344788aac84432cbc5ab8acd0766013c3e08493091614f42a58b1f0b961b042d883e311761eaa0cfc06d159a2d5c393804f0f82124c24589fd04320c4c0cf86d50dfa1c1c5a78b0b0a7a152c58f85cb12ee1b04420419f80da2b344fe831316ae0ecc02787c104e226ac0cf81a907c62cbc43f888d246a16d44e681cd2481067e13889ab00da2b341898b5707661da402787c100ee01d4110834d07ba21fc44692350b52067c59785b5139909c60368acd06262d5c1d9874f009e1f041b683dd110224243bc8585165d0886249848300ee21ac0b5406d852a29645ab83bd0e9e013c3e0807700ea1fac5978b4f0dfa0a744fe831b0e7e248c44687ab0b5216d42d889cd163e0f0c07d81a6809f013c0d98b5300da09c45ab406d809e05a414e886900da013c0d98b5302d22b343e88b4f0ed60a641d0406d809e06cc5a9816900ea01b455682b916ae0d2456687d1169e08843b58a59053249121a4c04f053a05a215cc04f03662d4c138c1690f8e) (ReplayFast.packedGroup 6 0xadc19a8bc6970b34cc0e28b84966f244c59b523f87e209a491f53af893e3b4a9d6c5f50cfa1b7c31248e1906623829d5cf53119919862288660a74b4e9474c53a98c1233329d3ca1503e628ba9d2c25d1d59434e0f190d2a3fb15840a1833503c619c412d91fd1e9907f615b81fca747394401d8e98a7430974106534b84be4d2a0ccc4d903314e7e3368ebaa55700fc955539d84ba3ac29cdce5f1cf220a47805399856e34229cbcd9b1b320c1a9cacdab1b520c1a9c9ceaf04b63b029c8c82b11b217029c7cda904b636ba9c6ce8b0ab63a229c5c5e50bae3a2a9c4ce871caa3bc45ab8eeea70f126c2508eeea70b12e425b8f08a70719c47e445df89c64e0c2ef85e91e154e0e749933b1d154e06764813f1d1933366668c3b0ca6333a9a4c17f26914dfe48986a687af07cc32c83d6a6fb04e4099815506894dee3cb9314a4331e1490c537986fa04da812c5e5204940462f39010a1b71b9c86d53778f364dd6370867ca6e709b414f5371827205b29b7c15f05960e7a9b6c50f0132036a115c2cb045528262588a0884570104115536b82be1e5c9855369823e048c005847704a94d9e23a90a6a23f447c09b5365872e037a5f6cba117da194c5f753638a0e13ca95dc567263911d6120823f060d08ae20d84190bfa13d495d40bba116224440e84fd1052024c0b8847501750186113822b060d00160fb800500c202e2176c2ef05d914c629884f285db0bb41454125824a002c12a4b138ace2822413c15f1625041e4138106a6c31dcc4e44f3989723ce23fec4c90ff921d60af8874a6bf0e0c070535d8f2e12c4350517f898e15840bd917e92531e9c2de4197832e24a29acc27f26b119be158866ea6b70aac157820aa6b30a0c1835197a32e02029aac41b083217f427a9354a6af13d4988535580820994165816525754d4e1f688a6a6a30fb414f529184760832946c2412521288602092a900420154510512f935a437c897928ca5f30aac97c518d80820b2c8c69035005607a483b80e0a69f1364042534d911a1eaa9a5c33522d2002c08f500988b2113c804500f88b6403a9a4c15503a94d1e44b9166a68b19a45904969876625a29a1c46308894b8626192e116794d06993929aa67b1dc495f523584ca48d2971d2470502062c971905900ae136499e50a982a6025c85451c58636471299fc3d5053d4cf6890906f07ee44b24acc3f112b14cee2ee84e2a01f113c8074fcd8c1a181c7e6533983064c7243ac3f110e934f66b98d870faa34f299bc4c510dd4cd63b792bea6671dac10843d383020f4a998c41526494cbe37787989feb3fd4845532d8ed24ca2995c16126154ca625485a2a64f18343038ea2a64b19a4341505b8596416a991d1df08354b3608881610a2a4b34985505ba0b640d2958c60d2562417a990c10116d54636132918ca63f431448f527584ca49d298ec53309a2173298dc1130a36155a98cc59d1043144c410531780b2110a54bc76f152d4c562b6815d0b454a2e165928aa627056c2b68564a51b056c946531189524362987d11907514a0e3c79282a61b05942d045638aba158a944c15725114c2e28a85a0a613076c983c3bf06fa239a982c11102c216840ec911b01b947960ab856d23c94b76088851525b94c0e25e9260a60310440f480308cdf0aac06f455f8cde157c43752ff8ada04e297ec7190c554bb625c92eca5f7058c2d052f9863a0c1a815c4b72055401e2ae9006a5ef0b1406e52f591164bce2619260a5e3159c49452efa1ce3ac2976c6690d514bae4a286848b1b422c469858ca5d305c44a5458d8aba13f40a2858ca5cf0b1c06e52e58ce2137a971c7330e5e173a970c56125bf228c485511180e64442330c6330cc14b760b080daa5b7057c16580dca5b31ddc0a3859097630cd45d8513d896e44f23efc7df1e6d4b5e0bf917aa5ab067c16b92d38e3a1682968c3ef03bd4b3e3968554a59b492c06e52c38946106c686868aa0b700ac8c944fb8cd212fc45144f789f613dc82d508da116423484a450b8a164b0a49ac04112694b2e0ba85610b814b2631f8446a58f04fc19a925aa58b050c7a652c38132430a2fdc1e90bf5439e03990e6a2f301c48bc52c180b214cc22352bf8cd21a2295ec5fd082d4aee07092b98056084a8dac2c72369498e0389262a56f18bc3d286bea56b01c42b090af0b7d4ace1cb8210a2f315748bc5293a526138a958c89311fe1a12957c0711f253e2e30686071f154ab62b08822a557183494d52a985560abc10852a78a921672169c203063e0e5c16951e79056479a952c2ab055e1b9437a862304214a8e1998256a54319b4930528182b204da07ac0f525014a7e336825d1ff54a7645389aca53719a458d52998aba051c8f445df896e177c27148b5916a049249ac07502b626b404b80e1031e064c49a526d89aa49b284ac1410072040c0499094a49b13640ca924d027140c609e9030a52f19b410681050d154a5686585d081830acc0605293a2f222ba948c2c304154a3e7a988aea51b15b42d245bf82ea15842df528b812e05648c952898ada04d2930c07124c148ce2b99232a50f43ec24b528584de425a941c15d0b414a061e4812f034149fe22c8ef3089a3b8293cd1990b3e1e5458651998b4646642d050df8ada437a86bc20921ad455e8ab871d24f1429e00b90a6a4fb)) (q (ReplayFast.packedGroup 6 0x17cc839862505de1c4c08b8556959b17dc3214a2da02a176c80c446f811e11ba2b1c14b1da911be0058ee108de3b4c01c8e9d1de6116c9ce934488df01644f086691caa3b4c779803508b637fc30393451126222c448825911fe2074992856308de3bbc516938888df3b0c3b4904d122611bc5668ef088df016426a85330ace4c7422385cb02e2065431787a51cde11bc3534acd9b86016426a926d159a39bc0ae909724a60a5416183a8945b42545a249e189464eba2b1c25f1d61030629792d48017278400580c11d0e367c6d18e8d08a621ac44d88b3145a3a3c24f92011ab6499473e85631d12328c9c58a5923ea01c47314a2d9d1a21ac44d88b3113e1fdc7438453095e4f345168e7d0bfa08ec3304d5b80163a04746886b1132231c74380c113c219a424f93d70d0e1a242fe8777142e3a224f0c00b018210c44f0846708a612fc21886a31d1a3a0c319886b208e126c47d889f11363a3c73e89130fee22cc0208267135a499473f86710d921a9c74991f10f92356a651ce89271a15748fa8e62951f45e444549e180163a1a4d6ce0123f241ec107400b811e002a307c25b1ff5112e9a388ae84574dfc44f400b9d6208ac00580c10c1e112c257804300e601342028e9d006e078c7798a2d047621ac40385fd1132040428c8a8e8c1f3b4c20ec61f095e28b2115c00b018208ac20e80731b8e370c7698ef50ac63bbc2528ef314b2156c2ae8ef123ea39ba2b1c1650a3e285c256861924f108ae115841d9dea3a749008ef28457002c060822b1d863bd4777825f0eee107444c886b1de510762528671118e1a22115cec308621a8c6e38dc31da63bd45b7851f142e12b412f861923f24c4c7798b0d1cde44d431983351946421c2ce400b811e3ac4047800b0826030411593c31d3908ae3388073083a4e1c1328eef0072113c25f84051de621ac44c885b114608ac2ae81591cdd10761658265007205942b1879707520a7420e45638072113c65093551116225c4d6412384b6126c33880730072158a005c08f1d860304307867100e612fc20293871dde05344f08ef109b23efc73783350aba21c423c8823109e20bc00581231fce095a7dfc4d9032a15cc94a923293c310142ad90b1113226b692e8ef28c1f023c3074563866a434c425884f111e21c48b68563083523de0f380e28c1f183c9e08e9c8c1f3b0c06080750c1e126465093bd1b8e370c7378a7d066a2784209925b105a226c92e919a8c1f23dc76180c10c1e29f43078ec30ce201cc25f840500ea3bd46e38dc31cde0cd44d689e19de213642b384b10a2a142c86c879113c126b62b0906924b523de8238ef28c1f370c6e38041012e26b40ad818f0a2a44bc070847b058e2d2c94e4603893a4614458913c8ac7183c30185628e6f097c9a2461d83c601cc9e2444ba7863efa060cfe308963a1c72a8103009a00d4779845510d62264450881910b6203403582330c3a3bbc0a5908b1da6030477a88f71d6103064dc80c10e6d23de338807308aa18cc02684bf094a02a47a1855d0ab609bc7378ef1032a4d3a30ec44b1de6115472a8e87020600d4026886b1142203403582331fc61076779886b113e244c44c885b08aa18cc6e18dc726ba17f49b18ef50c3e12c430e86171d623b4c586841d09ea23dc77c836f1de21a5486c53639de644d422a86331b86371c351867f0cd2411c7698f43095a2dbc288861904de2c3414f86cf0fd2167289ac5fd10d622644638dc31b8e09641338ef5208e3b4c34284ad16de144430c9134a6bb3bcc22a863308621a8c35c84671da6411c77a82670d92006477c876b26ba4f5463252d5813e4d8a8abc32125a92d169288e6e8d7301145a245df891214b435c40c189ea0302225cfe308624f3c2098467011e00e4225849b097e10c43518e491d1a18cc92e90471132226c747885b1166099c8b6841b211639fc27a85fd1d1219c436484b11e863a4c2ef935d21b209bc26c915720d94f5e740825f1cfd445626c9114a7ab191c320907b05de1b84071535d84ce1e5c9ae922d0cea497c320876b1ab6357463287d1053a34b29e7c08f1fc63a0c6cf8e491b46114c746863310d6226444f889b118e20ac48988b3279a3a3c334849f25da499413793cf1d124f4e28893d1895a2dbc02291b70bfa18643419135961a44d29e7d38b09b202140b881952066398a9e6c9b90a221b2474491511d253f8e9e68fe308264f0c0478fe30936013481f8e8ca6f712c49bd4fe39fc64f3674e808f1cf93f8e9e393cd08a6023c7f18e8d0c6648044358e8f113e226c257891311661b2474991511d12144473f825b06de3a04745879721b13f8e0478037009a10147248e8d0476201c4358899114220e473f807303c63f8c3fc5151893a45429e6d3cd1d0d21ae026886aa79b00dc72a8103100e3bca9c8c175159a15849c853cb92260dba9e4c08f1d054f1e741808f1da54f1604983350fe6212c86953b984b64ee29e1d3c11da54efe22793bea783113c77993bf8c1618cc11d913b24b94ef628a912ea77715cc0ca8132a503025c94053b9866a434a52cc04d097e296299ac4a52669411e6ff904724b94ede3b79324a76b002c12b4f999f32480631984550476182489d9200900f1154026823b100e2c3a9d9c26f1f911096252807308494ec618d823ca54b4d6c13392a49a67) (ReplayFast.packedGroup 6 0xd8c67f52ab9d963a5c12e8eaaa2f30bbc18090bf022d3f162568fc49c031f2c8bc4315808a38020d8c31503614a7625293b696bf08fc5af52958e8e4c6a937c4052605430624f90c08b1b12842c6513d8a2a4c127d7c49d227917962f28fae8cdf49b433750b1880a42c2803c4a1200d2ebe1948baea1f3025c87c42c18e1e0b0292ec4a9237103062ba80c0a4b706349784f5d89423d7270cc05f1c312dee2618b7aa1bb01dc86e44238816108a7e5c0731f953f260398fc88d5b130c35651eba55247aa054c4bf015143ee24890faa21f19c4887886aa4ab21ac31993cb113d494e3ae8496a49b119410a4807806e201a919c043022214647b950a189b6020c144906e87f70fec850521788c6462a906c459255547d63798624a0ab01ac82a9290a17f010c85f51e78d6e3c628f2c69521d546c6267924ea33b1dbc3bb8ece817700f405d498393060e9254ed20d153a466e3198669097e1aa28c2d2b3041d1aee35d83cf879e1ee28bcc7c30f9234da0fcc83d03f145b676880531c69451e896919ca28344b489acedb0c123a62896c6070c163a9285fc4650a322c1a84ac05d1599421e28a8de18ada056c2cf46bd8d7a08b45664bc7978e378280cd09302c211e488d930aa02f17cc2224ffb8bea1892277c40b002600742774fe7a4ee457a28ec51d22a53f1628f8b129ef7474400989aa979b06542e84bc9845217e43224bc782ca025c9af90de975f1fac11a41b18362451a160c30f01660b021accbaf06b22f345e3835117912f361b1835717993c9e02082cb042536367628e4f028a39a2699c53d0a8e110a65ac40b095a45021e6d06d079a0202539ce8d1dfa052c72d466f89aa49ba07bc4f101ee0282092c83310a204921d3c4f50ba50ac602f867f1f7e1bc437282ad05560fc480b826502c61e641d0412380b21354222405f81163644158805f00b213542228a13132d017e15882f505d60be417b8dd5272a017c6da84590dea0ab46dd804d024636941338dd10c8a1b0c6ed86710c6632d468882471e85048e091805f1b6a00e40458d911baa0e9c7df42b180be13741588466874f29cc69942b180be36d46ea808b1b220bd417582f905ee4e54039849b08063efc02c91d3212e284c6e6826f1bb64e14843867110e2244c59e86c91bbd048e7df808b1b220ac46e6912b1bb612e482c8013248e365c7938d991baa0e9c6d782f505d60be417b939500be36d422c8d8d08060a840888123225a369414892a485633efc6cb82ab08f20ac42eb8dc885633efc0458d91210e12dc6cb8f271b3237541d38daf05ea0bac17c82f7272a017c6da803908b2363424d840305420aac08884791b92051c8b782b109ea05c433789d30082376c0918da488f3058408890be85633c9c6cc833500e6100c0a3916f1ef613d44178479022219c43378ddb0026284a02fc05f011637546cb8fbf0de20bdc17a82eb0dee0be415582b12362010c6e48d91093a40641d38ffb1b764e546d7938f03c6101425a80731e4e36642ae83351fce15e484a8fc504a9425603a86670ce242b426d8dda9fcf01cc923912b04de4e0c6ed4f27855a0ac40bf815302610e9e0af909480bf37540458d9100be3fec0228da480bf3efc01a82f505d60be417b9395055a0aac0f68d33168a0e9c6cc8daf056e0cd4539805f0486312a539c3a71b5e0adc15682ab05ea0bac17c82f7272a2d146cc833514e64e3c30e86c31bb534ce17a82eb05f20bdc9ca81e300e63efc15682b11b92127469980071fce05fc6e6938f13a6252c09c84b7210e376c6dd84870ce210149d980849a67372424e82f505d60be417b939500e63efc15682ab1b3215740a28d3307e209a41d08f270d861da46ef8ddb0bc612e43388591119a21bc7a9840502e2434e4a58dba9a6737246cc814501460ab41558daf02da34ca84ac2ad05560fc4134839e874f09a41d340078ae60ab41588006a10f0bdc17a82eb05f20ab42ad85611b9247949cb50698f2e4bea80cc075055e0ac42069216968b055c5a25017855a0aac1f88265073d3fee7008da49e4f0ab415582691e4d001e0c18138800b001c0024fe7855a0ac40bf815502610e9e15682ab0f2e058c1d341799b2205cc0bc4fe38d3e18aa7dfc08f1b3d07f601d81fc9c03099c700417982e20ab41588d911b3205e409c85731b993c9e3c683a09c030abc155861f0425356e2b9924c8ff70d3c3fd8916994705745a2c56d24a916fe6ff8efc8187023c00580c31dc111be2fe90170b39030e23785bf0185197e02c84d524da08fc1208ca28bb717f427a842c8b7f010c02c84d5081a19a4351807521da2d9c8e8846109323bbc77893170986148c2df8e6f012e480c01845bf8bb605d495a85bf001a479c46c40c388de3b4c20189e100b2135433486a31de637fc303845b1126222c47f87f7264a1da40618eef0eee3b0c9778ef10a66111c317907b11f63a740208b4481873bcc02c84d5081a1a8c03a85151ab614cc22385a10c5e41ec32f80c30e6a154a6adc5151da6100c77892f31cde056c2d04ca3a1c202025a2c265059640d46f2821288df023c2374b378bfa1a0a237c00b1dc211bc02c8b4523a23bbc2378ef10cd21184974805909aa111431793170a46176c261906b11ba2cdc84b4b4588de19fc351805909aa26ac2888461008a3c9c98b84450a6e))) (q (q (ReplayFast.packedGroup 6 0x2e345de8bd906be3b1a42cc7ad06ea31c23d6d23b1d8517e627382790a9d141632d8657187e322c62c8c1b17520d7c5ed4279842e124c13c863f0f72141432c8c6318d61f3c2c28f348a0b35046a68d611ac616043e28f3484f3190429c86a30d6616a42828d6119d2344c6b18cb70e9e0dd413c45058cb2318c6358c19188631b43e7807b0f59124e5cf865917c5009e0888026887b2bcc6324027809e0a6c546829507fa0fa419082d713ba1b74370922d25f2423c35a86cf23aa190200ac5fd009e005401383ab8536083a027c19f223610f4241920f019a124c2d28321244e013c911829d019a141408883aa8a0b26bc32c898c887b0c8485586e10dba483c06680c501a2446c911922701ea067c1558a0125f20fe41e183c5078204c4282825910b228443228643081a17e4111843d085a1b0c955914117d928465088c0b1a3a300c6c08d831b0a0d743e18ece9817302c3298c57174a31146408c830ea20d7410e86a504f1302e68f8d8918fe30146798d870ea20d74352821b04f128465fb8ecf1422193c3258ba918b2306c5edc11b1cd128465088659190e1f0c6444a1194223212579caf30c9a196c32b8c8495e72bcc328865518fd2bce63e865d1b01216619082428a0b0c84121920f019a03141e18131064242ac370911b2446489c0cf85050c8a190c20680d105361b0c2fc8223087a10b48a08ccf187619746594505853633342828bbb18163b2c8178af310b12eee5de864b1775280619090ab0dc2483c06680c501a2446c911922701ea0bec500821f04520a6c5ed8c75186e333263ad2ab17ee2fb261bc29b186e1416638864b0cb21412638ccd9177a0d846524c37822230da630cc390cb2331a61bd1bb0d923b2c605c6091d2d2f6e08886c923752f4e5e98bd90f922f6a5fbcbf706be0dd45ce865917b12fde5fb835d175619646084bf79a4e193c62d4bed90fa2e6e1ba835d1a412e5e6c48d870f8a35c2540d11f026121f66038bd506be2ee2114c22910f9280614e802f0046280414a82309403103417d86410d8a239e08891ba81eb0c841df80f5211242aa43ec22f04451b9e0448e82825f022474640f5877e280419082ab1f2a2e5c8dd8bf71502239c865834521021b9c36f86ed0e9a436c097847505ae03443bf82952626008c11780f50d8a21f43668a659d1a023c77948e38eee36b239dd3b10dfa1cea45ccec301163caa43ec19f0b4216a419082d701461f043f5829b0d921b3407186230826250c8ae80330196141443e8bab191a31c46248c790d4a1604780487d90fa2eb45d08ba311722e6a43ec375188230e46188c370b0207043528faa8a0b2e9c61e8375190d032e63a8c0d01962fb46058bfb0e0e0c6c2828a650e7d032e1ba8cc51976032c282887d11c530362d08d791ada31846064c758b42194c63a8d7b182231846b74c7598ea2fbc6098bfd178622e628283bd269a22e263ac375198e32f4630c58118e9250e2d08c611a9619543298be319d2358c6a08d4d196e35842c283bd0d4a1c1c4a14d4b9aee352c6ae4d778cba302c6bb84e103823a1a6a5cbe11a96161463ac1c11d11318698d8c61174e30f4643931718e931863288c4318c62e7c6358c6d186a31841de86a50b021bf44a1c37512854c6e61f8ba9191631dc98bc37503823a02989c29514020c841df834521b62e5c5fb8a81210204bc36f82d701a21dfc15586e708ea46ec7ca8231260b0a6c36291f901c52bee9d8873b95f61cea86ecda31bae030c6ee4bf7a11223ca540c321077e0d1484086df15020b5a5f9cda31b9605346d94b9782224c125c7c7a71afd2a065408487091a11fc86e4b8d971a2e3c5f985bb18012e3e2da85b317ed2e365c78b8d0b622e5a985c05704fa01fa982c321077e0b5c844c6df06890696190811681eb0efc7ca81d1034a03d402b80310082045a7cac1e72111287686b92268447034450e421f8446087a42cc1111d010cee1d78f9484f30ed41238279067621dc42c5293893e4a4a978c4c9156d2dfe0318b7e985316bc61441f983f21fd28d4c76f139125de305823b12ed2c4e28a8b129b5b3afc7618ec925e23b0425a849f1b6636bc6d680392352222c44788971166138c233808b1c6621ac8b38ecd0a46136c8958289010641bc76381150bba15543a48ecea60721c426f886f11fe222c341857f082d36b66d68ec2a5e3114422b8fda9983080c660421f843e00c27cad0431f2a0f72277c4d123a21184277805d159a3f5a977c4030942439a05dc14501754ba63c585a0a24b1204892500d8ce24032948c2751539420e252855d00e22962379c6df210515e637986ed0af11a2e01b929088e319b40f1868b08e2095253ac4cf14ea31423fdc3170e061fea2fcc2290bf207aa96ac65b256b07cc75150dda1020d1404b857721b94ace092890695ef231c34247818f021a443c88af68ce719cc26b90ac83ff00dc11d81fea2071dac2ab509d8ae64ce2470d03311c241aa816c465237132d65148cb49fff144c86c4fcd80a6109238fc71f0a421bcc83b4cfd84324272660c31f24950f968168fcd1ffd0ae619182b887c30aac18f830685bb0f9416e83e0997f1f8435d4c0f975a19546074c2586e20d7c67e4c1f87ba255c8814c1d983a32fc60f85bb199530766608c1d0b623092660c5b30b6a330267fc35106d6) (ReplayFast.packedGroup 6 0x2e340658a008237013c00a872111e60c8416b820901ea0a5414d81af053a067c155811b0f4a088c11788e70f820ff436687e9128508be15d82ff07860fa41f587a9045e0d242d0869314e10aee15d86510cba2e9a117c9b9160e141421442238642005439082d7009e0824100819f0be608bc1ae82fb0c86191411186c30d6a10fc221435d809e067c00a873106421c8416b80c50412080414e84b28237013c00a872111e60c8416b80c50412080407a8295053606bc14e819f02361cc42f9822f06ba12ce97c85f30222153c8dd93050d921dfc21fcaa10c450d7617d83c3078a3df4111422f845e191421f854e8237046c1e287e311cd0aee5cf865317c1046e08d82bb19d634540468cb88577194432e8c888237303c5f3401581ea013c14a829b035e0a7400a819f05562a3415d80d1019a083c0f382d109660a6c4c687c902362f5450881c102223a4a08dc7c90ea6046c5d28bc117d60c6c32987010e7e300c491907b111a1a8c8ac411b853628444348ecf00fe1ea41ae8c911842046c03d8f1c94230ff41fc87e90b422fca4c6ccc31a322fe40468cee896733d46918cd3011a3022168c72f078a4be2046c24701190aee14d804f053a429c07a8295035e005419082d713ba1b7c21c82d1087a045c1f481d307fa04c48ab831909660aec49386b30f710aee76782bb1cc1249e3e487cf1b1512ce639865d1a9110e60e881a485a30c8416b86e10dbe1b744ee829b009e0a748538a8d01ea0a5400a82ab00fe045c1f481d307fa44842a1813122ae079c847820f008a0c64508846705a218fc3dc431997aa2ee45e0887d048e3aaa168c5cf0f5a2afc5cd8c1c84f3074c08b4223818a4c04111840d0c8906be14a829d002a03d40cf832104f20a6c0d7872105ae0b445578ab1194a2f6462c83191a26195421c8d2486332f645588aaf1a2e0c6468d85811d663b141ba825f1a521a5477f42d1864203d4027801504f20a6c0d7872105ae03140cf82d1146a2ef465e8c93146e435c2598319198e16042fc892700ae26340e889af950206724c6cbbd0f52308c08d807b1e35249e39082d7177a17e497c90db15ce2fcc63883fd076d17e61e183e90f520d22259ca37177a0a7461f8a3506421c8416b80f5196e195466a84398e6217cc114907325f21b0c1e183e90c461ea4493834885a303d400a8279053606bc390829d033e0b441238bc3188e0d746768bc314c6297c0338ce9063233c42c08ec485a309e414e82d1011a2f8c0338ba885a30c8407a804f002a09e414d81af0e420b5c062819f011a26c44d78a1d05a20c641d58439137212cc019835f18221fa43d144b38d9a1e8c608835f1d5510e623381110a861b2c36691bb0f4621a41e2898d18210eae34b842109ca12ca18cc5a116c61fa41db86950eb21bb48ad42d1935e10e4755835f18221fa41db86950f461bb42b5875722a6188a0d7cd1f19e6333c12381ae84f30c840e980cd022d06be602808d86ba3aaa013c11105ad005614e85fd009e06bc00a804508c2009c5e483aa804f009c0cf85fd009e005402291b704f20a6c0464279819a05ba046c027033e17f40278015008a46dc07a8bb308fe429c09b834908f6083c0f38481094e26e45dd808d23764be43f48278811b0a541e283eb0d7e1b3a00ac29b004e013c00a80410349005602785fd041e079c0d78027002a03d4168886923760bfc1e283c1011a033418c45058d9e11ec24086be89c305bc97f8166811b17f4546807f214e4c04107819f055604c4282808d25a61382282d07b0a861b0c2e785f90a0a307442c86071d9639dc09f8e8e90b33b6c75f825f1d5917e62e78b8d0a0b3b5c3038f0689c302345b19125161a167c25886bf09521b3a046c349177602347678ec51cd23aac7198e8117a6179c0b98247184d02365fb87a30d9602347588ef909c239ba046c4930a0a023473184e11d2514167228e2b09c30cd45e944939cfe023471842d1804e03d40cf82ab07f21cc436e88f30fd216845f98bbb04f32fdc6d941af804e00542fe804f01ea067c19082ab0ba60a6c54690a7022e034406682d1041e4c040f3843d0e624be41e185fd087a1cc41fc829b026209e458682950536153c39983f904f2167c25484e10926141432c8c631832310c61a81af18a914166a68ce91a2630ac65b81af835e28e2270c65b0cae311c62c8c6f18ee30fc2708247082a3f4213cc5fd04f22bcc282907b0d861e8a13cc5fd18ca124c83d8aa70d862162013c5fd009e03d40cf832107d207440e983fd004e11ec23f813505362a342fc80810ba60a5408882d713ba455c36e86e30dbe1b84282854f25f2319424982790d96216447bc2bb1c8e051c72b48599d96181c75f45f9809e0fa42fe83210bf21b7c47b90da8bf3150c01384e5052a074423d85fd009e2a3404080f503a611fc09a83fd07d217f454681d303a203d4190811105ae27748ab86dd25f2079c847820f008a2162013c1d3009e0ff40e883e90bfa03d40cf832117660a6c14a8a8d214e01fc098802702220b5c4ee91570dba1b8c36f86e125f2423c28285f90a862164508c6c708c6190242cc4670c7e1ee42e788590cb228047678ec31d8e2acc2ee87c318f528065008b9d17560d7c5cc4a018b9e2afc60e837506ba316a42cc85919b23044694835d0f59216642c898d8b9e)) (q (ReplayFast.packedGroup 6 0x34669887d11ae1005600a80d106421b6408b82cb023642fc3658626845f1a3c7fd42279d06158c72842238efe39c472b813d1d1106967358ed5028a3942068c0d101a606920d7c76f0bce33220d5cfe90401034600a81af07ce069416580d1085a0c0c00a838d03560e3c13c41ab87ce06940688015018a10bc1c6837906420aac47b81111d1226346e581ab0f524a0411188a7090e123424a41ab9b9606ac117822321c246e4265805708fa089a0d5c87d035526367778943811e3a2247bc3e7034a03442168015059610bc0d788e79dfe3b543068e9e90fb06dc0e08b9083572fe40d58c2e8eff1dfc5718e488eff052c0a08e468db30fc400a41a5802a0fc40d24501925624944758a410c261b6428043e7835e00541c6838f06420fc443e8279022e0b2c08d84650607451c89a82ba823700541f88321022e03141f3838d06f20aac249811b25f2368c0478dc682370c0c08d877f261521f600a838d07ce0fc4217837906420aac08b80c51b964be408d877f26163a240448e3a8eff088c0d084d9117109e613c877e890748f473e442f802a0e341c783210b42034c1f88116871739d443e8efc835f00541f881ae84530f9c97c41af8642045c06980d1085e005411483e70d960a7497c81af0e62374c21e846724da124a114c01506420fc411482cb022d08a6190801507e208a40688116845300541c5911906420e3c91681af0d960fc414e84830fc610bc08b822914ca10f4233854300ba111a45cc303169521f60a08e8c892b015c113448389061254350422785f60c0c11347e388fa123c350422780ea089c836442f895e10ba3bfcc0717d615fc5fc474d82320cf239dca510bd91ad624292148bf3310432c8cd28aeb0c6c67e44398f9e1f14609427984f216042c28d6a84f3359c2c38d7284e311ec23f85d0845f07441e181a08447074402742178f923052098cbfd17fe1f0c60040f5932a08644c7402780ba134c9644015852a009c2a181310446005407a83c3078a2e342e78f0481eb03d408886b5237503d60988223004e005407a819f06420aac90782d713ba07b436e86fb0e2e1c8408b83e903a20ff42a1912108ea085c14d822f04f230445ca8bf5177a30145fe8bd90d021d4416f835f0afe09c43bd4279a38a2e745d58b9917460d7c3e78ece845f2fa45f78ba117e21f3c39d41318262074c921413180ee009c00a80f5033e0c8409880c5019a1ea409b886903a2013c243848d08fe15d42bb8543045e1b3415584671eee489c6e98c96845f0aac9368059045e111a098c321022e0c8416b87210dba483c07a82ab07d207440e98475053604c2111c01501ea0c84155813b0536088c13c920f05ae10e48ab8a730dba1c841f48475026109e6111813b01ea1ea486f81d104f1088e00a8223022204ec8ab84b282631ea409890a7241d079e0f3820e87f311f4246859e84f30c8408b813b01ea0c8415580c50bf22fcc08d92f8845f08a41fc417384324712065c21927620c6c38091c2804f09e4190822f05ae034407a829b052a42ac479829d002a067c013874d10d21ea41118173212e01fc0428a8d08f6133c5b18429164e0804065474d852a1ad636286c90d9a16ee24990970a0a023c2498ef501863bda282ce9100163a12249d07f087f022c0448e8687d7124c758417384463a3471f8e7502e63ada013c321045e009a18cc08b1c6109e600a8ec8845f005476486dd0e3a1c5c390822f04f2034414d80cd033e10b4062801501ea0c8415583eb0bf24be418c811b8f5204dc0e8811b009d0c6638e87170e4208bc13c801501ea03340cf80d1085a0a6c1f58111069109e614e82950536005407a819f0642483c13c84390ba62a34853813100fe045c1fe84b3063210fc1f5c0cb07d63b6221fcecf0a0a10fc2dd8ecb0d02019c5d545bb8d9622e2282cbdf17c61f3c5f244b391ee3632117c321045e067c38e80cd0b410fae43e841507d510fe0338b9887d72edc5e8835f17e10eae53e8ec285a316ec8e642bba28e3b62117c27922ad088e9c08e748413082456a8eca84131dcc3b88ff6840349fc7f684531fe105ce19a81731715005600a81af8fd61daa08dc4871695032e5f28bcf06be2ed2027c3c3135d005614e80f5033e0c840d7829b002a1c8416b88f30236013c43487a901960d741008695022246ec1a483c50446150c117820884471ea415d4201833e005439088f30236013c1ae81af019621a419082d701ea0a6c14e820105a2088a1aec5a1076e1bb42b5915d0b3d088e3d487a30446044415dc5430692173c5c68f0a84471ea4111822f8f5204442a183490b9e2e345008bd30ca62c145fd81b71725088e0888543069208262e78b8d1d8d080617d88e681971c8419082d7022217cc8dd82fb0c8619143618208809f046c027801504021c8414e83210d92032c2f993050413118431140cb809e005439088f30236067c3f485a107561f8c36686c90d8a0ff41f587c106420a6c14a81af053a03d415580cb0c46119c37490c5211e4be2065c54306421c8416b88f3033e168406282ab08c200cc0658aa717e63d1c09b40cb8e420b5c051841304120aac0658223026e2a0486e8f4684471c8416b82ab033a068428590dd1ebd032e2d080a30f5228045c68653019630343a88bd6841316843a690db211e015c5408349033a) (q (ReplayFast.packedGroup 6 0x1b4c39f4697865208d2328c70906ce0af2324c3230e2e038c9114625858227dc63445f98ae2172a281c6d10dae140a292c38d239510be38b922487cf04a41a142d98e2e0c8c16c40fd81fa468a18ac38915250be638382bf10ce200c45f893d0a061b5c3bc42eb897612e472142b1889e10da157c0730ce212fc45642ad8ac2443a150c669098e22b20cec261241905e64158561206104ae095805f0d9605e41f38dd482f3017c3658dd500be1b3436586f10dca0abc3cc82af00be1b2c09582591b4a0a84149829d00be189465184a90256096436586cd05620ab4155839f0b32059402f86cb0d8e1bc437a867d1b520be4175811705ea1bc402f86c70d9a1ee437286eb1bb6377c6cf8d970e96040c53a8d91033a05e413a8b74855f017c365812b04b20ab41558da505420a741d0831485431bd437282af0556082c00c80450c45017e02f82a11b4a04ac70c83e784ba36a2158c3f10a490a8602f8e191ba2370c15086c5056204ac18ac2f705ea0bac17c939504be36ba150c6cf1bb6386409582590dea1b941558dc30542188c6da904707ce36ec26a925e85433efc1fe84b9093e19a4095825905ee0bd417582f9055a0aac36c85fd272a01cc12f8daf23560e841cf8dc90ed204ec0aa8683272e23f47a9855d011605c452c90d31b21017e33f805f1b8504ae217898f0542017c32486511c323b0c13489971c2e1a6c18a812b1fd2119c82785f882570a843288e190d521a6c217864900be3b0c13480750dea0bdc17a82f9055a0aac206805909aa252c92f86950d1e1a5c1d09259092e44041f8812b03411a6e32882a100be38643648e1d05d61b9411a82f50de210bc3dc8e17132e19247618269131e0bdc1218df1047630f46208c3f0d4a1f2c6188295186519461508a1c8c930a8450e86510bf210bc17b86f50c921a6c150805f131e386418a82671c2e3fa4233904e8d370d34150898f085e1bd417b82eb0ca219242fc869b0d96189471082431be608ec319887d187a321c14d88f68d370a8402f86a9131e0bdc1758e191be2002c3648e17048638746fb823b24aa18cc70a8c3d051e491a328c34d05421aa403a86f10dca0ab4155840d09aa425c14a828f193a0d643128e190d921a4434d89e90f39189637886e50d961b343cd45f98542017c70586cb1c21149637886e5055a0aac1d0839f02c61e6222fc4d9031626f2150cdd10d52117c14790971b76117c14786a90542314402482eb0dca1b3411a8299085e265c4c786690cfe1bd42928625087a2bcc5878899118e11948c886510d0d14964c78633097e117c14786a90542314400986cd053219a495286d90bfa377c43584551132227c46389130fee1a1435387c316450a866e18a01081619fc21786cf0f821aa422f828f212e0a6414d899700ea263c7df92471ba236ec15085f9008a1b6449f85fd0092430442288ba854311746dd86330dee0be429c8fbf03520a8415682ab0efe34b46338d4519ce340c68882650e5641f41a785251d8d1dfe33f86e50dea18943bf8dbb0c66354a2fcc67f0d52117c14d828f212e10bc3678fbf0de20bd492387bf131e112413685f90fda1cd43bf90c11202235c6dd8b231ba117e61a68fbf0cfe1b9437a86250de20bd421786a908be0a3c92387bf0f820a6414d8997131e0e743f281df0a9217e43bfc77f1ba117e615682ab0ff621746228ce519e6338466f830d075a17e242ec2ad055621744ea47fb855a0aac6c08d071a3a34ec6018d69016e1fea4eac6a5190636246848d3f061a17e63298c1e88bf263c22f86691b6a3cfc6e8445f9ba210bc354845f0bf2263c6dd886b240222646d288c70db217f486045f9932e17e222fc45f1b8517e6230812288bf1aa42178997131e19fc37a86e50bf217f43128623008a117c9ad82331ba236ec435863308aa44ea2fcc2eb0dca1b3411a86a9099e10bc4cb82f70556497c12189d50bf2388c9d48df493ab333c61f8c9b19aa249e32792b48bf31aa417b82eb099e0aac92f824305ea1bc421786cd0f72249c6698c9f188217e495a49278d520bdc17584cf0556497c12186e50d9a08d43e48cc318c23742068cd3d124e0342354c3e71b861b2c36689d51422011450e86d90bfa0bac372823505ea1bc421787b9132e263c17b82f91b2237446ef86a926b60a4c14e939504ea323c64a87cb19251aa64c784c71bbe0bd4378842f0f721b9417b82eb05f20a3c14c82650f364e546d782750ee21aa467d8653189128763658dd494231b2c6ea8a019ba2263c3348f3f1b69275636589d51baa46bc17b82eb048610bc4cb86e50d9a08d436586f50c4a263c4ea8dd115e64d146da49d585ee0bac12186cb0dca1bd431286cd046a10bc4cb8465087a374236cc0450db20a6493e498f885e376a493c927172d2636231812288bf117c09146a98cd21aa467c8cf712161f0c57b48f7855a0aac626835b18a521f615682ab13aa0ab4155835506ce312a3bfc6091b491b6602292a88ca3128c6da45c98ca22d422b1c40509823f32217c6c5085d13362668ab6892b13d4866442f885e1b1c6e1442f8dea1bc417b82f51f7e0f9c89584db1426274c14287bb00b205fc32286bf0cce017c24f8ddf1ba237346dd8d9908ba12dc99d926f115d0f9e0458d9084f3158426f411d8b920f4407d87bb0dde14e208dc11d22d1) (ReplayFast.packedGroup 6 0x1c64311437f84ba4a5a1bdce6f1caa051477743739d4609847644369895a1444230842681ab167406a85a286cf43948b2435ba5de3ada1a3c86b1dc9088625b933a83873dac2ec8f66829308840e1814d0292395a19dc4a122ea3d7217cc013002e14bc279848708850ba63f3869685bf15c48f942d38e5a153a15ac673095e10aa14bc0df13d2488a148c4bf1e890a363aa87110fb61e6a121c59b207106b650e81ad104908f632c85748443070c724814f1d11087e3ad87a083873a045408ec4837315cc26c8bcc833f0f0c1e0808482a31fac11b406d80da2eba08bc55b01a742bc2e0406d8e26356438b8d050e2a350c3888d650dbe1d143a3806d1706034c69781c3069a0dc41ad8373197234545f383bf068e0ffc14b8c2d035231b40cf81f30c49034e38b8d0500da2e0c18787151a8602cc3888d6506ce35442bf87d305f101b63a287171a0a1c546a187111aca15146a88d47022e30b416f88cb110e01b4697830b07620d9c06981b907bd01b638a8d430e2e341408b8c2d0e2235943a28d510afe15146a386fb033e149c05b8be705be230c43b862d119216cc2e7872b05461c4c6ac815119d60eec10f806d05d232e410c829718d9087e18682b518da3b1c14b821e822f1d143a387131ab21c5c68287151a861c446b286fb022e088469783c303a221a41a6823d061a2afa11ec06d143a32e41c88be684431c546a181170a8a351c275872b0e2235943a28d510afe1c5c68282a30e26356437d830b06ce034c3288de7143a3b3c65c8be7070a073468a8751039624643008fb0822f03cc2a28d470e2235946a8857f0e8e1c5c68286fb10ce22fc11091bf17ce028c0e68116843f0dec5798cb883871c5c68287131ab235943838b8301660c3c15f8867100622fc49e8d510afe140c3bd8681053632e20cfc0e901de2e0c2a28d4682a31dac34b86e10e2605441488c6c82a33564682823303e60544751828d0031054632791631abd034e19781bd1aa21f4c6b240cd8d3e2c5a064cd631a5e0c5c5c88d05019224ac4c880d30642087c65c8151069a44246ac819f1aca0db41aa8be71a2a033447982d311ae1b7c63681ed0cb208f48718cea833f0c841a691091ab20c5c8778b0524962f9c63681ed06a619645714151843e32e45c88d0501a60c846b180c9124a20d46978d5104861c74877839917ce067c16b81c31a86028c2c081508487087c65c8d63172234140648925121234bc6a887d51aca1fb437e8ecf06fe0e5c68a8be70b0a122a10fc0d31ac62e4468280c9125e221c6978d510faa0c5c10f82430fda3b3c5c98be7070234541d683dc8487087c8778b94843f0dac1b48d6521de2f9a069cae71aa234bc5c181c91ac62e4468280c9125e221c49690bd0faa0c7c069820319720b7418b834d06d60f246b28c2d0e3a03a44b882d681a72e44682831f1aa234bc5c181c91ac6032449788870faa0b741a690ab0e46155a064cd2f1aa21f5418b8b0315fe3c946a180d31706072439f86ff1ab20cec63687f1063e081406480d7043e090a19dc3170e7e1bfc6ac86fd1aca1d0c36a86d10e460aac39286531abe1cc48f385f319d647941d7907d040e0f8c0758cb910fe351c3ff84ed20862c8c37c40d39a5e0c5c6a887d51e4a350c0cf80d318da2e2c65c80f11ab20d3418b873f0e861b4437e86531aca357c1c191e71a2a0cec67540d39a5e0c5c3ea8f251a86034c3f88d590dfe1cfa5c8cd631aa234bc3ea92391a5e2e446a84b9597ce2e4e0e182dc972324bc4438d6317221f540e582dc97231f5418b834d06c60d941b3834f19722f9c6b28d151082460c6758c2d037248e44978b8d910e2bda5c5cf2501e2350c6ac820722310f261b583c91ac92dd625c9292969703ac3124b238eb634521e4c35106d234545f3812982520f2418a4b218e1a0af2582c39919812bde1d783e295e7429468a4ae798da018c5c14ae3847a34544208cea957f0a746364abb8e262eba557c5110b412a9e38a86968d63494c3584087a19e021a550c0b70162257a39dc73b0e7d2a4e08480149503052c0a68e4e8c8b2f243228411006129f623284a7230129d601f866d04ba2c82500c07b193127de50089f694e71ccc9674a71890e475a535c0891cc5285e50b80991ebd15ae2b587590b49297e28892fa94a341bc89092d094831e9c261822b8c6608ac4354a39a33249e428392188a1b1434586928688831ccc3988440946b35f46bf87d11a71287605b82be94230cac19685549403280465687c3195528063e587c719b127de66e8caf0fa2336a4f4d36501b5275602184ad0a3e2f1a339d1130ce5263e336825d0d0d09ae1358f268f271e0c3c989d8927f11dc34143378ab61dbc19b48f78e3a0b5a05fc0930aba13f4845888b1122413440e9061017d0836305820c91af0334907423d843208f243ed2d702fe007c03f485d894e109a3fdc45716411dfe2ad869a8ef3100c24e93028e971274384c5d70ab6137a37bc28f20d9143e252876f25d646a21c8c39107fd120e2418e7e849309247a74099813201040b282cb0a1e038237ac4cb0ade125a375c6eb18261f345fe46eb8f961f5460046e5879a068236cc05d0c7e111236bc49d14d6138a2cbc4db0b2d1b4e336825f1575165e2cb859b1461026e04d93668d5335546ff469b80de4cda168c70105a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c0f98fc1070a0ab4246840b090a2d042a285d90bce3f0c7c381cd0b990e161a8854707090d464c2840b003600b458a829706a126de208840b136d27a60278411081627a450ac7130c4527a6017801b0ed6268614c821086cf00bc00d89a106ce1dac10949b78e2618aa4d0c33d1476013c540433d92e2013c205802f00361e8c38887990eb60e6c1ce89b713d2084c4d0833d0f8628ba19ec39b073a00bc00d871113d2084c205833d0f86285219ec39b073a00bc00d871113d2084c1a6840b06161c345198a8114362df44ed88351f823ed415e84a50cda217c34487ff12060cf483091869503102c3e14a3388163b6a4f4c4110816188a4d0c711009e1e643aa89710f460e7451f802f0816006c4d049b78e22013c3cc802f0f460e743aa82ad0816006c3e68a3f13433b6c5be9165274925c6166804f055a26844b889e9136226a43e987cd136e26ec38887550f3127a616689a113d20ab24f8c1b500f638b24b8c2cd13420ab44b889b113d31f544d44971859a268449e804f055a1044207872d13521f344dd894d82564864146493d891a11f42d143dd805e006c38c83dc92330e3c831490980c62612479c15902b60ffc7a083bf24ed232683684928dab26dc4d887cf13510b3636a804f08163b6476d802f00360a6c14e82cd041e4e948a08a2e917f3b6c3b78ed48f874e9476d46d5809e0ab4205802f00363b6c14e829b10b2276c36a876b06522aec0de9165106a28ec3b88fb88dab102c14d804f10b23b6414e8a370daa1f0c51f8745882210343a247c3809e0a7414d840b10b2276c15684110f8628ec76c8659070228ba43bca0b15fa2d5496a8a94859b1044205802f0036189c31182cd04150806100887716921f0c5a048778f921f3c5b848678e36148235bc411081a1adc6f4485380c6259a41ad3a703de07c45454385870a2bf2312c62516e21f345a047a18f42200e5b487d516811fc65b687c716d11f9e1e88f368fb71f3c56547a18fa21f4c59d479393021f444b3477b83562af23a8caf5044a27c23a2c6b30c811d0e208840d15a608944f54721882210345a6822513fd19762338afc8ca32b6c57087c5159518963e987c716911806397875513b1172656b864b159d149e5aa87d31661122e185865088a311442e48aee88a31934312435181663d42100cb6916da1f1459d404f8d96122c34a85270402122c34a8699081a10443618641009e0ab420586f708a219cc32e8fdf06a218043908a1f0fa228ea390c411081e1d0c55a8adb06c61f2c54a872116e11d0e208840f06e20dac3e18a77153e2b84390c721216518063008a368cbb1b5432e86530c0119ce2f98a0a8c032da41b58ad688a31b2c0118485052a41b4339860108a11976205840d1fb618cc7f0420189161a5434c86cb081a104436186410816008c242874314ba1d1432e906d04011d1615690e5053a161232ec40b081a280c37b8b5d0cba1c1a37bc411081600bc00d86f68e870ab4208840b005e006c14982950b0a1bde8b287130c51122e20684110d861904156867309161bdc14d869d15a62d843e98b348def103420886c30c8219cc2458b4d0d96102c3f186f70c722d7432b870788ce2bd237bca33169a102c017801b1406083c0f88e988ce7102c76c448b8d961b0c247847d09161a8414c83c10dee114432a89fe89171b2c027869d0ce6122a37bc40b081a193432786d188ce27c2339c40b005e006c206820f08ce06ac31c8aef0c4b192c57c448b88161894517848b1d7d1896205840d0c9a192c327846715f22df44f84367805e006c1b342019ffa3f4c13a8f2c809f0ab420582011c0e013c3618e08809f102c2068e030e5e1cb41828731091a1214016863316ba2d9436587c30f961e9c5b08ad31c0a0fc41be83950baa002c02742018816008c24286cb0d861894339829320da08042288ed88b0b16145b04451881610347688ead1dba1b4471a4201881a102c228840b081a0802339c40b081a1b2c0d5867288a33b442288ed28ce709a4247847d02561e4c350840b082218a43898721081a1b0c32086cb08ce19ca36aca371466194c4ed46d1a2da1a7e33882750c660a42339ca2313e22be453d8af50ca607bc751462584d2123c23e812b0f261a8420684110d861904365834d0cfe102c017801b03da149c8b2860108ce288c4f88af915ea098c10d865310a60b9c9d84601881610340d545f393d61f44503458596ba1f44569457588663fb2293c2ad08161034872829d08ce06ac55e8af90fa22bf2281c08b1c69122e74c825b1d591006246802d039a4dc21efca870f9a2a6a1c2c06913090ab62058edf070a102c2068f151e221b2c233840d201e0e141ef82ad08221004361864115ea18cc1dd902088030eec80f4385855a3a4c011840108163b7c33f840d070910060448a131c890f7e2068eec87bb1c7410843c18046121437b43bb811e3a4a1aac72305b50d461dd835106aa28ea1ddca1f06be2b6a1c8c391143e0d5c53b439186a20d3c50a42ad88163b7c1e0849b07760e442058401004612142068f111dda12d4233894d011639140409059142605fc7858ebd1e2e0ab473d43c9811639121e0c3911df10eee1c8840b081a40242298fee87230e4420686c70d960e121c8c40b1dbd0e167768f111e2e411c78a40bf8286128401e80be8703) (ReplayFast.packedGroup 6 0x80c09d82d9003600b406c82cd08fa102c4c28a95037602bc1b28f5b1e920e8c1728b4f148a0e1216cc76b052f0ab41a987a106a6080c16c829705590b661a9839906ce0b641a882ab0e3a18021b3c20506a70b341568ad706a60b3456b83990256180438c871d159e0d9c32c864b0e850b66101813b003600b416c857487330ab416683978e162b1a1a9c7db15b50b6602782d904060b3415682ab0e3a18041cb82ab0e3a180420587cb15720d4c75f82ab0e3a1804205839905961f0c51f4367840604ec00d802d06ce15d607085150ae917ce39787550b0b04ac4ec4575840604ec00d802d01c21c6c166804f055a1e643aa870b072d0d9e10182cd009e102c207835114ee0c4438183670f460d348a189250c5a28744338ac086cf0ab4166820302560d9c1cbcae10f922b2a1b3c7550e5e04ec246847d13b21c6c2cf4351855a1044205840f0f960d4438d85210e161cbc3aa812b10410d46101804f08160d9c3d1839706a2149e1138203027612340168385026e2d3c1724397881639421c2c40b03490d9e101813b07f10d4658c80b715350b6638e875b07061e6a14bc13b091a11f4205801b005a1c2c59d872f0eaa04ac4ec871b0e3a167c0708b1115221604136c0b71ec1080e14b826d009e0ab4208840b0406188c38c87a08407080c16c802f0036268410942058f420ab2101c29705b209b44b882cd009e0ab4205802f0036151476d82030ce608143e887710fe21d142c28207230a2d443278fde840f10442059044840b0ab414b82cd009e25c41368545040619cc16c840b16d20d9c1038b550cb23b62101c04f08160ab414b897104da151476d82d9040a080c1c287d116a21a0451b433d8822102c50a4297805e0b6414b801b13d2459214bc297091a11f45be864c85b30a5c4b88527067a488c0b282d8867b149c1368971009e0ab420583970fa2151419e83508a8b0ab41cd8574872f149c1368971009e0ab41cb85450aeb1c7479e870a872f102c1cb87c3146d1516156804f059a2da4136852712e2235c3c9854500c617ca2a2c40b1db62da42ba868110c9149e2a28527055a1e841364527855a09b42a28971052e1c2c397859b0a4e1044207812b24321d043ea8a91100607cc0fa863910cb0a6451b48038e1611f42058fb907b20d3c7c38ab122522b423a0c12b055a1c2c397875513b21bec8a58a871676295c3a089fb03e619640b9474182561cbc3aa89d90df610442068225166a192c1858741124a18b46f3829914551c2e3858b490f962cea385c7d50f9a2db231cc9fb0faa281a2a2c26d009e0ab42a287110c721c2c14682370e1b27ec3e68a0e8e171cb414b8411081e1bc609592188c7315143888971052e149c2fe826d009e0ab420586390de237b43cd839d106918e6388872d0822102c207921913b20a343ad83df03e63ee41a78aab0c271f3455c45458a4e17f4309863910ee151414b4639852e123423e85470b39184e293826d055a1f4c3098a87081607cc74c461384da0ab43e9829713f61516246847d0c99149e1368297009e0ab42a28575136e149a2bac40b0c4e2d543e88b508a8b1044205838125fa140659887d516a10e06208840f0e5a26dc59887cd129a2d62136c04f08160e043138381052e15ec4b882cd055a1044207840d159e04ac2ba8adb0b362b2c560870b04da27ac1128b7d15a62b5c2e487c915c21cbc90c861314ee450c28081f50532287a136c2cd159e15d456d804f08163b6c0958381052e25c4208840f04da0e7431c9219106a37ba136c2cd12e20a5c2ba8adb0b362b043858acb070215ec3098a7703e609b456b86590a8909b62058381059a15d456d8acb0c2629dc0f98fb9009e1c443cd875b153e09b41c84613859a013c156871d24461e6c56b87550f922b822bac2cd055a15d42f8c7db15ad15d6166804f08163b6c3408a1f055a1dc41c089710aea0a644f545758aea102c7dc922303e629da2bac40b1db615d474c438192e200bc1c0801b0c2646141a682cd159e0a5c027848d08fa102c76d863914ee084c386839d0be22b5c326c2370e2a167231cc39b072e2b6c3408a1e8c270b341c08acf009e0ab4205863915b61c1476d87710d02287c3268ad70be2080c4f586591fbd17c656781ed082200bc00d840d14ee08448a7822510ca2b4c475864b0be2184a326c63907020a5c246847d005e006c2ce8715057208dc108463987020a5c2bd8971059a166c5658ac1059a2b3c0f6802f0036193456b86392665193638582cd009e0ab43e48ae10eaa1d143cd8ad30e3a192c53b85458a02450a1c0c297009e10442058381009e102c246847d082241dc2ce429792e20b34027840b005e006c14b854515b61e8c1cd839d0c9a0b342a28adb009e1e8c1ce8a81143d15d634081f3143e0e5c53b4297852e1516156804f081622fa14bc971009e102c017801b052e15143d1839b073a15d4326cb27042515d602787a3073a0ab420587c3146e1f545154545852e0e1640182ac86cf013c208840b005e006c107904504150d463e18a3a867b0e5c46b82991212282a14bc971067a0d9c4f48297072e488a14bc9e9152a0e1411b804f136e2d54205801b005a1c5458a8545130a0d4414b80b31eca18247b145458822102c206854d0a8a089457e8b2916c219342ba4385952a013c4db8b550816)) (q (ReplayFast.packedGroup 6 0x28ea29ec0e9052a2b6a1a8c56906a1149e24891308a4b058c9154337894a0cda27dc45714e913ae20786f48903129436942af880a0aba20ac4a523510ae639182b887d70dac61243a389924d0a1ccc1cf0a490e362548ac2870b129c816437980ae2d7a174c71105d10dc626986d886db0f143ef40698ed201a2002c073221d0006000800486cf096c30e436189423fd21a9c4c325590d4637785de861f12848b742e780ae288216cc48121f5030e0d480c2859b130c2af423d894a2a5a104c40509f508065a28b5a80db01a4036411d8116390207fca0b00ce2bf2036c40b081a1b1c0d5865c80d30ab407f806900da0804397812b023a082411e86c7092508f603482ad00da080439780ff023a04ac1048295078a46ec1a682cd053a104420583cb0f721b7c16c87cf13f62aac5158a57048e42941f588790d960b9c311823d16610b66156806d00d203fc100811d052a0f148dd82cd091a11f40168a3714c62ac40838247071a1b542d181370f3d047603482ad00da0a7416c87cf023a260216cc9fb00c625d2166c29b00d10b060118485052a232214bc2651d9108260118485064e465a102c06300ce25aa059c83513fe278c0fa89da80db01a407f80d9055a123423e801b090a00b4102820905660a5c5a4806d0a9a151c4c485410b3a2c6406f80b30b9615fc7a585e11ed90a5e14a847d00461214836829709ce124a14bc3c50816103434b84670dbe1b1c3dc420980d20694027802f00360a7414d87e3041e1dac8a38a8a840b01a407f829508fa008c242844909ce23220a8c21904362972034c0e9009e08240d2826d159e259c0a8841515821c5411b806882a303a41048acb04da259c0a8848d08fa2af42a3859d038e0812104c0e90be20ab20a8c0e9055a1dac2f840ff82a21dac074815101fe2b2c13681a904120812136c1a5159e013c2a58ac1082a153455e420594ee0694567804f003600b44b382051582037c2bf841501662af42a08f6f158a182c5a542058e2a151c102420981d203fc0a8848d08fa16742a587150a8e259c102c237157a01a603489ea8407061c29a41c987e2432a07fc12b07e20fa40a883290e5a0364246847d005e006c011802d034a0a6c14a829d0fc6083c32482030392073c1028745219608c409c830701fe14f406f859d02d9081651f8a9b06e24aaa0e4c48d08fa006c01685a3217207248658a3f13760dd495541c9891a00b409b82050391080e0a881a507e200bc14d829d0c92006c10787e307d207440e98151091a11f400d802d0266075c2d190810a96081407081c9a55612cc4c94151855a123401681510f9e07241f483f1040625d414d829503a2074c5158a57135204cc840808d1555080e15681510f9e080c0e44205840a264c1b08a1a840b0dd41af899c84070a7403189fa83930ab40a887cf01d22b2a0a8c0e915ae05440748ad707e203645b689b105360a5451b8a6321960234558415183a6260414e811d80c6281a06cc2ad0f4a03641004107952200bc00d829b052a0a7451b820b14c6281c0f782471d2903ae18e83bf06f20ffa06cc7a5055a123423e801b090a00b406c811d0a9a151c4c2854116821dac58a859d1652172c54a80df0b6203ac059830f12363db446585e7020d04760d280d9023a2bf206cc1a5055a1f14598874f055a1f143d28727009e123423e840b00361214016870501b215342a389750a821dac584859d163a172c54380df09d602cc0e48f711ede1e9c3b78aa90d863dd206cc2ad0f8a03641018aeb1612152c38a897502a201a44fd4203855a1f14027841515d50726151860b0bfe1b6c16040d98f4a036415640e9855a0f5407487a501b103a615687a1034a03a45a080e916e21d145b087290ed62a54151830b023a2bf42a38b15040608dc2a0854d0dbe2ca44c28cbf01d607245348c69075e08744f64203952a2d54017801b14160844493411d8ed62d54027802f0036112420a8b150e2a08dc108887681d30ab43e9820501d2189435d86df046e080a074c20501d20ab43e9804f082210343128a57023a0ebc58e872b041243943b58237044a2cc45438715166a0a8c1858b09043a1054575854d12ea03ac8ee4209855a080c31240e9840a0ab43e9862514ae272c074820384122cc40d2c1a5040508262fe89fb005e006c3b5874504222a1c4938b3481d30ebc15687d3009e104420690e50ed608dc1128b31150e1c5459a82a306162c24394821d082a2bac2a68975100203a48294203a1ca1bda0d2c699067902de208840d0ea102be5508a7f015e25ba027c2ad059a02dc02780d98c4a1942027c1a5052e1cb4208840f0de20a5c38880d9040604ec027848d081600b43cd875b026e06ee7288ebf028639aa0d2c2970e220364101813b009e123c23e840b090a1e8c3cc89f90349036616c8297040604ec00d802d01b102de14b876b052e080c09d801b005a02dc06cd25701c102de16680d9016e29dc56d8297040604ec02782ad0822102c207893d04120e8c85987151582161c13640d9852e1c442f940b7852e080c09d804f091a11f4205801b005a0b6406c854b0b4a03841a882030276006c16c802d052e03642a580e108fa12342d2840b152a2c5405b8f610b022d0206cc1bb040604ec16c801b005a036449e804f08160d4676d820306da102c2938ad48377) (ReplayFast.packedGroup 6 0x2bc016848d00d20a6c14a9307026e0054208840f13462a945138a4f019f023412383f11b5648643cf40af819e03540578069072a0054584859b0f461b2c16040d581aa01a41ca801501c21b2c36387e906da1e8c2cd8b1881c302bc16040d5815e01a41ca80d50b3605ac3f4871b01c228141ca848d055a090c47987c90eb60ca40838ab081ab01a400a80cf055a1f241748b10819f1fa403440b3819e1c6c07040af80d2074c00a80af0e3625bc14e80b2815f01a43f482ad0256074c00a8601015e03845848b190f922c445be80d481c3102c207859b0a4103564b780b380c627d2057c0690fd20e54208840b005e006c2068161130e1e8c34a80af04260a7405986c30d960ba4751864108ce10f2057c02f0036446c14e820e802b01a401782a5046602bc38e838f13ba446c18e801501aa05843f489870f461a5407140d5854a08cc0578069002a0c7488d838f0e3a0aac247848d08fa1044205802f005212143f4891901d60e6417f829b24ee2b7431180e2802b01a405789dd09ea006c01680db002a2a4c17e87e9123102be15284f500d2123400d802d01aa0fe407080af01e603d41119379029103d63f4804f09fa08cc017801b052a265407a8233005e006c1be8393133a082c1de8993048e3eda079c0af00d21fa400d84f5005a035407083f9054a070c0e88177069a0df41c982e901e5074616b8aa28387070c0a4417782ee01a20e1c233005e006c1c9820b077a392a057c0af00d21fa427a80d507f20fc40bbc6cb0f4502be03487e9009e13d406a83f900360a94119802f015e13f41f880f5930e082c1de8e9e815f006c27a802d01aa03841fc82a500d2008c24280f5135205dc040817f03a212cc1c980ae81eb01a400d84f5005a035407083f9054a05dc03487e9055a008c82c8e570bc6070a06ac0690fd203d40348395005a035419381d310d20ffc1df84e081ab01a41528233081600bc00d8023090a09dc14a829b20da082c1de84930d96189c751914101a909de0e7848500460204152806900c62554119802f00360a5414d895b04160ef403d8e2e82ef08cc017801b0536082c1de909a81eb01a43f4801b005a13d406f81d3064e01a41ca82a5091e123423e84110052008c242804f10d20ffc479808105fe0bd40b58add05360ef400d802d09ea037c1528233005e082c152847d0822102c242840d09261b1c27386410a9a189c751912d04c502be1de80ae81e70a9403483bd015e00bc119801b0416008c242802d133226744c989b1052a0a8c1868725229e41b44ca80f510be03cc1da824705c6215c4c5827702ee3e12057c01b09ea00b407080af00c62542057c233005e006c10580af1c950ef6119802f0036082c208840b01660c6e38c86950c5507be0f6841108162a440f981ef16a228dc38c8fe285773a9c12d8eba854b0a740348411081e0a94507872f0eaa0db409586b305761be45018aed0e321c4438e892313fe281c4f1864b22850aee35187550e5e1044207812b22961acc37c89df14061c64388821d13fe247450342a580d20a9415d89fa81e70f0c07989ae85af008c242829520d90aee3e482e9140d0a9603487e90559098e5a88653169908c6205840d08ce1dea10cc06312f905ce59d817314ad081e1df834481ab03544ff41f180c607cc4af41c79596295c4f889ca81f7103c20680fb0a7107165b685b116750546228872115ea195c5ae40ff81fe07140e38aca81ff259c0e5897480db255c1f1406980da0a7403486c90d9a1f0414c848500460a4c836840b081a03fc0f684670356124c5118abd15fa06a41b582dd110622144028855091629ec1038aef0d02098a07fc06d053a01a436486cd0532102c31380e98816103423381ab14462bbc8a387c280d303a40348ada81ab018c4bc406d80da01a406a80f18d9a102c20681ab0da1035603680690d92102c06a81ed0c4e01b4034840d0d9a06ac2338aef01b20396205840d08ce189c0d582bb15dd0356078806d00d21044205840d0d921b3406a820720ee490413283c101ca03fc4718a3c81ff39040458ef481cb123423e859c81ab0354206841100da01a4362864101e21f04017801b041e0a3c0a880ff169a2d4437e80e481ff1034208806d00d21b1432080f1005e006c107828f02a20354366840b0e0a03640d58467238a2be206ac40d082201b403486c50c821b34364847d01e21234205802f00361fac3f0833d0422083c191871704ca0a3c16b80d501fe036477e88e31e1903fe03487c116622b3c5ac8b4d14b6072c18983bd15ee1a948a640f180da01a4208840b081a3a8c06c86c50d921b343208627169a19542338aee81b3193c32d84110816103436286cd0c821c1a036c06d16d2282c07f854d121101b650580f100da036453482190f821044205840d0d8a1b248fc86230c4e2d8437d81ed01cb194c57d40d980da03c4205802f00361b2414782070416189a036c0e915b60a540748adb01b22dc41e2872f01e2282c18d87250822102c017802314d201b410c83cb0f722ad436f82a5076a18a414d874503da49041188b6125f2194c072893b276103c60788a690a7a03a456d829b14162d5432c86ff147607c40b9453d9416102c206806715fa1b3423340f1941603c410d86b716c103c65aa8a0b0cb214f43e080f1125626449d881f1051e))) (q (q (ReplayFast.packedGroup 6 0x1be41ef875b069e184c036402fa446151200dc0290822123c0118015005a02bc242847d00d204ac56e87c1005e006c05983dd0c020e5c19e9332816700a4208848f0046005401680af090a11f4034812b15ba1f04017801b04660a645be80b70a8a1c64109404f805a0054057802300d2123c23e8411005e006c2078029090a02cc2cd804f01fe072c0da90ef02562a1c4e5921915ba04a455580e113f60a6405b8a2b0e32084c955404f816600b400a80af004601a4247847d0822103c01484850256486456e8e81004601a4017801b02c2013c2178b7d067a0a34386821107be0e040f98e96809f3b2c3e0804f00d200541cb8755076e21b428040b3825601a4011848d08fa167c38d8015005a18041cb8b7d0a96151c102870c805b008c0348411081e0ab43c787870efa033c09586010df200b42cd80b31b661234242899f0e5a1ccc2bd80d501d20d940728dce81d326c44cc89bb134a0c5c38185b10e75039654d85b1150503565438365135102ce0df81cb135100b601183f9055a03940678069091a1214399830505fe1cb4397899f005a2a1c5848b49163a2cec185923905a2248c4e587ff0252073455581a1069e1d32016c2ad0e5e1ccc07280cf004615ec03481cb005a0c5c06a892d125e239444385ed01662cb41d983e28167072c2d885b313ae04a407d83e2805b1234242899f0e5e1cb417f8733005a2db459280b30b6204a418a917b1bd5039607280d981b2469a072c06900461df43c3858481b3005407f802300d21df4208859b03be04ac6d18820819f01a4011877d0f0e1e3c208840f05561be417988f7019e14548d340cf891a11f487785ee80a31d4c1dc87a500a21eac07589c481672a440598ab0819b119c2ab40b386162db41a7914910fe22348a280510b52071407989d0804701a4208840d0166033401186fb0e321c4438e80d9055a1b143ee80ce81b308cc00a80690f820e5c8a5829f130e0d341c380d903960c4c3ea8ce3152207bc4b640d995ae2b3c1eb8a7680470334059812b002a01a430080d9055a0e5c0d28015055a03941cb823300d200bc00d8029004600b4206876b037a0844177832f0c8a03a40f88ea281d3193c10c40e5959e1f345ac40d9825601a430084110816103436286c90fca188c067c641019e036413140cf881a104436286410d9a102c067821b08ce06ac57a40cf8d921b343e080150816103453281a90462119c0d580e5160607b44b440cd8256005403480cd0c0202dc4f5870d019d02de09580690c020054208840b081a0a4c5be8225072e0ab436686c90c461ad4205840d08ce06ac0a88b03016e29343528f0e819b00540348411005e006c20687190e221c740668acf13d629dc14c8225143e084c56981f50b923a8a066c0690e3a1c4437d80b30396033454889e30faa0c5c39f8293125e2e3452140cd80d21c440668639019f03c415640cd861602cc0e580690e3a1c4438c82990526033415687d50a0228dc0838a631bce0ebc41240cd805e0a6403487190e3a006c10986cd0d9203a2059c01500d21044017801b081a2b2c066816b01fe06fc4d4812921de02cc5558a8701c227ec14c8b7d044a28ac59d80cf166a1c64598821303ea192c75140e1802a2b2c03480e1019e1f941978234819f00545658b3b019e48bc48b40e196121c3c38c871101c22cc20b5c015159601a40b58a8700da1bec38c8711166205cc4fd80e183e603820b9c299052628ac52b83af02ed038659d8659108605cc1478a2a80db0054565830b025601a4208840f0c022d241d980e10df21d6c555834f07b6220c40281c100da0ab41cb8b7d034a27ec59881f31641070634e86951456379c598416b82560054034871d0c020704364816a838304ac034871d0c020054565806d02d70ab43b5839680db04ac3008b4907661044205840d0f821b143f286230c822cec598806d16690386565841108161cc439680af166a2cec15683170d9203841f140cd802a2b2c0348023090a02044e581b5076205ac3ad80cd038e210414981c10e3a0e0c85a821e838327ec515812b082200bc00d840f150e082c1de81771b4e1bec37c40cd80d21d6c00a8acb13960ec40da848500460204205802f0036076c0ee8389016643bc5848a870e1e05dc5158299051e1a74066821114ae28045984177861610442058363038105ae00a8acb13960ec40da80690822102c0b5834d02ee076c0ee839d073602cc5158a8716120c2c38781c187b6220c4028de7057a2cc40f6831a82ef00b42468139002a2b2c4e581b5090a008c04080691c5a071c731914b02f61744745416b805a123409c816b069249dc4d4416b9556005456589cb076201a40ed81dd080202cc87780a316122a1c387830b069e209415f410795220d8c51b40d5816648e439f870114fd01b618b806d01a903ee1d983ad157103d6136885313d503ce07d8b2481d716a407d808c81c3220c47480d50c462cc206ac6ff0c961cf2067c01500d217cc1cb40af8e5a1cbc1cb408d958a16c4570401580d21fa405780690256005438d860105360a5498380cf01aa26ec51f8a6f011a2ae206ac0cf00d20ab43e482e9019e01a414d8295260e02bc4d88ab1146e298c046c1c112f60232067c0af005a1234034829b052a4c1c09b812b0822103c4d48a2b14ae033c55540158256) (ReplayFast.packedGroup 6 0x11c2150c06f05410eb622d897686030c0445c4399898e403210dc1092006131479841a781f2069a063c21b018e10ba072c4a101c90e5e1868ee08193353469587cb01910e4e0578f9c8723332c65487c719910e3e7718e53028a39b21c4c4f101f50e0e77285dd1dc10dde359843c81f703ec29c43678d661112078c0f106ce0ddc8088fa085bf15bc16f438189a60dc41bec44106ad03c60788a2d1f490dde2f085d91f3d0d9e2f485e50bba3e9a1b2c76b046e0062099c17f02650d8e2eb8f0a86af4314886830686930d64761421786923b0a07bc0f7006104c60988439042e304206ec51b01b90d3e51a8e011af61f1c69a42d185a23b0a1a4ceef029e3952168c2d11ddd0cf619e8c9d07d634041ab8d0a867b0f5467f8c9c81e34094078433b88b6422a193c541088d0c763b28344863706343da85ce800320f440d8000841b083462e403d829e00f206cc49d01b1083663c87c718f502ce01f81e3041a0cd405943178a4616f218ac15f25ed0c4e0a79360856b47442308013003a0ad2188c55d028e0b5a186c08b1c6d0c16372808085ff4e4c74d42f589fa0cea174c6c51c89042625b84bb1e65025602082cb02be042404a42e78bb2156c01e42e391da088201ec4fd007a0c3a16dc55b029e1b5a03dc07b26d10b5e24e877314a644da169c08f015d0746039803b03c60cd412d81c701260742168c1471cdd0aae25882db0e461e442d241a3896211e40b081110582145415591a708ce068c5b184231eed0b069958479022214543c59102811b05fc04642bf89f213fc48842bd82be412a15cc077012e00c2156c07721ea03ca154c47505cd0a9e0b08111008a12b428f936d1386469c5b18015192d0a96142887c8473044411c42a384b23ca214cc11125150a4690c83a8851b09948c6427b8596057c8c942778dd62f72136c507239d09ae28f8015142d098e3ba86050d050956718912b1d69090e0ab88ee847b41443d985f88473146496d42318596057c8c980dd005613d495e826a844b157496c422382aa0d0409a41f183e239d210fc2751d65087624d849d1da9086e00b91b28433462444c41ad8cee06b2108c6750bf5081e0a0855d047908168798426838712c428a8de1038507d63c78aae83e7127c24e8efe83e327f472d41ef8cce03ca0f2c15f12b902f627a80bc83a728a407941d18fea11dc8fd41cb807613a20e3c143012601c40f183350fe620b47a640bf817e49a405d41c5866a22d20e1cb13038344f447792cc837f21ac89c8660836f27cc0dad2e72239068626b81a0835b15c407941a58ae640da0d0c5710cf603ca0bbc56709b203ca0b9d1230b3905ae01d836682a347fc59e413f8f223ffa05bc259267d01b6039806d016d04a627a8336823704fc1bb410780e215f207fc457212103ae02980ea802b00542b540fd802a1ac207cc01501f1018600a806081f7005407e40f5802a1d62079c015092d00c600a8030809f171c02740f18bca3eb2075c2750ce20a42074c25b1f6501a601f806881cb45d420b40e1918e2cda06cc55b0bae1642065c473253102ce41b884704a902be06580af1cfa39fc1438e8c815f02bc26e84930a0a284c00f828509b6021404180751b46032c24f8e85096a114c2028fbf1cfe19b40598e89095a2dbc2888bb30c322c348a98a2909e6148c8b380d5908a4f42067c01516de12b426d8075085610a430c85970a1902ce33680731b46127c7df874b1d1643840ca82411cc64a64740826526a102be26e84930a0a02bc6ce8da1019619fc0458e85009a12d422984051d0602cc0678e7d163e1834449888b107a213c44b8f8922ce39fc24180730cda078c9d081e50fde08e407680b6819f02cc74184dd0926284c0108013050a136c04280831b46127c7df80cf1d02099474686c50d520eec2ee8e8b251a4382067ce7f0cda097c3fd8e8c819713742498e8f0d86141205bc1e304ba19b413d929e816700e474140af8d461374282408d82a61ea2036c2a705521fba034c4a30cda078c82f88931116213c437811b0fdd01463d48fbb0aee081a027c0150ebe494c3dd402f88c646f2016ccc51986193c61c40298e660b4a011c4a3257d006e1b281ac802b0054034801b00520ab43f28ad7002a006c01482ad019e29dc381831100d2008c3be8787159615ec2468411081e1214206812b0fba1be457087330e62267c562808d15a6383c06c873f0866248c4968abd111a23942a480510bda0fe454f81b702522712014c0150036008c0348411081e1f04057812b243200b41cb8ad70eaa18048a583b70e361c745248acf158229dc01489eb0cb207cc0654029803600543e08069025600b41cb86010822008c057840f24321d541db8acf0e3a29dc56b914b149200a4565857b081a089456985c9043a450c491892d15da239448e86a30fce29e436789c50b5213740db85ea805b1f0400a801b00d22df407a402980460054034848f08fa104401484850f160ab4057812b15b9006e011801500d2123423e802d009e0d34095801b0b3e1c6c3008397057201b200dc0290822123c0118015005a02bc242847d00d2013c0958add069a1f0400d802f00da0e5c0598299020e0e4486587d5155502ce034914b002a4dca036c0290822123c0118015005a02bc242847d00d2013c1ec812b15ba0d342078711051a)) (q (ReplayFast.packedGroup 6 0x19c487384070d923bb41b787a7167a18d440f85c104de09cc077852902e201fc042829f1196004c2448873207a1ce411b8b3883cb079416984dd072e114c202808b0cd212e424e8e3f091a21ac2f185d711320f2471e88c7020e0ff471582cf1c66120471841e5893a0c34229808b1c8238fc24685e30d920f22051d0bb0559014623880a300a20f0423880a3050a0f5c028c12b03ca014409991d30cde3c2425b894b02e2476c75d8e790422032c72f8ecd021e209a099c133057a3baa16dc0730c050af622984051d7608f6039866d0c05014602891d31e12252c0b891db1e2639e410890c91cbd08462eb84b711c2148c0eac461237901467758453096a01440228ddd1e2612bc4dc861f04ce107427a89ad1cbe4b8c82b85170a12084478486a10df20b6c3c18ecc80a30144099d2e31e11014602885d7096e3bac2298f131cf23aec0998ecd06220af2099cea703c600dc2eb84b7009a114c202849d026605c40ea88b109c50756038882b002240cc04883e31cbd04ce1f88ea703c600dc6ee804d08a61014985813305024782099c26907e201c414f917d1f5e0754458815f0022024c72f40519dd63c4c229817f261637742ad85d7096e08f476681330502014472f814f05ae44847de8f1680a327cc02841339bba08f4766817f0ab6175c25b808500fe121c00f813302760b5c15ec6c91e2d08f60bf930b07e209a49a4917d24120a7a112c4b70bae41aa0f2c12b2416274c895817f047a079414b845d044a3b946e78eb51ce612d479480cb04ca3b1a112c9d302fe482c24e84b70bae156c7d788b1115e233c46382bd04ca10941128eab07d23b02212ce67090239a215ec9d302fe020c90584db224e122c6df8d9b0cce49ba14bc9d302fe482c7738e751d6e374c25a80cb052e3ca20f2c12b047a274c0bf81711426007c89582890106482c15e838903ca3a841438eb483cb01c422e85d71f5e22c4467882b044a40cc1f581e51d550fae22e8faf115e1274336828715123a6a0f2cdab1c9a27cc0f243899cca0a1c73342bd825608f44e9817f14260124009801f24163a8c124cee71cea3adc6e98405096a032c85084251d920af472d423d8d863c3422e89d302fe05c4509801f22560a24041920b0d863ba473b8dd71e0e12d489085d7047a1b1478a423d87120c444588ecb105607948198e5c8147022c051413589ae08f423084408137088c04f8f5f04ca15cc09a809b169d028e23884b305c604ac71f86c31c82117424e80a308a238f42ad8faf1162092471b840507d5092626e86c31c8211742308249076b426c1438e30849338f47d788b1118e233c3618e41093a0114718866d0d8a0f243b783370bb61a0a051c6c31c820ed42d4823d1c6e12d42258e2b014638a408888271c66032c12a40a39c56013425a84050d86390417485a9093a028c01a91a504aa1574038866d222222b447e88330ff20924344444b896a135c22e893122ee0f24291844b071112ee132905a85d31dbc174423d88c20dc426985331fae0c6c31e9121047a23c2259c4dd0925125e26a80590a6e14cc18240cb84be032a245cf29050a4682238c12b092e140c0478e83096612742ad848b1da2114c238849d081d12364358fe524c9122e0478e830cde3ab433885d709723b6422e848b091a04ec1fd8ede892f3b74281808f1d06125c75644b3a5c63b5a24bc073093a1374361920b22563b6c7688ed7035619b420284b50e110c9e13384d500b219bc838909707ee090408782c71e320cc41938122891f476c9189096891b474c02c84d5240a3b5a245c49d23a6476c4a58ed71cd605c49478fae890b1d94079447d8ae63f9a23bc47f0f6111ce12c8a8c881b12dc2064471916242c475643638bc60d8a237c55d1ce5115e31e86be807f183401f4451897612dc71e44398c0e0bd2219c8670e364cba217c6070cd21de207bc443240603da211c4ad08de46da167c18302aa076a06ec2cf01b90b6e2eb82da882315742ad8f7e881f175c932440d89763ce2205c81723291006888888a87ff11ec243852487f311548b340fb8aae155427680fa87d7441c71843e9880a441a1f1c15f12c1060637191f4826b060419f813487bf12947774349873e0d2200bc02b002d0e9e2fe83a687bb118484b83691e32048a16cc67905b10f6e480888f1bfd0f5e84b82d287ab00dc00043c587d20bdc83742bb85763b321d9c5150765034e2b0817501a50f060478e90838f135402c87a7096e177445781c70d5a22a4137862f1366170c223422d845a111a18bc4d500b22dea0e3c4d500b2177426187a7116e22bc3568913115218bc59e844708ee0c5a000c2b704b615840e3833502863d344188001105901460a9805103a90546338827502a203a2171c08b1c8503fe22b82e301fd0efe263817b22fe486c03e413582aa04d210ed387043a3b4a1dac08b1b290c7618e908100ee03ca027c487009d0e2624e913684c7129413141cb80e6072a065c4a5019501460a98050845712fc115436189360ed2002c4bf00090c060388360802f005c1c44225894a089207fc49b01fd0bde17b8300821312d4084413f896204fa108c61704210ef628a930c877712c456e42b5856a13ba1dcc12b0f010ede39584f6807f00fc82e43b588b61aa2002c40500090d862018360876749b449a43af84ba) (q (ReplayFast.packedGroup 6 0x39ea189c4b90ac24ee475e85dd125105ae7518e5b1d6e39d40b58ec885ff3b1c72c8ea11d6a05ac739424d8cca3a6c01b8ee70476144480c89cd20d2394c7368ec1056e3abc17f81e323ee4ee206ac2d302560c7406a8f131bba3bac24f824d273e4b8c28889cd1e124f441a28e78849b3c3c7898ea7050e3aea06ac12b063a12b41898b6f054e4b8c28889cd042a2ecc224861901aa3ae47868ee91bae39747838e7700e619c44358633080a013458680350ac2024c44c88a11e8626fc008813b048a093409240d58a22085422489cd09ba04ac971849f0cd20ce406a834d10d6123411588990b5a231c8588dab27a10d366e98e7527a20d1693788fc81ab19a47828dcf01aa21aa19cc4ad0a222ecc30c8215139a04ac97182a716de36fc7728e531cda2c349e88561137e23f409d8163209a00cc4308f4c86274b8c80c89cd06263c347748ea51cba39dc4358405009a024c44c81cb1d710c4e4e690190972127c19c8405009a0c4c1a28ea31cb639d401b856101263f2c75b4345809a114c334849f240212341158e650b5a01c405443399d363b9c1438eae863b13747718f011dfa002c18e92e31df63acc92a83218d923c0a18ec86b113e244c26e800b08a607cc77f848d0cd2466c115826f248e3bec2d680051d6503de0fe800301ed084e25c902a81ef0f7407b41e59d424a7c75a40f781ee3bfc4a181e508c2084c09141e5a3a6250a07bc4d500b201d426e8f0101863a248ed90971d660c7474f804508c2079407b431d850e3bf20fec003025607f418e8a2501160c8426e8e371c863904202804d0cca124c7178fc5233e38a47198e3102d627347154321893e022c26e8e371b2a390c3348321213638fc4358899118e4f4a190ce37240238fa18ec00303fa022c7bd8e3a862b060c94441fd800607f451284dd062a127c0458e431c7a38dc229804d0926273471580710ac202a471f43158116390c71e8e411c6e114c3648e3f079217743d3848d08da08aa0fec40d000613740958315144a124c04582e31c7a19a423082151c5e2d9c71483690bfa26ac0098511095a127c4e680291c5638cc13090c111fa2404930883b001e07f218ac08b144a390428889ab08c20da417c83148053058c0148a3916c6405a18cd0750c761e341d243158c2a186c28884af005244fc87942259e221774782420587ea1e241d241e58086118428c81231e3210b20d8c6e115c904d6257867720ae0812046c17f21463e4404640d984ea2cf2051c79906820e7a02dc1350361014622080a2800711c4028805b000604ac06c8315044a1184556808f1d1639fc03986711d1a11740f242638ec61212112c461237a148c091862f155a1a8c2bd91db212e252c13781710426098c976890b121e20ac46d82251cb240cc7394263929605c48ed84b904c6175c7834213a12e476c26a807522c21af4109431588c2048c35184dd00861464864842d062a3c642dd43158cde045418a42d7893a499215ac39f02db0c840ef40d98972023c84b826f08c22ab4091862f01b23a0473f938b1d1619c42ad921111b2237442489130c1e4bb473e8b331d1d0366230812309aa425c13e8059079a49b41ab857b23b644841fb80d902da077a131cf071cee238472e42138af242b2051c4af0c36028a0a7c3450ec60c7206cc461008614648f3842c80b71374249805b0006084c25c808b1c661ddc71884810196240c7159061213a38f406c813b029e254c714421380b6000c25c86a30256022c7208e3f1c6612bc22e81b121da38f471485d70ab6053c16b807f8d92391202dc4dd092601fc001805b063106c623084d123a214cc7eb844100260174839864308561bb423f931d0b9606343dc931f2242259202dc4610cd219fc35180730116365471f845d050e38bc0228265036239140f28e3d09a247447eb920300ba016c8398213041e0f8423b842a83cb175c574860283631a8c26e87c10d9d01fe001812b0632118435180730ce204742578b33011636547178e3f056a08ec22e8e3d0c0627bc36490791c8a1ef43d38b008007137409581e500fe030c057800303624b8c13182bc86273c149008ea084c7114c202866900e6180c7828ec710d6211424041b189ba030c0578ee71d8211740d892e31dc906c67d788b1118e1204757400383ca1374095807f018602bc3348003080a12e424e92e303620c341318f051ce621ac083889884c7114c202849d0bae180c24680711ce906c69718453080a127403986031e0a373c002827308dd000e26e812b03ca01fc06180af0cd212e4773845d1b7e127497182731dca39b420885d71f5e01c426f88b1119e231c40c882b04c63abc203800d0812000c73680710bae36f46dc83f1069a12742bd83eb04ca08e4729838f20663d3c2c8841506660ce43b483a112220acc4408ac9036202e2186cdab04e70fc40bf934926164484935801f16a501fe03f821109ba002c9718273057b114c24e8eb71d6a0ab62eb848c84e7114c202827308a6127424686c906c509ce33880730c063c12108c45309ba002c24e8f0d091a175c9718f0680ff3ba41698ee708ba4b8c03f8ec11d5e3b947d788b1119e22bc2ad85d7097212747aa8e6d0d923bb416b83130276254c729407fa5c63abc13483f11dce3b947d788af115222dc489855b0bae36f46dc84b9093a) (ReplayFast.packedGroup 6 0x116424d84dd2136183482f920d033a224c12c87ad11fe058c1f88b6b0d061da498785a0821306fc71b40f9811619a424d8e3f0c0e37fc44988ff0d061da4995408da5c602ba03fc0591296125c182844720f603e2024c55d222100f6000803d0d8600e422c849b025601fc14284db011e284c9058085015e05c40c4817f031604240248dd71dd23c1c73b84b50bae156c4148e5d011a106c4458897115249bc7c485c10cce4ada046c0550bfa0aa48a3404989b60a14042818b02fe482c22c80491bfe181c44788b31f5e3b9475a8e73096a01cc336855d0ef1012626d8285010a05fc50980490026007c9058249052e3a8a03fc4dd092600f4361800108b2100c0458a251c8201fc71e823d1c6101fe361808b1c82289424d85a905d238fc6ff8607112623fc341866d04a900f6000845908261374095813300fe023c0e181bb07823c046ee92e3270a3c242eb855b1e1e07bc23381fd1cf209cc766808d007907f62eb84590b1a397c08888271d763b3418883351e2e0ff441f81dd07ce343a0f7d2e31e12377401c84590936476c4a581710d924e6c78b832701fe3a9a01ec03d1cbd06ee04784590936100c25c81ef037602bc02c84d5212e39fc13780730ce2180c74592c124a218bc731855d1ead06ee22c849b08064b8c0fe91db042201cc33882310376222c845824d011a04441f893488377225c43581ba849b396c1568e588463180c77241fd893607f410882311ce639b473a855b000908c6338807309ba104c23384b90072116424d84030aba041c180886f113222c4445841909ea08c400291671cb6148c08885508463103c7724211857a3aba0fec4b908b2126c20186c906c60b5c45888af10b606ec8459041042219c408381fc842349b474a83271c9907ce19a93b5104507be22c849b0826100c26e8e891dfa07bc77d8eb303e639c48ed817f1dc6119c985848d0c6600143238c2883e719c477d92f3115e088419041efa3a6491c771826f0c66484c75941c388b2126c2018f131dfe3a3c25c82111dd2474c8ed8f071cee3ae42eb855b00e24b920ddc35b1e0901fe09980010072116424d84dd011641fc1718a2505d6390403f86c90792178c8f791511c5222c4020811110b6106411884f50f5a3dcc1888e2a80ff289417184dd0116116424d909b1c7e410444788b322a201fa099c001025606ec0e1808f015e07bc0998f0083df02bc0008459080604ac33481f325c607bc12686031f5e01cc458885b211607f4186808d1c9909369718dcf1ce609cc75a8ec7011a120472c8901111e422a0f7c669097211640f741f380023b8c8238efc8387137404582e3072e06fe8238e3e8377000422c84030376023c0df8f0107824e7c75d91d300e6180c78441bf88b2100c33481bf038607cc0fe91db1d160b6c73f41fd9ce60b6c73341f38cd212e40f7c40300e21574301842f1e09070e201805923a649440e18e63151e37fa0dfc6690936100c0df888b0b7d070e8e98e8c837f3a248e991db1df64bcc73841bb8002116420184dd05d6022c83f82e3144a19a40dd8e3d0c0601cc71841bba13a38ac038855d085e38fa08ec4ad04d503660b18ac281ab055c0c1915f26122912027c67101b1000e38c86f30f3500060008003009e3b5406a93c909ba1b0c76d849f054a482c8958e6b1da206ac76b80710ac2101425a8ead0cda137c2ee86c51dbd035600080030a06013e06a811d24160b4c3618a130026020c2568511236e271c02784910cf644942ce81630e321b143cd404f8512274c256828509b601d48a986bf0d8a013a0adc51f095a15b40ad89d50ac904764a181098d863bfc0f9920b13a644ac771817f1df6101425a84531ce23acc03885610cda137c2ee86c51e05035626e812b01aa124c361811d093e289428889cd037604240458d951c7a38dc71584050ac206fc718866d222223f49e841bf9c7e13741da41bb939a144426e86c3023a127c25685a90ace3f1486c8ac30276058c0458e371c5638a412a8e33080a0134336825f03a2426c0228b6f084624e447e817101ef4134423934a81ab137424984dd0256134c51284ad0d86022c71f845d1ef62d9c4d5846106d214447148013008a0be41b889e50052111484d85370f5a3d648c7823b056e483c8be8c4e8003000c095800101ee03520b5c4b109aa01d42b3813f2576471c0d680f32176066c13687b881ef3b549e48edd1db205ac76d84b101ee3b5c0df8ed11d5a49540dd41bf9b6e080473585610cde425c4a583f7022a3ab4137817121262dac3388e511d7e024c19a81271062244c59e81bb8d923b7a07bc07509b2159c0f780f682d73b6425c8db7093e19a407b8ed7040239ac038856114b23b44337894b07ee0454756909303be2dac14381bb07ce3afc74c91e9066a09044b1806313cd03de8e9845f1da21e9411540d58002140a019c5150582058499584790c224dac088912516c64ba43b581c30aa60eec349843b0bf5000600181fd01ee04ac18e80d505a6199409580331dd63a9c202803725c6144480c89cd1e1241a472f8e791d9a000475d40338cca04ac1268405009a4b8c2889019139a41a417f816b00663a5436492551d5100ce435889d11b6227c3fb8899109218cc2888453095a1374403823b020206fc33185fd0e6a1b2421385530066148c1898e6724aa))))) (q (q (q (ReplayFast.packedGroup 6 0x43e0bd92ae820b211c88240ff84be3aca07dc25f21d1038e0b2828c81b70bf491440d582ca047205ec105131d01ee826884700f6093a057cf271bca40d2047c90701170cd4092407f8a3e05840db402b82c2424c28a81112032010430880db03ae25cc01583c3034d00f60b182690f2e49cc5b5911920d100ce3d791c6802320545954001802200f4000812b0066023c26e807f0d86022c057803908b2126c209840308ce1b2405e8ddd1dd63c247878f17009a08842ee80ff115e3a9c75d81a304ce01cc72f8201196239e4049926304961fba05ec4dd0d8601fc20184130936022c057888908b2119c36484b1058202f406a80e326f63c82071c0e3009a123445d85dd113239ec75e85612161038e26e8eaf1dda0e0c73680730ce209e206acdd31d6e089410080730ce209e473a40bd8072116424d84031d6a3c2c7828e591dca373c05e80d501c601cc338804d091a18cc10087c904ce227c4508f431ce61fdc04991f10ff2091465b40e3868e3c1206acf051dca472475040bd9d6a3c147728671045502361409154811701fc36184590936100c04586c9017a252c0b8909704fa016426a83cd0d8649b48ed866f224203541fb81df027602347848ecd1cbe3aec78b8e790442158404981c4811b1b0c9c284d524da12c403a808d1d6a3b1c7398e590126208c2ac80f3077205ca046c08d1d7a39840718e7a81171b0c24d86c9011602f67458e911d2602360e38220811702f480c407f811e0234361926d02d500ce008803d000204ac045808f0826137401980af00fe119c03a845909363c1c7748dd71e1a080473b856102123c4c50980830512428400980211d7244845b580fb1d964204196833516ee018c62a4109800a3ae203fc07f006602bc22c849b0806042425b810f023e0a9436281331bfe0d8444585dd1cf64a8475e4133896e39d475b822500e2158433684de823f100c7878ddd273e37fc100888b24c239e2087c10f040236fc8238dd2821f19a425b803908b2126c209840309ba043c8238e5b1cea01c42b0926f01262dd410488ad1116089444c88330832459c27a85b3235a43440a18dac821f126c2018e6d1dce498c4458dfe821300e47828ee51b9e411c7848eb50cda13ec3fd82a31d4101fe01980af02c2406428a811108f2424c5b191a7058e0f12019c03300fe3a3c26a805924da126c201924f241619bc935894b04260bbc1fb912102e2077c09d8f071cba39dc75c8f1301c719c4957407f806601fc05e8e8e80ff00cc03f8e8f09aa0164927920b0cde49ac17780d51d963c1c7528e5d1cee3ae48fe8f1280ff00cc03f40d582c613549368a5080ff406474740338936100c019807f01aa3a2c74684b71bfe0d8490590971126222c1e08e7f04de244c88885ad1655035626a805924da126c201924f241619bc935894b270a0bbc1fb912102e2077c5b5813b01aa397c9cf8e79255e3c2206ac03908b219a406a80e31cce39d439b8e6881c7126c201807124c63e4c4458dff1cb5035675a8f050e6e3b1a03fc041017a0ecc90584d500ea01fa05ec51500b249b4337926b02c2043c17781b48067135401c84590936100c019920b212e493c33780bd04de19a48a3934108360454449888b16d6213c1b981e525e60e2205ec49b08064e147538e791e12417c2b0809988023aea045c08f002200f4000803908b204ac04592e3015e368c74780590cbe482c84b894b222a49441e086690132035414780bc81ab425c26c923523ce4b0205ece491cc639fc740834302ce097c0a18bb0813339fc6d1828f058e0104105927b03d217f458d825f1d02059404c83ed0521022e008800102564b8c019c03908b202bc747920b1f163a44241929a8023004401e800109ba04ac04584931c7a36546c98d8f08a200e422c849b080602f472086c30962390c71f86c91c8a08843d385dd116222bc246885b115238dc20c841b006613d42ff8e29225238ac0388561059a207c2e082bf11860b5205ece3d08a238fc1b085dd1c8a02f43628e42807f08ec130803e817b38f42288e3f06c2177472283fd1bfe224c47f888b0072181c6ca84590936100c26e8669268a411c9798133264a09641cb8e2b0ed215b40ab817d207642142d081df07f611d423d91210a7e4314116829e807f0adc01f40b380e615848b84011817a00f400084dd0256022c24984dd1c821b0c72184b10ace00e422c849b0826100c8cf8e3f016638dc233804d239221ac319909b1132227c450826710b61fdc4068419083613d42fe91cf141244a42ce91f1234a38ac3c880710022155c0f08101022a01ac11980e2816713743618e3f233e38cc72184b11b2a1344718867101aa38ac059909b238e4aec364818d030e0f2407cc7b908ea05a40d640b38476096c05940bd89ba124c07c8001007a00e424d84dd01160b8c71f86071bfe224c44888ff103a0424718866d1e7e1a0c12c825f0ed21eb493a816307e22dac16792fb1c5249cc08091a5017904260458e3f0b52137484d84fb04a903e626e8493000200f40458109011603e471486690072116424d84dd1c7e181c6ff9345023e224c44882590f5a23fc40e816307e22dac34182cf02021da48d283a925f602f615980bc823f19a401c86071bfe4d14449888b11fe4134341837506be4aec84e81711c56469408f41338cd2) (ReplayFast.packedGroup 6 0xfc4051838116a60cfc14183d3003e0d9a051c26507e248d41618621014649ca058c5d90ede156c262806f00920e9c86640ad8d8609340be82010d8a156c01380a7246607f425280530982101403782310bb21dbc11e866d220e444405690cd101222644668449082a169c0df80b1016a062402440ad8ede17642ad84a500a61304202806f0cda444486688cd09ea105405680b51f9607142e985fd0091065e3369111226505f601380a7139a084a092c6570fad04762b98196819b01e4260821a812b058428a838c80d33b2473a80cb1d6d009e36380a700d2009c4fe86c3038632841268249012a071430680cd04da0474109877702fa08f208ec6c3049a07141368261022211e428a932b24461da42ab8449256103360538875004d025601380a700d227f412481bb0d8609340e18111047a19b406682130aba0254136828904be0cd4092889502890256095815f07e2025425d81d9031a11d2066c0410222058423c925b0a2a4b740da801f04fe08fc84786c50ed618fc06640698386100c36180a7004e0804650824d098a0474124856100d209b403c802b051247a411e4069823a092410084c50d8609346508027014e04440af804b034a084c8b982310ede06ac0e2823d0c1a00e4201806900ce0dfa0d5c04124ea0994165827b164e4ae20c3c66d0479047610084c50d8609346508403004e029c088806f02a6061c13681a50426156c3bb883f0462176408e81c504c206fc22d92b0823b1b0c12680411ee6047411e41a580f200aa0c3c0970d860934650811104f6071411e825d03c60eb40df417d866a0eba0a2c2e50499030620184a11f1d02fe2df8efe814f0224363824a80931dfc18840278d861b1c0e186c7049a1b1c01381fc8067113c77340278d8e030426b8033009214cc013817d213a0c6c0c380bf2116224483084fd094607bc2ae81451052164c0b8876f014e07920c3d09d0a6615ec224845b0882247c6e881ef224243142ae81450aa21554508871f0e920c8c0f290c70ede4c9c17a417d8a6605f404481e9030e398c2ae8145105210e40b8876f014e07aa024c0c1006606ac02481d72116222c44b84d7129e148c8bb81a5017f15ec124827d0aba02fa0d2d08b1122418427e84a303de15741234049a116222c44b80890946100c1c981e90982253c2918049030f128c845889311fe181c0d281eb05f219b40f04033839210fc10985330636427401384d70946159c01992bb133e05c40c381bf1bfe181c09588931116448418388ff209a08c412483f701262dac0ef826d02761dc449f8120839310fc0eb821309ae128c01c8403009601bc2b381bf1bfe181c449888b047a072447f880f112e19b4124894f0126148c3f785cd02e24654122868685cb37fc0df4191832214d2060c6c701810b660448e888183030410040bf817e1dbc21c4247828a3de405f40c1818213142518403037e37fc44582130ab60c4a060c6c7048e04ac060820082fb116c04481e88183075c21f81bf047a37fc449883d1116181c0dd84c50946100c3369261049203040ab82e9038a0b646ff888b098a128c201866d24c20924888855902ae05f4060889311fe181c26981bb0d8a419407d868304b209b43b483f125f649cc653851305860b941a086f926b2115a123c6c7086206fc2338201047a37fc4458897129e203c44988ff089e130425184030cda44442db85ab0b721b146a8919520ca0b941238d0e8627444411e431191fa0be2024c1e10092398a177c66d05dd08263b8877704110c36371932e8137060c095809a8617182411d825d20a90bfe0af916a85f31dbc34142e1918a0b8217bc0770ada03ca177c25f0ee24b0a175c60905d3097434542e39dca0cdc77642db806e00d472542d78282092216ac57b00020932169c94509010b46304803704760dfa034c25d00d10ad61f782b480370c2c00d42cf80724e8a012c2ef05ed005e012801680db211c036406980e201a2166c669273d033e02280ce80370ec400d41c9862a060c6d881c913790b1e065826c8583129415042238aee088a04dc57301362d3a15fc94525390af677292011e0d0ab6250903e85531654235858e854b0f2c23e42a38c0e128c463885b264a105c3b49356852f096c0f1839882d305a42e64291a6521f9c1b681da800300041ef428d80020d22144c00105a1085e0008216850f00047c0427d80020dea13cc001075509ce000901c84db0004761426b8002370212ac0011ded093e0008dc4849b000477a424b80023a1a124c0011cdd08f60008eb08463000477c422d8002386a112c001200908860008f688427000477742118002404a104c001202908060008ef083fb000472a41ef80023e0a0f5c0011f4907a60008fa283cb000480d41e180023e320ebc0011dc1071e0008e0c838b000474e41c380023b4a0dfc0011de506ee0008dc6836f000471c40b78ee24cf405b87d8835b168c53c8d50834f354453c8d4e833b181c0ce41a390b63adc0b5c27502d506762018669094637fc449888b11fe21bc99285592659062e268856701e500fe251803e8313193c03541278ac205ec7ee8001012604840938143066648fc7614173800204ec0ab8e6f012605ec7ee886282d7131c408890b00fa2cac0b887a5137905a63f385ca826707ac018411f82b20a3208ec66d0929)) (q (ReplayFast.packedGroup 6 0x97412683f124e60c6414687690f1a0ccc11882570f4e1764426884f20c2236c438858b1392062c56f870f003502460aa8160807703a4136815503c60424338827500d20804003857b00de11a416a821d246607f401d804b014a04941288399109605c43f98223012202ac5a987bf04d21b245df87a704610496159804b0076078c3388275000e01bc12c81a501560fc43f9828d10964a8a052c57b043a012c91981fd00760b5423480e904da078c0348201021206442c18589037e1b2411d82310f4e013c485890d121e20e40e5880b11f207ec052812500d50646025815504ea001c0c881a5840209641f88319037e1b2411d82310f4e2f141498bac832305540f18161873205c41f881da81d3078c084867103da01a410084c700de009c074884b10a220ec06081c3246607f401d82b703ee08ec0df4147a06620bc40980ee8243181c9924109800e0952077c04b00f903b6250909881cb231c99240bb832208f2034c43f00b701a402d800704aa02ec12489fd03fa42740eb8053014606fa05dc06900b602ec11e855d0232001c12a84c70942100c2bd806f04ea19c418088ad03fa2144088882704da0a240f940bb88b606fa034c4cb00b6128420180070b5201bc36580b100d237647758f0f1e2613042278dff0c0e222c8268897129e0ac4291863122ee39e42ae886f0cd60394766887507e202ec72f40e58aba1ddc0a380e5076e03bc076812080d3001c05886cb0096016c25080691dd23c340518e5d13fa39dc2ae810880d3131c00380b100b61284201866902c2411c22780691132216c083908b03e105867738dff0c0e224c47f929d0d9a3bb2034c669098e016c2659047089e253c29191771cea0c0472d887500d102c626584630a6629c498e85cb031a02c202dc161070a016c0b0418394b206fa0bec1bf08aa4a4411e405b800e095402d81be81d7074411e405b80be016c0eb84550c6603ac11e416182c2070a008c4c7002201f20b0c1b509563b6c0e080071dba36d423f847b0af63b640c18ed10a661ff40b085cb031a1bb40d2817c830719a424c806f14b208ac2ae87a51cd6060c13841c1800e3b7422484631db23b449488eac836b001c03781c309963b7402586cb1db6129433481c10892118c76c8ed1015206d411541c1a372070a0dac5590aba1e942e881831cd506ae2318fd6834b118c48f805d0996110429987fd0b960f443dc931f021625920d0d0fd0315064613a840b055d062e2ad9066831312ac8ea41878f2e0ef20c0d309251102d62549086803b247c00e80b482fb118c48f80131fae14cc2648441132e058498f91d912fe4702058c4631fae1324220812b0d9a02c20b0d0f7088504fe2f3834e823b06f42a580cc821b13f47ae88d3055103763348048819b12a42ce40c788ca4972061c13f217502d67eb891f212a062a058c921263d029e3348a40800729c436684a9042a14444df885d0b3a058c001403d807a09b2051d09f089a086204dc24b049a030c12a407b84aa002c0eb402784b60712003c027099a001a014c465160e21742ab85510026060438982351eb20bc41d18538802f2acc6468c79154e1f3462f40078d860934013812b014e005c02d80070492075c20284c100a600a410980010aba01ec0038249004e029c00b812b00b6075c02980290426130404d8007049207f401380a7002e04ac02d81d700a600a410980a3014e0fc4003824903fa024c01380170256016c0eb8053005209f4109855d0002130420281bf0376135c037804504ca08f43369107115a2264419812102e20fe4291831b0b9a07742b78571021a3d7c23a91ea805304ac02d81d7080a1b0c2568fc50a2243640fe80d9047a09b40e881c516de1b143cd80290461028e0e28563047900a60d981a0802f009c0148017000e029c109824904021314051809b0a321184021842d022243b4269815f04720f8c06e801f23da1b02051c201000e09240bd8017042607f413e9033209a233420a86c5046100a60538029004e033400b80070426000412481d7050e1014029807b80f6026e13680cb047901ee11c83e3038a024411e80371f9500a600b8007019a026a00bc0270256001c0538079095a1444014804308f243b408882a702c24b740e081f5002e442a014c0a7004e0804003824902f606fc28884ad02561b0c0fe807b09a611841b889ab06d2085400981c5088a00a411d863d1eb209b485b90eb0aae0adc2d081cd22fa305a03dc007014e009c1248201047a04ac0df81d708aa101401a804b0376144425680a304da050c1ea833504be071403d8b6f0d7223f42fe8619161a16743b48684814706ec28884ad0256297c0b1878516d626fc08085690616325c0e2409b842612940fe82490402075c13e817b080a061c9574007814e028c26b91770a46060c84e8027139a1b0c126821303ae001c22485431e76226446381dd07e209b4240823c800f2734003823d038a1b0c1268213126208c43b7800105a206fa003c4d7030615cc2e887b322ee14b42ea811d0322001c04d8f5f08ea432c9be81bf22be031c1bb40a38d86093436280a2815b20fc81d91208147029c013812b015a075c0df823104022734109876f08c2000411e866d05a2071405880a30276055420a82d304d9028e4e692330d86028c3d182171369028e23084d3139a) (q (ReplayFast.packedGroup 6 0x3bb47888053213e181c2269116816f02dc0608e50816f07f405b80091cad02de92680b71c95030601e80071cbe07f40048e57165e396c8238e52816f00f400380091cae07f472f8e5b165e4804729407d892219d433b86912631016e05b80c301e500f603e803d00123bfc254805b23aa3ba202dc07d1e1a001c0048eff007a016c0448e8f01824efc78940c19db602ae232800280fb1b2c01e403380663b6201ec05b049a002410984b1000e09540f6808904961b24118803d02e244f40fe807d040205ec3d382490ada055c84289cd26f606fc1558a790d2a070c136860b273101f601e81710d9200241098089049612c4003807d02ae4214894831507964c1c2e7853f03b101f601e81710012084c95d81d7080a022412581ed227a07f48cf826d009603ac124403d8d92002410980890496001c12a803d233e09b40258297047900f61008231047a002410980890496001c12a81ed02a200f202dc05b0156093411e8009042619940e184b10376001c12a805f0d9208c40df843f013e075c025807d0ace4c748e384d10406063407c407d8012084c0038255047a19c413a84c7096201e4100802b167a07f448a8173102e049c03e824902e2060484240ab8156016a05bc35109d5027604e853081571b2c78686cb000e3c4c0048eff165e3ba49268edb089a014c34f8eb8813f116c025869e803b118c00e405b838a1b2c75240498a4e172c2b8875d01e5003e7cb8f991f0d0026003808900920024748805b1e11002600780890092030404f80ab094a002405d876f016e003c252809f0112012405580c101761dbc004805b0d9a3c2a060ce8d00b63c1205dc3db024102ae741805b1dad012600784a5013e001c004806f0b5213142ad80ab1dba3b6433486cd1dbe1dbc3d385d901760122052c86f1146251c48580a48157156c262800f094a001c20180ab1e1e02646ff40ab8806156c262800f094a0024037866910de228c445890b1bfe030403b80aa8183003c20184a5098a01bc2ad866910de222c6ff82751d6d02b676e86331db1003e04f800f1db6002400784a10806001c78980890d9a3a3c78a805b1e0e156c0b08eb8813f00241c2800f013e3c1c004800f013e001c78984a70d9a475478a8ee91e1a495475c409f8012003c003809f015a02247488f0908ca15ec55b86cd09923c3c78b8eeb0ede176422a8d4f14f21e8c1f880c916fa06f4631811516fd02b61c28008813f00241c2800925e202b404f40b78d9a3a4a056c55b0cd212940048465094e01bc05b80c11512296405688cd0bfa1b3421381291e210306252800700123b9c74d86cd0c123bb43b787a70bb2037405dcb4714f22cfa05bc00908ca129c56c80450bfa10a427a80ad0d9a3bb415f82e2815b156c33484a5001201bc5448a5911fa4a74055c6cd1e21027e04f8ee51e0a11549488eb4813f4bc40044069894a15748788206801f1b2c004400d81123a42004c00d0012075c029800f00d2080408486c90462176404883be8037205c04f400d8012075c0348201001e05ec2ad810905aa02ea004c10900d20804007817b001a07f4263801b049a19a416a81190af609f49578009206620bc409809e801b042400d80690402003c0bd84c700f2124c0258111001a027e048807c801b0424126866905aa01a4100800f02f6131c40888131056041c46d800d0316218c118813b107d006e11e80690402003c0bd8109098e01bc13a8671003607f486481c30182205c077401b821209d40348201001e05ec2638146801f10fc124801b001e071203bc6691679003e08480e5049a19a416a8069040201bc00781c308062304030c88b0289003e02280e50156042412682d5016e09bc03b80690402156c0dd805f098e001c03c823d05da036c007826d02aa0994056828b08ea01840f3809f0c323d7c1a08204815b055417d80ac801f1ddc12f8481032e23f4007810481cb01a41008109037e0394092823c82c3131c037867125be013a072c57b043a070c03481bf0402042401c845b047a4bbc445908b083207f427a90a8816f02dc11e81bf00d20804084812503864bbc44580e505320cec0fe40e5821201a410081bf016e08f409281c3080615ec10e826d01ca1dcc074412596661b24230823124aa075a072c109016e08f433880690402156c03788c1119a03940e1812509ea13f485481fc824b01bc08484c7016e08f433880690402156c86685d901d31b2411840e58af648cc4dc8217138102de11e80690402156c0378109098e0b541268669016e21c447f82c1102e02ac1fe8275090209b40aa804b0d1a01f205bc24d01560ff43e082d5037e06a4034826b049e04242048407016e1dd43b687771222220416e823d04ea291a05bc403038610140eb84610012093410084c7016e03a411e827514aa292c3f285b514c201f432b80e5102102de05b80e98122299a05bc7dd012229b2055c0070d9d012643880491226237c052c6a70c961f5a048c275047900ee47f88df016d006e124823d03da01a4100855b0212131c003806f00f209d433881e301d209b40aa803b0122096412e801b049a0fc418c86c904621e9c027890b121e212445188db04ae29b454c818b06660bb40b887a9130502463388275098e3f24004809080370acc0f181090ce209d403482010ab6131c003806f04b2) (ReplayFast.packedGroup 6 0x1e9417084cb0ace016a058c0dd013e02540248897165e21ac055405f8096012406e809f249a01bc04a805301b6411c055401d8096012406e809f249a01bc2018095095200e407280530cd2128c6ff904700be222c05580b1003a4bcc02740cd8952167c1ca80cc80970124072805300960362072c6cb00910366363809e80970364055804b2402025206ec6c70091036606c806f01b602dc250804b009202543059041112623fc06e809f01ca014c94e86cd012103960c4804881bb1b0c02580d900de036c05b84a1012a4104449883d0c16014c174807881b72cbc02440d9a5e20122013c0270479032612d9220818f49b40e340c380ea05da060c14d042502fe03d86c3049901b633684810aba4aca001c00300d902de0018e3a8163000c71540ab800638da04fc0031c8502560018e3e8123000c72240898006365203cc0031c6101be0018e3480a7000c720404f800638f2025c0031c5d012600181b6807b000c6c8403b8c4210840e9402b829607f2014c24b049204f40fe40118f4e130c2f09390801b0f1c042400988c64602003c04901e5000e003800303ae00340be803c8007002400180070402012c01e800d238e4aec3d281710021001e0048003000e00a45978ee48053001c0068009000600f433f84311e0a411c15e8ed7249a3a82003c009001a00f40258029000e00ec097844d005500ee00480c70dcd001e00484a9007a031c8dc81c1001212a48dc8449005200f4025800d000e00ae58782a31131001e0d48009001a12a426586cd012a030402980392372112401e80070096159c33f802b262203640d980f301ea4dda015c009001a00f427a81a321fd00a601e8007001212a400e804b018e132c0068ee71da2116c151816b1d5d00360048003000e3c2412a84a9001a0074775400d807a001c0018f0904aa031c76e84a91e1e37fc44588970096132c2b384c1089e10d4044852324ba1b3474885cd0b963c5c0b4818d05224c4407e81cf0a8e14aa004c00700123c04004803d1d6609d477e800d00523b8a006c0090426000c77d800701620b62001c003007a0024006803b005604ac10981c316ce10fc0eb82a7007f06fc90081c48057000c00685a9001201e485f8ed500561b9a01dc00704aa42fc76e400d800616a4003800900f200ec780802b001900ee01e84a3080619a401d803f25e6222c0448dff1d1900fe01d800905b210fc00180b514d500ee01d8003022200f425185a9001201e401588751ce23bf47628153017620fc3b88f02807700f433484a30806000c2d4800900f24bcc4458dff00563bf200dc0231a1a43fa001c003007e002410980b70036055c4e681c3007a278401d826d0806001c12a8669098a01bc02780ab013e21c448980910d5502ae001803f0012084c05b801b02ae27340e1803d13c200ec136804f000e09542d480ab0ed202ec0df40ab807a002410989cd13c2070c0ab800704aa19a405583fd037e3cfc05d837506d62f72055c009042600f400382310ee235fc83a8f232511027e00482130036055c4e681c3007a278401d826d009e012c00382550b5e0042027c403007a001c12a86690cfe1e9c11883fd037e051479f80bb11160dd41b5869b0b5a2f7201dc1bf0012084c4e681c3007a37fc449803d000e09542d48913109e08f413a804f253e08c401d81c480bf181c894908509ea1da420f8d0d0241006e0048213007a001c33f801b0386017c136816303ea1b3a02fc01b038609240048213007a001c12a81431e5e06fc418882d107a226c43581d713560da402285fd038a0adc13081fe80370924025856102f600f40038255098a100c251801b054100460488010807f000c21f403b8012084c2b681bb00be001c12a83f302ba4a0c3c78265075226fc91581bf074a0b0c0e1847b20ea0cfc04f87ed03ae4314699402988aa2a72001c03d000e00240018f0100523b8c77e80a7007500a60018009099200a401e80071e02131401f821f165500fe00480071e021e9c01dc6cd1e0500a601e867f0012242c42d8ab7017e3b52001c6cd095202dc01e8007005200d478780031dba116c6ff80891126222c44a8e9111fe203c8268897101a2cbc7758f3b0b4e00ec753803f01562dac76680fb1d7502ae003803501123a4402581010a9201ac89482331cf205ec7979195028609bc4ac8ecc807f18bc291804b0b5200f4003867f00f229c401f8101022a0474035854f0466194c21e8d4d20ee16c437687b71ac500fe2a885550a261a5c11a81df0486077201dc03d1bfe2254406845b006a012c003823b007e01ac9908ecc800700f4003867f08ca000c0064029816e022402987a7007a19a4254804b006a00a406e844908c602ac0618ed91dce100c25180c901ca13d42a490ff01b62dac0ef88931d920a7414a803a81cb00f433480c90b3e15640b08eb681b700f42518403098a01bc06d40dd80a600a4597803500961e9c01e8669095213142d4800700de02ac53880c31db23b9c20184a3089e03242cf81ad09ea036e82490ff0b562292064c4c50276055c0878e748187131401e806f014e3b4425180bb033a1dc40b18ec0815700f47418e8d208e3a12014c5a9007a001c33f924d0a22119442e8b070052000c00991791d1a41cc05383a31d09014e01e867f1d2600d4597805301563b7a029c03d0946)))) (q (q (ReplayFast.packedGroup 6 0x133c07d8025025603945398307024215542ab84ed0a72016484b9203052a0a4c15c80d7066102066e5830702160cbc0824033853600ca032c295212d00be25286070176043472f402d82de05245f2806516e500660408ed0801f00742bd86cd0242036409584cf01f61b2c072802514fa1b1c3de802f001e436c18386dd0dd21cb493687990c4602443b78019052a0a7414d8c5115662a3411d8da680331dbc3968d3d069e181c2ec8e04801f00742bd86cd0d960064007898d212e06c48b1400f803a15ec36586cd00321e8c53e8b27246a0fb41868769023200bc09080e50d8e1ef406c84cf01f6009432380910a7202b406d800f005a179c1ce828f070e314400f8013209604dc1138577013e09da06dc4a50af6100c6ff80bb01d63bac4458ebb0ab612f4888402d801e1f0c2f3802c815b007436587a314fa0a4c195812918a2043c2194019803a00bc09086cd0d8e29f406c84a500320964147909701221dbc05693350d121a1433686071fa902b6480888f1bfe3b4476b8081814e3b7201ec0ad1da1006600e811905e600bc09080e50d9a1b1c3de8a7d01b2129409584cf01f61b2c012801920e6189c4c6847501221dbc0198113007a0b0c90e8a85010100f60938858806700742678025052a4be45428c508033007417987bd14fa1294267802500660a5414e92f907da0ca484b8019233a191c0488ab3007a335c3278cd0807b216405d82ba806700743de8a7d099e009401986e10e8e190c4c68091022604fc24182c924bd00ce00e82f30f7a29f40958033212e0a7c048823708ea044c09f84828067007453e84cf004a09bc149803d0c8e00cc0488113025a1dbc25280bb01b63a42048cedf1dda411c78b4033887a0d9401980911dbe116c91b8cb280671dbc08980330f8500f600e8a7d131a118c317803c825b216491a87c2807b129401e8f0b1d7a3c5c76f855b00e619b4261806d88063d5a01ec76f00663b5c0368edc8067116c3038d56805f00742bd812101ca1b343638a7d01b204ac26780fb0d9600946e98307023200cc4c6802f08c6425c8b185230dc21bb43cc8f111d1a3c147878ed90ede178401e8d4e82271dbc02d4033803a29f4019801d099e03ec012812b01ca036453e8dd3060e04642bd81210d9a1b1c3de86cb1e223a347828f0f1db21dbc5ab85e10ab619a43d38e5b16f635fc089810f0f4504a6195832d0aa5049e02581258176097c75d4121803a133c0ca8d5b037202143b082850d9a0f3a06cc0d9023b1b2c7864119803a05fc4a040d98d8e007436584cf023212a436680d9165e048208cc6cb023204743669028823b007436580e5023229f47fb845b204e3f643e0811d00de1ef47d490230bc21e9c92a8d5108c6402a090c2f70cce3c547748f1304561e9c783411d803a04ac36580e5099e0094052817f23b6274c4a0906f1c4e384c70f8dfb24aa3892088c1950221046636581191d1e007409584cf01f61b2c072802502fe375c4a44119803a133c36586cd0d8e01bc78a8eb91e263c1c2f3811880df01bc00e4119803a19c42ad87a724aa2dec02c8ee882230214142806e821f004c00f815922d5042678482bd1e09041e22a9244820b05240b7813081f7007402a818f010103e62fa867c81df130c25081a1139103ae772804d1e0a3bec7728ed71e120ab475040e5803a133c1408193010903761cd833081230f9406e80911f9d037699386091f8d003e0078f9a81b7179c09f854d041a018c5c48b870f8e2de206cc01d1ab622f4096801d277605740ca85730272136400690cb04e101d603a801c817b182405e82ea8147013405140c58dbe4dd205bc4651e3d02be131834a80d301c40344041897e01a2018c075099e03ca006c14f03260032015c01d014a1b2c06380b7049600c409d82d7134e00aa018d18b09b20164299844720f6029455693c7007212844cb862f089201d406c82670cbe1b2411885e712960654124855d211a0c3c0fe84f50a1601040578031041e082c8b28343018a0b7c8f986950d1e499c3b340d991f6071205bc01d0d9601ec052c0a5003902c625484cb0ace151c2a081690b3902ae0b182b48153129452c40a582564b8a04fc7110f31025626c80750ace144465a8a310e3246da048c6090c164002044c45b211901e649b8b8480df356c1e581b880db1e9c33484c30af6156c25285d90ede2d0c5a38d7f014a2c9c6ba405f833649c202ec1132369016e1c88cad0f9a3372029c33500d9013e6f18dcf1b7e029c6e9404b9d923b2c7668ec1208e3afa024c4d524da147200ec01d016e017c03c804f0ab6012402e806e8093016c055804d01ba027c00e80b701ca014c252804b00922b6404a91f90c66115457880a880f3012403c805d80b602ac06e809f01ca01740294079870a01ba02fc05b0156037404f80e500a60124232806f00bb411c04a405b8092016c978806e80b7016c024846300ba1b3402f405d8092118c06e809f01ca014c04a8669009606ac48f862f00ba24cc79f9073046611ca02fc04f01ba027c0728053003a02dc048876f0f4e17640d3405b80924bc4037845b012900f6261855b094a1dbc3d385bd11b2233c4639331066d007605888f500be0074025804901ba027c926806f012a12a401e8089165e116c05586c904ce18cc04880790ce2495411591f1009e) (ReplayFast.packedGroup 6 0x5603a8511095a06ec00b8b63137e00542b48c97007d005e336813b02c609b412f808b114221ac0df4011847a075c00282490ac212f4008807100160934095866d002e071480c80b50016093441b82eb037d005e1538239058e084a008c23d0386002c12689e1080a4444030400f84f209b41ec877104be046c07b887a801b0bc486a400b803a003410980050492002c05282010ac21b0c12a86c904621e9c2ec823d0ce2003c18b81d6801b00340eb823d001f002c05282010d860954364823124aa06fa006c075003a12c400282490016029410085610d86095426181bb0256135402c866f1296425c012823d07ee05c413786710d9208c43d386ab121e236c2e2828f00fa045429180f303be111c2cc90732491002e07486c300f6092c002824900e209543e0800d02e2002c1008f230bc2130c3d38011259607f446c882b047a4b1c338826d0d86095426190c9030e2d1c056400b803a01d43e086c300f6135412a800b0a6606fc01582130962159c003400d803a1b0c4a5807a800b0034040800f0d8601ec04b801d001a020400786c300f6095400b826d000a08c412583d9032a08042f08f2300ca1e9c69c400f801a003c0e18039037e116c0028231002e09b4126860705de08f2007c081003a005c002800d0256003c2568021004e01240218b6f00b6136c17b867b0f3606ec00e807509b615b45184043801a010c1254049895a14648974043801a07f40068035020606fc12681d7038a08f402684550615009e00e8021001a019a010c075003a003c256856d001a005c09584d516ce0bdc3338021009226e40fe8035003a09b40df81c5047a08ec15b80c9106e211c942860e80430074905800f0ada01ba007c01d00ea015c0c98005001a04ac00b80210d86003c01384af04da021c02184d521da11840ea814f02de2ccc2978051026a109c07983550a2e15dc3ce8bca80af00744a58043803a00340338020804f007407881b9032a0a92010c00d004e00841264027803a001400680f109b20442010c00d000a005c3d1826d0412015c021801d001a001400b826d049608243d182310376084c04d83d909b60a1450980831a6e03ec04280211e820c940cf92f90536082c01381ae810f03041254057803a085c0b788bd01e22ffa00bc01d013e021c142800d0d86136c040812b037606fc0eb824b049a08f402684550cda015c9e38039028a3cfc44a8259101a005c0fe810300d608cc012808526a60a7a00bc01d001a021c361824d00ae27840df8081278e181c11e866d000a08c40a2889311fe0be4109815d0ada02f40e2812b050a136c0dd801721f211d408f4057803a00340df80870d86093404f81d708aa013411e80810496015c0e28037017a0c2c000810302b607f202bc01d001a06ec132808702560a1426d80170146015c0428193114e11d49a840b58426000454440a3803a284c043409f803a482c043c01d013e06540b88087001a020400282310496095404d82010bc21e9c261823d00e619c405193c708064dec056c213043a045a051c01d04aa0804261823126f6084c230818b0246237431793ca813f00744a58086812f252c00e40878102003403dc07b0039020600e8005001a02940bf91db040208c40df81d713a608f492a825480df007403a84d513560da48a9804527590196032801c801f003c00e401ba4160072002c01d000a006c0bf8157139d019e33f80be802f007417882fd031e021a002c01d001a005c36286c9003602940bf91db07fa076c0a980051db608447868273044a028c110401b803a1b24362801a802f007400686c5002e0294556807a80b7007400dc00d0135005e00e800d0d921b1400b809b000b003400086c504260034002855b0401001600e91db001a075c0df8255000a08f200bc6c9001a0932007c0c7001608b2006c6cd003a006c78f8121001a003c06c812b0d960394267802514fa1b1c78187bd1dfa005c4c6894b212e0df43219073051e0a5437086ed246a1e64473921d0ed6034200dc01d001a003c06c812b099e03ec36580e5004a112423184650d8e01bc272805b1ba63bf418382f7016a057498a875701f244943b4923509ea0b3c75180191e1e3adc12e801a80b7007406c800f08c6119407286c700de1394006812b099e03ec3658025002e0bdc98a86670eae03e43b4867d0dd20c1c91a80190606128c8ef8dfe802f005c781402d9e063bf400bc0171e02411c771401780b63faa006c075003a005c26786cb0d8e139400687a301ea4ddc17b400d803a1b1c03780e50f7a005c232846301b2133c006808502fe00b40338f111d1a3c3c78287710bc22e3a033c0d908c611940378019094600e422480910c0e1dc417780bb1d75006676c8ed700323b7a02dcff3014e3fe2016c6cb0095003600b86c708ca118c365804b003a133c00b84e5001a0a5414786c700de03943de846508c6003c06c833d0ed600b48d8856d254e016c031c0911e21016e4fb834f04be24dc73f402d852a016c7814017803a003c06c84cf0d96039478f81210f461b1c7818ec50f7a005c0bf8085052a016a00bc01d01b2003c78f80e5099e03ec09086cb0f463c0c76287710d8e1ef40958025010229cc0168307012e4a5404f832d0ed61a5c02d8c510026037c00b806300ce2e0202dc771051e03fc02d409f803a)) (q (ReplayFast.packedGroup 6 0xc36382cd04de1b340528019000e100c2518063001e37fc449888b12260044772919b1e11003e0388f0f25c23c12006c01d0002000c01086cd0cfe1b1c09580a5099e00946289097010a007c009805502e200ac0188027003200a4011906f08ea003c084826100960bfc0ef813b02c60034016876f0bb203bc0178f0e8063007400084cf212e1b3400180210d8e04ac052802507ee00a48374027853e0964011c01d0056000484b80030d9a19fc36381df027600c45b5804b00c6000400186cd0d8e029400c84a308061dc400a80270cd2008c00888fc8063007400080030d9a425c36380a50032128c267808502e20034016876f002a143c077899a805b000400186cd0d8e0294016402b803a000426790970006029401086c70d9a04ac01291210053013c6ee4021803a133c046401b80ea1bbc37680a10265005676b8f0901763c12003c0051cda39e473a8669020d000e00080050d9a1b1c00380150036008400180190806128c013866909861e9c008888b1bfe3a3473a85e100e2034a013c4a30806001473c8f0f1dd615846ff84bd0131000e00e8001016e000a010c01d0036000c00086c70d9a3c4405b8090803700045978002802b000c0008b2f000e00043638f091e0a000c33f81091dca3a84823924d1dad00460028011002a39b40538e78802b49bc9798eea80233c1473a926f1dcd001e03a801d0002000c25486c70d9a04ac33f84cf004a001492e80c30332017c2b380b1133e11243338acd000e03f4183801105260a74120917d063e314484b801f002614ec06f9311071a0b6c0b387690f2a08bc8db8303002a128c99140159d063b7c01e80788023007400084cf004a017c09581990006159c4cf83070d9a497436380b10cfe002e03a801d0952133c2b3800724ba150c29d9311071a002c06680dc800700740008003242e000400186c700223c047718efd208e0e1476a4011801a0004363800500223a347878e751dce19a403884050081004600e800d0ede129400084cf0006017c0cc86c7025600140088d9b1cda39e4900845510d618cc3348e6511323d0c23a88c704de00cc90392be80230044748820711a2223c6ff83851db900462ae80710ede129452c80bb070a3b42006c0010d8e1b340028e7b1e2e3c4478190831dd9000e00086c70d9a001400a82cd002e000c008800d1cf63c5c78180710ac202a2006c4bd080a00140538e791d2201a47804003803a1b1c09584cf004a001402c894b212e0f34182800d243e46f46fc84e50005005e00086c70d9a00147398f0b1e123bec03884a50aba1dbc52c80bb1dca4bc476b40159e0a3a347878f111cea3bf41c58669098605d425293ab082900467368e851dc63bac0ba8141094a19a42618f53119a1054776400f9d423a9c7518ea9014e3a6a005c075003a133c07a85990f3603140184003803a45842fb8579006100060df801d0016000412a8011038a093490081d7212e09bc11e929f16160baa000c01d0022071401b8005049201c4005824d0376093c09586a3037e182411d801b03ae10140268455000202948508201061208f425e81e304ba0bac18581f9106e039c44b80030c6e10da000c01d050a136c0428171003a092c00a81bf0036075c22a804d0016093400881c50d8a08c401b80050492284c11e801f017a003c18580010202040c0fe816512b900560df8011038a002c12689e1017a08f2008c01d0022005490581d6802b00740058011037e093411e866d004209b412f8f3f038601143628231050a001412481bb025600541258279001e005c0b88175042637f41008511003e430c04a4015803a06fc336826d04be3cfc0e182310ee206ec05282010ac212f40658213019e2dbc28886b906ba17f409d808f0d09004600e802104da00140058249049a04ac12a809b014a080411e802703ae005400881fc802b101405282010986032c10985610126050c1a9801513c1009e00e800b004209b400282490376026c11e824d04aa029410084c30196084c19a825f0ac20b3409584d500b2252c84b802524d60d0c137828f1432094c059884d13c220bc03f92c503f9008600e8005001609240dd812b04ca008401381fd005600a40eb84d500b2252c84b866f02e248d42fe91e7088e048c29d86cf235a084c8038461038500ae794801c8053002c1268021000a092405282010ac201c412a80290002060a014c00b04aa09340dd8021047a19b4014895904de041c0df4029803a04ac1498241047e241436783ff0109009e00e8021014a08041f8826524ea4dbc3ad848f0021008600e800b0136009c9058020804f0074005824d013608f433686c50462136c1258265000a092410980010282081c46a88d111fe206c17c85fd24be0acc1658a0d03f9008603a801d0016026c0eb84db037604ac01093c70a22035435c80cf16de07f430c8b0d22a600ec357809d06f2009c00e828504ca284c14f82291509009e00e800b0496040c01a809b037e1154026828509b6001412481bb025608cc23a806b010a017c404817102f20802010c00b049a08f433681bf04ca104c65081450c0e224c47f86830ed20084165816501c60a741d44021803a002c04d80050492051444a880d1122207401c81bf08aa0134125826503fa00a40818093017201ac1598233150a284a00bc25f00a5) (q (ReplayFast.packedGroup 4 0x39dc77480710ac2263484b862f04de3ae455b80090ce23b6c24c806c801f1b2c000400d80060034000400780060004003800d8d963c4a003c0030002047400086cd0002001c00186cb1e29001e001800124aa1b2c75c4003803a00042678ab70002000c36686c7014a001416680071dbe3c5c73d8f0b1e22100c25192f51bfd001e003800d0002000c36382cd04de0294002801300223b6473a8403001d004e00e849900110046006826f0002000c3638011002600543b78771002e01dc485885b1bfe3afc0b18ed4802f3b340b18f00802b0074009813b0022000c09580070cde003400086c7059a09bc00c80170036058c0af8edd1e02397c22d82e68027007400880030256001c337800d00021b1c166826f0026005400c801b23c63b7200dc0bb00ee4e9448580e12469006679f86891dba23f44558076802b00740088013000604ac003866f00020084006828f052a1b1c0029081002a05b41ac4017802a19fc0928858802b3afc05d8ecc802700740018001000e252c0c2812b0cde0164006828f052a1b1c26780250ed21dbc3b880131d563b1475f8ecd00e6130c0ce4013800a49cc1d282c3058a48c4023801a8023007403a80030256001c33780010042003414786c7014a133c0028015002e1dc42548ec7015e02aa003c00d0002) (ReplayFast.packedGroup 3 0x436380010d96007400380030002133c0128dd51e26375c7839217070a066402f8ee91db60c1c026844f00723c34435889910b6001472e80091dfe128415680ed08323a942fe84f508ea0172004c01d00ea000c6eb8001099e00946ea805f000a397408592171dd23c4c78686330c8e066418380a51d1e12a43668f1f0ace02c478a80fd00160a7403c4005803a000c7898001242e3ba4786886b114220341c28edb0072113c02684cf004a37546eb805f03320c1c0528e8f000a39dc081808900d63bfc11986cd1e3e02c40054007803a000c00084cf000a001c00684c3001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34814 : (runProg 6 (evenMask 217) (s34814,get4 s34814 0) p34814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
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
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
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
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h85 h88 h108 h112 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,Z7767,(R u1 Z3 1)⟩,⟨Z918,Z4294,Z918,Z918⟩,⟨Z1659,(R Z5177 u112 112),Z1659,Z1659⟩,⟨Z2545,Z6516,Z2545,Z2545⟩⟩,⟨⟨(R Z348 u72 72),Z3615,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u88 Z1182 88),Z4438,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1892 101),Z5406,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,(R (R Z6935 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z565,Z3813,Z565,Z565⟩,⟨(R u91 Z1390 91),Z4587,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2138 u44 44),Z5606,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7025 u6 6) u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z753,Z4112,Z753,Z753⟩,⟨Z1532,Z5019,Z1532,Z1532⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3192,Z7372,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,Z7817,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4330,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1750,Z5216,Z1750,Z1750⟩,⟨Z2587,(R Z6690 u116 116),Z2587,Z2587⟩⟩,⟨⟨Z455,Z3651,Z455,Z455⟩,⟨Z1254,Z4474,Z1254,Z1254⟩,⟨(R u37 Z1910 37),Z5443,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2804,(R (R Z6954 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z640,Z3854,Z640,Z640⟩,⟨(R u91 Z1423 91),Z4630,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2168,Z5696,Z2168,Z2168⟩,⟨(R u121 Z2981 121),Z7077,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,⟨Z1548,Z5079,Z1548,Z1548⟩,⟨(R Z2378 u112 112),(R (R Z6043 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3209,Z7463,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1026 88),Z4370,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1812,Z5326,Z1812,Z1812⟩,⟨(R Z2641 u116 116),(R (R Z6898 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z485,Z3716,Z485,Z485⟩,⟨Z1331,Z4520,Z1331,Z1331⟩,⟨(R u37 Z1971 37),Z5487,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2888 120),(R (R Z6983 u6 6) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z675,Z3881,Z675,Z675⟩,⟨Z1483,(R Z4668 u112 112),Z1483,Z1483⟩,⟨(R u108 Z2257 108),Z5758,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3076 u44 44),Z7182,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u8 Z792 8),Z4202,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1584 91),Z5109,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2406,(R (R Z6069 u6 6) u70 70),Z2406,Z2406⟩,⟨Z3264,Z7525,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3564,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1113,Z4411,Z1113,Z1113⟩,⟨(R u108 Z1846 108),Z5373,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2670 u56 56),(R (R Z6916 u6 6) u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z510,Z3757,Z510,Z510⟩,⟨(R u27 Z1369 27),Z4552,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u8 Z2029 8),Z5526,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2932 121),(R (R Z7001 u6 6) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4074,Z710,Z710⟩,⟨Z1510,Z4704,Z1510,Z1510⟩,⟨(R u37 Z2291 37),Z5786,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7251,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z830,Z4262,Z830,Z830⟩,⟨(R Z1630 u24 24),Z5152,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2445,(R (R Z6099 u6 6) u70 70),Z2445,Z2445⟩,⟨(R u120 Z3295 120),Z7695,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7775,(R u1 Z11 1)⟩,⟨Z929,Z4306,Z929,Z929⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5182,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2554,Z6564,Z2554,Z2554⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3620,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1194,Z4446,Z1194,Z1194⟩,⟨(R u101 Z1896 101),Z5411,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2777 u56 56),(R (R Z6940 u6 6) u70 70),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z592,Z3818,Z592,Z592⟩,⟨Z1394,(R Z4596 u112 112),Z1394,Z1394⟩,⟨(R u108 Z2145 108),Z5642,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R (R Z7029 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4120,Z758,Z758⟩,⟨Z1536,(R Z5041 u112 112),Z1536,Z1536⟩,⟨Z2349,Z5861,Z2349,Z2349⟩,⟨Z3197,Z7406,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3441,Z7841,(R u65 Z30 65)⟩,⟨(R u91 Z977 91),(R Z4342 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z5272,Z1760,Z1760⟩,⟨(R Z2591 u116 116),(R (R Z6884 u6 6) u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z463,Z3666,Z463,Z463⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4486 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1933 101),(R Z5457 u112 112),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2829 u56 56),(R (R Z6958 u6 6) u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z647,Z3861,Z647,Z647⟩,⟨(R u91 Z1427 91),Z4644,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2194 u44 44),Z5705,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7119,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,(R Z4164 u112 112),Z777,Z777⟩,⟨Z1552,Z5085,Z1552,Z1552⟩,⟨Z2382,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2382,Z2382⟩,⟨Z3233,Z7476,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨Z1047,Z4380,Z1047,Z1047⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨Z2646,(R (R Z6902 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z495,Z3722,Z495,Z495⟩,⟨Z1348,(R Z4527 u112 112),Z1348,Z1348⟩,⟨(R u101 Z1985 101),(R Z5492 u112 112),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R (R Z6988 u6 6) u70 70) u116 116),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩⟩,⟨⟨Z683,Z3890,Z683,Z683⟩,⟨(R Z1498 u85 85),(R Z4672 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2264 108),(R Z5768 u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),Z7192,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z796,(R Z4226 u112 112),Z796,Z796⟩,⟨(R u91 Z1591 91),Z5116,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,(R (R Z6078 u6 6) u70 70),Z2427,Z2427⟩,⟨Z3270,(R Z7553 u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3570,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u88 Z1136 88),Z4416,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z1874 37),Z5379,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u37 Z2703 37),(R (R Z6921 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3776,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R Z4563 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2064,Z5548,Z2064,Z2064⟩,⟨(R u121 Z2936 121),(R (R Z7006 u6 6) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4082,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1514,Z4724,Z1514,Z1514⟩,⟨(R u101 Z2307 101),Z5802,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,Z7269,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z866 65),Z4270,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 Z1640 88),(R Z5158 u112 112),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2455,Z6276,Z2455,Z2455⟩,⟨(R u120 Z3305 120),Z7733,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7803,(R u1 Z18 1)⟩,⟨Z933,Z4314,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5190,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2563,Z6590,Z2563,Z2563⟩⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,⟨(R u88 Z1232 88),Z4460,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z1901 101),Z5425,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2781 120),(R (R Z6944 u6 6) u70 70),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3823,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1398 27),Z4612,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2154 108),Z5667,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z7033 u6 6) u70 70) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z763,Z4130,Z763,Z763⟩,⟨Z1540,Z5067,Z1540,Z1540⟩,⟨Z2353,(R (R Z6030 u6 6) u70 70),Z2353,Z2353⟩,⟨Z3201,(R Z7418 u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3447,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z4350,Z985,Z985⟩,⟨Z1765,Z5313,Z1765,Z1765⟩,⟨Z2597,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2597,Z2597⟩⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4504,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1939 101),(R Z5466 u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2834 120),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z665,Z3866,Z665,Z665⟩,⟨Z1446,(R Z4652 u112 112),Z1446,Z1446⟩,⟨(R u108 Z2200 108),(R Z5732 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7137,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4180,Z783,Z783⟩,⟨(R u27 Z1559 27),Z5090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2388,(R (R Z6059 u6 6) u70 70),Z2388,Z2388⟩,⟨Z3247,(R Z7485 u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z4390,Z1065,Z1065⟩,⟨Z1824,Z5350,Z1824,Z1824⟩,⟨Z2655,(R (R Z6907 u6 6) u70 70),Z2655,Z2655⟩⟩,⟨⟨Z499,Z3745,Z499,Z499⟩,⟨Z1353,Z4534,Z1353,Z1353⟩,⟨(R u101 Z1995 101),Z5497,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),(R (R Z6992 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z697 u6 6),Z4052,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1502,Z4684,Z1502,Z1502⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5773 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 Z3112 57),Z7205,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z809,Z4244,Z809,Z809⟩,⟨(R u91 Z1598 91),Z5129,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2432 u112 112),(R (R (R Z6086 u6 6) u70 70) u116 116),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3277,(R Z7589 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3578,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1162,Z4422,Z1162,Z1162⟩,⟨(R u37 Z1881 37),Z5388,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2716 37),(R (R Z6926 u6 6) u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),Z4569,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2106 121),(R Z5569 u112 112),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R (R Z7011 u6 6) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,⟨Z1518,Z4732,Z1518,Z1518⟩,⟨(R u101 Z2316 101),(R Z5840 u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,(R Z7283 u116 116),Z3173,Z3173⟩⟩,⟨⟨Z896,Z4276,Z896,Z896⟩,⟨(R u88 Z1646 88),Z5163,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u57 Z2490 57),Z6370,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3319,(R Z7744 u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7811,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4323,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1734,Z5198,Z1734,Z1734⟩,⟨Z2577,Z6618,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z441 65),Z3644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4467,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1905,Z5432,Z1905,Z1905⟩,⟨(R u120 Z2792 120),(R (R Z6949 u6 6) u70 70),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨(R u27 Z1402 27),Z4620,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2158 108),(R Z5687 u112 112),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,⟨Z1544,Z5073,Z1544,Z1544⟩,⟨Z2365,(R (R Z6038 u6 6) u70 70),Z2365,Z2365⟩,⟨Z3205,(R Z7449 u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1003 4),Z4362,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1798,(R Z5320 u112 112),Z1798,Z1798⟩,⟨Z2616,(R (R Z6893 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨Z480,Z3707,Z480,Z480⟩,⟨Z1327,Z4512,Z1327,Z1327⟩,⟨(R u37 Z1961 37),Z5472,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2840 120),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z670,Z3875,Z670,Z670⟩,⟨Z1467,(R Z4663 u112 112),Z1467,Z1467⟩,⟨Z2222,(R Z5737 u112 112),Z2222,Z2222⟩,⟨Z3070,Z7165,Z3070,Z3070⟩⟩,⟨⟨Z787,Z4186,Z787,Z787⟩,⟨(R u27 Z1566 27),Z5096,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2395,(R (R Z6065 u6 6) u70 70),Z2395,Z2395⟩,⟨Z3259,Z7512,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z4398,Z1095,Z1095⟩,⟨(R u4 Z1831 4),Z5360,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,(R (R Z6912 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z506,Z3752,Z506,Z506⟩,⟨Z1357,Z4546,Z1357,Z1357⟩,⟨(R u101 Z1999 101),Z5506,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2926 57),(R (R (R Z6997 u6 6) u70 70) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z703,Z4062,Z703,Z703⟩,⟨Z1506,Z4692,Z1506,Z1506⟩,⟨Z2276,Z5778,Z2276,Z2276⟩,⟨(R u121 Z3137 121),(R Z7221 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z826 u112 112),Z4254,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1622,Z5135,Z1622,Z1622⟩,⟨Z2438,(R (R Z6093 u6 6) u70 70),Z2438,Z2438⟩,⟨(R Z3288 u56 56),(R Z7620 u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z300,Z3593,Z300,Z300⟩,⟨(R Z1170 u24 24),Z4430,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u37 Z1888 37),(R Z5401 u112 112),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2738 101),(R (R Z6930 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3795,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z4580,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2126,Z5580,Z2126,Z2126⟩,⟨(R u121 Z2945 121),(R (R Z7015 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z733,Z4100,Z733,Z733⟩,⟨Z1527,(R Z5005 u112 112),Z1527,Z1527⟩,⟨Z2325,(R Z5845 u112 112),Z2325,Z2325⟩,⟨Z3181,Z7296,Z3181,Z3181⟩⟩,⟨⟨Z906,(R Z4286 u112 112),Z906,Z906⟩,⟨(R u88 Z1650 88),(R Z5172 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u121 Z2529 121),(R Z6432 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3327,Z7757,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,Z7771,(R u1 Z7 1)⟩,⟨Z920,Z4296,Z920,Z920⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5178,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2551,Z6536,Z2551,Z2551⟩⟩,⟨⟨(R Z349 u72 72),Z3616,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u88 Z1183 88),Z4440,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1893 101),Z5407,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2774 u56 56),(R (R Z6936 u6 6) u70 70),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u4 Z576 4),Z3814,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1391 91),Z4588,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2140 u44 44),Z5612,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7026 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,⟨Z1533,Z5020,Z1533,Z1533⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3193,(R Z7373 u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,Z7834,(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4332,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,Z5219,Z1752,Z1752⟩,⟨(R Z2588 u116 116),(R Z6698 u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4478,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1911 37),Z5449,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2806,(R (R (R Z6955 u6 6) u70 70) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z642,Z3858,Z642,Z642⟩,⟨(R u91 Z1424 91),Z4638,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2170,Z5697,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7085,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,⟨Z1549,(R Z5081 u112 112),Z1549,Z1549⟩,⟨(R Z2379 u112 112),(R (R Z6044 u6 6) u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3210,(R Z7464 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4372,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1813,Z5330,Z1813,Z1813⟩,⟨(R Z2642 u116 116),(R (R Z6899 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z486,Z3718,Z486,Z486⟩,⟨Z1344,Z4522,Z1344,Z1344⟩,⟨(R u37 Z1972 37),(R Z5488 u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u88 Z2889 88) 120),(R (R Z6984 u6 6) u70 70),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩⟩,⟨⟨Z677,Z3882,Z677,Z677⟩,⟨(R Z1494 u85 85),(R Z4669 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2258 108),Z5760,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3077 u44 44),Z7188,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z793,Z4210,Z793,Z793⟩,⟨(R u91 Z1585 91),Z5112,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2407,(R (R Z6070 u6 6) u70 70),Z2407,Z2407⟩,⟨Z3265,Z7526,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3566,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R Z1121 u6 6) u24 24),Z4412,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R u108 Z1849 108),(R Z5375 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2672 u56 56),(R (R Z6917 u6 6) u70 70),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z511,Z3760,Z511,Z511⟩,⟨(R u27 Z1372 27),Z4554,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2032 u56 56),Z5529,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2933 121),(R (R Z7003 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z713,Z4075,Z713,Z713⟩,⟨Z1511,Z4706,Z1511,Z1511⟩,⟨(R u37 Z2294 37),Z5787,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3149 121),(R Z7253 u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4264,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1631 u24 24),Z5154,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2449,(R (R Z6100 u6 6) u70 70),Z2449,Z2449⟩,⟨(R u120 Z3299 120),Z7696,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,Z7784,(R u1 Z15 1)⟩,⟨Z930,Z4308,Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5184,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2557,Z6570,Z2557,Z2557⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3632,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1200 u85 85),Z4448,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1897 101),Z5415,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2778,(R (R Z6941 u6 6) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u108 Z595 108),Z3820,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1395 27),Z4598,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2147 108),Z5661,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),(R (R Z7030 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,⟨Z1537,Z5061,Z1537,Z1537⟩,⟨Z2350,Z5862,Z2350,Z2350⟩,⟨Z3198,(R Z7407 u116 116),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,Z7846,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4344 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,Z5274,Z1761,Z1761⟩,⟨Z2592,(R (R Z6885 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨Z465,Z3668,Z465,Z465⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4488 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1934 101),Z5461,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2830 u56 56),(R (R (R Z6960 u6 6) u70 70) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z648,Z3862,Z648,Z648⟩,⟨(R u91 Z1428 91),Z4646,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2195 u44 44),(R Z5710 u112 112),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7124 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4166,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1553,Z5086,Z1553,Z1553⟩,⟨Z2383,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2383,Z2383⟩,⟨Z3234,Z7477,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3521,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1049,Z4383,Z1049,Z1049⟩,⟨Z1819,Z5340,Z1819,Z1819⟩,⟨Z2649,(R (R Z6903 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z496,Z3724,Z496,Z496⟩,⟨Z1350,(R Z4528 u112 112),Z1350,Z1350⟩,⟨(R u101 Z1986 101),(R Z5493 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 (R u88 Z2901 88) 120),(R (R Z6989 u6 6) u70 70),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨Z684,Z3891,Z684,Z684⟩,⟨(R Z1499 u85 85),Z4674,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2265 108),(R Z5769 u112 112),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),Z7196,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4228 u112 112),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1592 91),(R Z5120 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2429 u112 112),(R (R Z6080 u6 6) u70 70),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3271,(R Z7557 u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3572,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1139,Z4418,Z1139,Z1139⟩,⟨(R u37 Z1875 37),Z5380,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2708 37),(R (R Z6922 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3780,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),(R Z4564 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2067 57),Z5550,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),(R (R Z7007 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4084,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1515,Z4726,Z1515,Z1515⟩,⟨(R u101 Z2310 101),Z5805,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3161,Z7271,Z3161,Z3161⟩⟩,⟨⟨(R Z878 u85 85),Z4272,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u88 Z1641 88),Z5159,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2457 u44 44),Z6332,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u120 Z3308 120),Z7735,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7805,(R u65 Z19 65)⟩,⟨Z934,Z4318,Z934,Z934⟩,⟨Z1712,Z5191,Z1712,Z1712⟩,⟨Z2565,Z6592,Z2565,Z2565⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4462,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u101 Z1902 101),Z5428,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R (R Z6945 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u108 Z607 108),Z3824,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1399 27),Z4614,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2155 108),Z5669,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2974 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,⟨Z1541,Z5068,Z1541,Z1541⟩,⟨Z2354,(R (R Z6031 u6 6) u70 70),Z2354,Z2354⟩,⟨Z3202,Z7435,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3449,Z35,Z35⟩,⟨Z989,Z4352,Z989,Z989⟩,⟨Z1773,Z5316,Z1773,Z1773⟩,⟨Z2600,(R (R Z6890 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨Z475,Z3691,Z475,Z475⟩,⟨Z1307,Z4506,Z1307,Z1307⟩,⟨(R Z1957 u70 70),Z5467,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u120 Z2837 120),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z666,Z3868,Z666,Z666⟩,⟨Z1447,(R Z4654 u112 112),Z1447,Z1447⟩,⟨(R u108 Z2201 108),(R Z5733 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7140,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,Z4182,Z784,Z784⟩,⟨(R u27 Z1560 27),Z5091,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2389,(R (R Z6060 u6 6) u70 70),Z2389,Z2389⟩,⟨Z3251,(R Z7490 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3530,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1066,(R Z4394 u112 112),Z1066,Z1066⟩,⟨(R u4 Z1825 4),Z5352,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2656,(R (R Z6908 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,⟨Z1354,Z4536,Z1354,Z1354⟩,⟨(R u101 Z1996 101),Z5498,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),(R (R Z6993 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z698,Z4054,Z698,Z698⟩,⟨Z1503,Z4686,Z1503,Z1503⟩,⟨(R (R u108 Z2272 108) u112 112),Z5774,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z3118 57),Z7209,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z815,Z4246,Z815,Z815⟩,⟨Z1603,(R Z5131 u112 112),Z1603,Z1603⟩,⟨(R Z2433 u112 112),(R (R (R Z6088 u6 6) u70 70) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3280,(R (R Z7593 u85 85) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3579,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1163,Z4423,Z1163,Z1163⟩,⟨(R u37 Z1882 37),(R Z5397 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),(R (R Z6927 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3792,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),Z4570,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2112,Z5574,Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R (R (R Z7012 u6 6) u70 70) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,(R Z4094 u112 112),Z726,Z726⟩,⟨Z1519,Z4919,Z1519,Z1519⟩,⟨(R u101 Z2317 101),(R Z5841 u112 112),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,(R Z7287 u116 116),Z3174,Z3174⟩⟩,⟨⟨Z898,Z4278,Z898,Z898⟩,⟨(R u88 Z1647 88),(R Z5165 u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u121 Z2516 121),Z6390,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,Z7754,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z7814 u116 116),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z4324,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1735,Z5205,Z1735,Z1735⟩,⟨Z2584,Z6624,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4468,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u37 Z1906 37),Z5440,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u120 Z2793 120),(R (R Z6950 u6 6) u70 70),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z621,Z3835,Z621,Z621⟩,⟨(R u27 Z1403 27),(R Z4622 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2159 108),(R Z5690 u112 112),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2978 121),Z7062,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z770,Z4142,Z770,Z770⟩,⟨Z1545,Z5074,Z1545,Z1545⟩,⟨Z2374,(R (R Z6040 u6 6) u70 70),Z2374,Z2374⟩,⟨Z3206,Z7451,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z1005 4),Z4364,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1799,Z5321,Z1799,Z1799⟩,⟨Z2618,(R (R Z6895 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨Z1328,Z4514,Z1328,Z1328⟩,⟨(R u37 Z1962 37),Z5476,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2841 120),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z671,Z3876,Z671,Z671⟩,⟨Z1469,(R Z4664 u112 112),Z1469,Z1469⟩,⟨(R u108 Z2251 108),Z5738,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3073 u44 44),(R Z7167 u116 116),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z789,Z4188,Z789,Z789⟩,⟨(R u27 Z1570 27),Z5097,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2401,(R (R Z6066 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3260,Z7514,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1100,Z4400,Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5361,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R (R (R Z6913 u6 6) u70 70) u116 116),Z2663,Z2663⟩⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,⟨Z1358,Z4548,Z1358,Z1358⟩,⟨(R u101 Z2000 101),Z5507,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),(R (R Z6998 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,⟨Z1507,Z4698,Z1507,Z1507⟩,⟨(R u37 Z2278 37),Z5780,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),Z7238,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4256,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R Z1627 u24 24),Z5137,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2439,(R (R Z6094 u6 6) u70 70),Z2439,Z2439⟩,⟨Z3291,Z7688,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3598,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1173 u24 24),Z4432,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1889 101),(R Z5402 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2740 101),(R (R Z6931 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3799,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z4582,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2134,Z5584,Z2134,Z2134⟩,⟨Z2946,(R (R Z7022 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,⟨Z1529,Z5009,Z1529,Z1529⟩,⟨Z2329,(R Z5850 u112 112),Z2329,Z2329⟩,⟨Z3183,Z7302,Z3183,Z3183⟩⟩,⟨⟨Z907,(R Z4288 u112 112),Z907,Z907⟩,⟨Z1651,(R Z5173 u112 112),Z1651,Z1651⟩,⟨Z2537,(R Z6440 u85 85),Z2537,Z2537⟩,⟨Z3331,(R Z7763 u116 116),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7773,(R u1 Z9 1)⟩,⟨Z924,Z4302,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5180,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2552,Z6552,Z2552,Z2552⟩⟩,⟨⟨(R Z350 u72 72),Z3617,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u88 Z1184 88),(R Z4442 u112 112),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1894 101),Z5409,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2775 u56 56),(R (R Z6937 u6 6) u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u4 Z579 4),Z3816,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u91 Z1392 91),Z4590,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2143 u44 44),Z5616,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2951 57),(R (R (R Z7027 u6 6) u70 70) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,⟨Z1534,(R Z5037 u112 112),Z1534,Z1534⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨Z3194,(R Z7398 u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,Z7836,(R u65 Z28 65)⟩,⟨(R u91 Z971 91),Z4334,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1753,Z5221,Z1753,Z1753⟩,⟨(R Z2589 u116 116),Z6704,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4480,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1913 37),Z5451,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2824,(R (R Z6956 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z643,Z3859,Z643,Z643⟩,⟨(R u91 Z1425 91),Z4640,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2188,Z5699,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7091 u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z775,Z4160,Z775,Z775⟩,⟨Z1550,Z5082,Z1550,Z1550⟩,⟨Z2380,(R (R Z6046 u6 6) u70 70),Z2380,Z2380⟩,⟨Z3211,Z7467,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1043,Z4378,Z1043,Z1043⟩,⟨Z1814,Z5334,Z1814,Z1814⟩,⟨(R Z2644 u116 116),(R (R Z6900 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z488,Z3719,Z488,Z488⟩,⟨Z1345,Z4524,Z1345,Z1345⟩,⟨(R u37 Z1973 37),(R Z5489 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u88 Z2894 88) 120),(R (R Z6986 u6 6) u70 70),(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩⟩,⟨⟨Z678,Z3884,Z678,Z678⟩,⟨(R Z1495 u85 85),(R Z4670 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2259 108),Z5763,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3090 108),(R Z7189 u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u8 Z794 8),Z4212,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),Z5114,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2408,(R (R Z6071 u6 6) u70 70),Z2408,Z2408⟩,⟨Z3267,(R Z7527 u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3568,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u88 Z1132 88),Z4414,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1855 108),Z5376,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2673 u56 56),(R (R Z6918 u6 6) u70 70),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨(R u27 Z1374 27),Z4558,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u120 Z2049 120),Z5536,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2934 121),(R (R Z7004 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z716,Z4078,Z716,Z716⟩,⟨Z1512,Z4708,Z1512,Z1512⟩,⟨(R u37 Z2296 37),Z5788,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),Z7254,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4266,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1632 u24 24),Z5155,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2450,(R Z6182 u85 85),Z2450,Z2450⟩,⟨(R u120 Z3301 120),Z7700,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,Z7789,(R u1 Z16 1)⟩,⟨Z931,Z4310,Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5185,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2560,Z6572,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z362 8),Z3633,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u88 Z1229 88),Z4450,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z1898 101),Z5417,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2779 u56 56),(R (R (R Z6942 u6 6) u70 70) u116 116),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3821,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1396 27),Z4602,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2148,Z5662,Z2148,Z2148⟩,⟨(R u57 Z2955 57),(R (R (R Z7031 u6 6) u70 70) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,⟨Z1538,Z5065,Z1538,Z1538⟩,⟨Z2351,(R (R Z5879 u6 6) u70 70),Z2351,Z2351⟩,⟨Z3199,(R Z7415 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3445,(R Z7850 u116 116),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z4346,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,Z5276,Z1762,Z1762⟩,⟨(R Z2593 u116 116),(R (R Z6886 u6 6) u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4490,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1936 101),Z5462,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2831 u56 56),(R (R (R Z6961 u6 6) u70 70) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z650,Z3863,Z650,Z650⟩,⟨(R u91 Z1429 91),Z4648,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2197 108),Z5712,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7133 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,Z4170,Z780,Z780⟩,⟨(R u27 Z1554 27),Z5087,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2385,(R (R Z6057 u6 6) u70 70),Z2385,Z2385⟩,⟨Z3236,Z7478,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3522,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1053,Z4384,Z1053,Z1053⟩,⟨Z1821,Z5341,Z1821,Z1821⟩,⟨Z2650,(R (R (R Z6904 u6 6) u70 70) u85 85),Z2650,Z2650⟩⟩,⟨⟨Z497,Z3742,Z497,Z497⟩,⟨Z1351,Z4530,Z1351,Z1351⟩,⟨(R u101 Z1987 101),Z5494,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 (R u88 Z2905 88) 120),(R (R Z6990 u6 6) u70 70),(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨Z687,Z3934,Z687,Z687⟩,⟨Z1500,Z4676,Z1500,Z1500⟩,⟨(R u108 Z2269 108),(R Z5771 u112 112),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3105,Z7199,Z3105,Z3105⟩⟩,⟨⟨Z804,Z4230,Z804,Z804⟩,⟨(R u91 Z1596 91),Z5127,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2430 u112 112),(R (R Z6082 u6 6) u70 70),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3274,(R Z7563 u116 116),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z194,Z3574,Z194,Z194⟩,⟨(R (R Z1146 u70 70) u85 85),Z4419,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1876 37),Z5381,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2710 37),(R (R Z6923 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z528 27),Z3784,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1379 91),Z4566,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2093 121),Z5556,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7008 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4086,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1516,Z4728,Z1516,Z1516⟩,⟨(R u101 Z2311 101),Z5809,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,Z7278,Z3166,Z3166⟩⟩,⟨⟨Z883,Z4274,Z883,Z883⟩,⟨(R u88 Z1643 88),Z5160,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2458 u44 44),Z6362,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3313 u112 112),(R Z7737 u116 116),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7807,(R u65 Z20 65)⟩,⟨Z935,Z4320,Z935,Z935⟩,⟨Z1726,Z5192,Z1726,Z1726⟩,⟨Z2573,Z6610,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4464,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u101 Z1903 101),Z5430,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2790 120),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3825,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1400 27),Z4616,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2156 108),Z5671,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2975 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,⟨Z1542,Z5070,Z1542,Z1542⟩,⟨Z2355,(R (R Z6032 u6 6) u70 70),Z2355,Z2355⟩,⟨Z3203,Z7439,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3452,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z993,Z4358,Z993,Z993⟩,⟨Z1787,Z5317,Z1787,Z1787⟩,⟨Z2601,(R (R Z6891 u6 6) u70 70),Z2601,Z2601⟩⟩,⟨⟨Z477,Z3692,Z477,Z477⟩,⟨Z1319,Z4508,Z1319,Z1319⟩,⟨(R u37 Z1959 37),Z5468,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2838 120),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z668,Z3873,Z668,Z668⟩,⟨Z1455,(R Z4656 u112 112),Z1455,Z1455⟩,⟨(R u108 Z2203 108),(R Z5735 u112 112),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,Z7162,Z3052,Z3052⟩⟩,⟨⟨(R u8 Z785 8),Z4183,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1564 27),Z5092,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2392,(R (R Z6062 u6 6) u70 70),Z2392,Z2392⟩,⟨Z3257,(R Z7491 u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,(R Z4395 u112 112),Z1067,Z1067⟩,⟨(R u4 Z1828 4),Z5353,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2657,(R (R Z6909 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨Z504,Z3747,Z504,Z504⟩,⟨Z1355,Z4542,Z1355,Z1355⟩,⟨(R u101 Z1997 101),Z5500,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2918 57),(R (R Z6995 u6 6) u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,⟨Z1504,Z4688,Z1504,Z1504⟩,⟨(R (R u108 Z2274 108) u112 112),Z5776,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3132 121),(R Z7211 u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4250,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,Z5132,Z1606,Z1606⟩,⟨Z2434,(R (R Z6090 u6 6) u70 70),Z2434,Z2434⟩,⟨Z3283,(R Z7595 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1164,Z4426,Z1164,Z1164⟩,⟨(R u37 Z1883 37),(R Z5398 u112 112),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),(R (R (R Z6928 u6 6) u70 70) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3793,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z4572,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2117,Z5576,Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7013 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,(R Z4096 u112 112),Z728,Z728⟩,⟨Z1520,Z4923,Z1520,Z1520⟩,⟨(R u101 Z2320 101),(R Z5842 u112 112),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,(R Z7288 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z901,Z4280,Z901,Z901⟩,⟨Z1648,Z5169,Z1648,Z1648⟩,⟨(R u121 Z2519 121),Z6398,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3325,(R Z7755 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7815,(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z4326,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1736,Z5214,Z1736,Z1736⟩,⟨Z2585,Z6626,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z447 65),Z3647,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4470,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u37 Z1907 37),Z5441,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 Z2794 120),(R (R Z6951 u6 6) u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z637,Z3840,Z637,Z637⟩,⟨(R u91 Z1421 91),(R Z4624 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2160,Z5693,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z7067,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z771,Z4144,Z771,Z771⟩,⟨Z1546,Z5076,Z1546,Z1546⟩,⟨(R Z2376 u112 112),(R (R Z6041 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3207,Z7453,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),Z4366,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1801,Z5322,Z1801,Z1801⟩,⟨Z2632,(R (R Z6896 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z483,Z3710,Z483,Z483⟩,⟨Z1329,Z4516,Z1329,Z1329⟩,⟨(R u37 Z1969 37),Z5478,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2845,Z2845⟩⟩,⟨⟨Z672,Z3879,Z672,Z672⟩,⟨Z1470,(R Z4666 u112 112),Z1470,Z1470⟩,⟨(R u108 Z2252 108),Z5741,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3074,Z7173,Z3074,Z3074⟩⟩,⟨⟨Z790,Z4190,Z790,Z790⟩,⟨(R u27 Z1571 27),Z5099,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2403,(R (R Z6067 u6 6) u70 70),Z2403,Z2403⟩,⟨Z3262,(R Z7518 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,Z4404,Z1102,Z1102⟩,⟨(R u4 Z1837 4),(R Z5366 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R (R Z6914 u6 6) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z508,Z3755,Z508,Z508⟩,⟨(R u27 Z1363 27),Z4550,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2011,Z5508,Z2011,Z2011⟩,⟨(R u121 Z2930 121),(R (R Z6999 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4070,Z707,Z707⟩,⟨Z1508,Z4700,Z1508,Z1508⟩,⟨(R u37 Z2285 37),Z5781,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7242,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4258,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R Z1628 u24 24),(R Z5141 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2443,(R (R Z6096 u6 6) u70 70),Z2443,Z2443⟩,⟨(R u120 Z3292 120),Z7691,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z326,Z3613,Z326,Z326⟩,⟨(R u88 Z1180 88),Z4434,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1890 101),Z5403,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2748 u85 85),(R (R Z6932 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z4584,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2135,Z5587,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R (R (R Z7023 u6 6) u70 70) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,⟨Z1530,Z5011,Z1530,Z1530⟩,⟨Z2339,(R Z5851 u112 112),Z2339,Z2339⟩,⟨Z3187,(R Z7321 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z908,Z4290,Z908,Z908⟩,⟨(R u88 Z1652 88),(R Z5175 u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2541,Z6510,Z2541,Z2541⟩,⟨Z3333,(R Z7764 u116 116),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7774,(R u1 Z10 1)⟩,⟨Z927,Z4304,Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5181,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2553,(R Z6556 u116 116),Z2553,Z2553⟩⟩,⟨⟨Z352,Z3619,Z352,Z352⟩,⟨Z1193,(R Z4444 u112 112),Z1193,Z1193⟩,⟨(R u101 Z1895 101),Z5410,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2776 u56 56),(R (R Z6938 u6 6) u70 70),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3817,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),(R Z4594 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2144 108),Z5638,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R (R Z7028 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z757,Z4118,Z757,Z757⟩,⟨Z1535,(R Z5040 u112 112),Z1535,Z1535⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨Z3196,Z7401,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,Z7840,(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z4336,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,(R Z5228 u112 112),Z1759,Z1759⟩,⟨(R Z2590 u116 116),Z6708,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z462,Z3665,Z462,Z462⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4482,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1932 101),Z5452,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2827 u56 56),(R (R Z6957 u6 6) u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z644,Z3860,Z644,Z644⟩,⟨(R u91 Z1426 91),Z4642,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2193 u44 44),Z5700,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7092,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z776,(R Z4162 u112 112),Z776,Z776⟩,⟨Z1551,Z5083,Z1551,Z1551⟩,⟨(R Z2381 u112 112),(R (R Z6048 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3219,Z7474,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3517,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1044,Z4379,Z1044,Z1044⟩,⟨Z1817,Z5337,Z1817,Z1817⟩,⟨(R Z2645 u116 116),(R (R Z6901 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z491,Z3721,Z491,Z491⟩,⟨Z1347,(R Z4526 u112 112),Z1347,Z1347⟩,⟨(R u37 Z1974 37),(R Z5491 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u88 Z2895 88) 120),(R (R Z6987 u6 6) u70 70),(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨Z681,Z3887,Z681,Z681⟩,⟨Z1496,(R Z4671 u112 112),Z1496,Z1496⟩,⟨(R u108 Z2263 108),Z5767,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),Z7191,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u8 Z795 8),Z4214,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),Z5115,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2424,(R (R Z6072 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3268,Z7530,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3569,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u88 Z1134 88),Z4415,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5377,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2700,(R (R (R Z6919 u6 6) u70 70) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z515 27),Z3763,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1376 27),(R Z4562 u112 112),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R Z2059 u72 72) u112 112),Z5546,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 Z2935 121),(R (R (R Z7005 u6 6) u70 70) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z718 u70 70),Z4080,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1513,Z4722,Z1513,Z1513⟩,⟨(R u101 Z2304 101),(R Z5796 u112 112),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,Z7267,Z3155,Z3155⟩⟩,⟨⟨(R u65 Z859 65),Z4267,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 Z1634 88),Z5156,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2451,Z6191,Z2451,Z2451⟩,⟨Z3303,Z7703,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R Z7793 u116 116),(R u1 Z17 1)⟩,⟨Z932,Z4312,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5186,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2561,Z6584,Z2561,Z2561⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3635,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4458,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u101 Z1899 101),Z5420,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2780 120),(R (R Z6943 u6 6) u70 70),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z603,Z3822,Z603,Z603⟩,⟨(R u27 Z1397 27),Z4610,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2150,(R Z5665 u112 112),Z2150,Z2150⟩,⟨(R u57 Z2956 57),(R (R (R Z7032 u6 6) u70 70) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,⟨Z1539,(R Z5066 u112 112),Z1539,Z1539⟩,⟨Z2352,(R (R Z6029 u6 6) u70 70),Z2352,Z2352⟩,⟨Z3200,(R Z7417 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z4348,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,(R Z5292 u112 112),Z1763,Z1763⟩,⟨Z2594,(R (R Z6887 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4502,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1937 101),Z5463,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2833 120),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,⟨(R u91 Z1430 91),(R Z4650 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2198 108),Z5716,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7134,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4178,Z781,Z781⟩,⟨(R u27 Z1558 27),Z5089,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2386,(R (R Z6058 u6 6) u70 70),Z2386,Z2386⟩,⟨Z3245,Z7482,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3524,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1063,Z4388,Z1063,Z1063⟩,⟨(R u4 Z1822 4),Z5342,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2651,(R (R Z6906 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z498,Z3743,Z498,Z498⟩,⟨Z1352,Z4532,Z1352,Z1352⟩,⟨(R u101 Z1988 101),Z5496,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z6991 u6 6) u70 70),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z690,Z3951,Z690,Z690⟩,⟨Z1501,Z4682,Z1501,Z1501⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z5772 u112 112),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z3106 57),Z7204,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z806,Z4242,Z806,Z806⟩,⟨(R u91 Z1597 91),Z5128,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2431 u112 112),(R (R Z6084 u6 6) u70 70),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3276,Z7565,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3575,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z4420,Z1148,Z1148⟩,⟨(R u37 Z1879 37),Z5387,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2714 37),(R (R Z6924 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z4568,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2096 121),(R Z5566 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R Z7010 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z723 u70 70),Z4088,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1517,Z4730,Z1517,Z1517⟩,⟨(R u101 Z2313 101),Z5814,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,(R Z7279 u116 116),Z3172,Z3172⟩⟩,⟨⟨Z894,Z4275,Z894,Z894⟩,⟨Z1644,Z5162,Z1644,Z1644⟩,⟨Z2488,Z6364,Z2488,Z2488⟩,⟨Z3317,Z7740,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7810,(R u65 Z21 65)⟩,⟨Z936,Z4322,Z936,Z936⟩,⟨Z1733,Z5195,Z1733,Z1733⟩,⟨Z2574,(R Z6614 u116 116),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z437 65),Z3642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1238 88),Z4466,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z1904 101),Z5431,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2791 120),(R (R Z6948 u6 6) u70 70),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3830,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1401 27),Z4618,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2157 108),Z5677,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R (R Z7036 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z766,Z4138,Z766,Z766⟩,⟨Z1543,Z5072,Z1543,Z1543⟩,⟨Z2362,(R (R Z6034 u6 6) u70 70),Z2362,Z2362⟩,⟨Z3204,Z7444,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z999 4),Z4360,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1788,Z5318,Z1788,Z1788⟩,⟨Z2604,(R (R Z6892 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨Z478,Z3694,Z478,Z478⟩,⟨Z1324,Z4510,Z1324,Z1324⟩,⟨(R u37 Z1960 37),Z5470,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2839 120),(R (R (R (R Z6967 u6 6) u70 70) u85 85) u116 116),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z669,Z3874,Z669,Z669⟩,⟨Z1461,(R Z4662 u112 112),Z1461,Z1461⟩,⟨(R u108 Z2205 108),(R Z5736 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3063,(R Z7163 u116 116),Z3063,Z3063⟩⟩,⟨⟨(R u8 Z786 8),Z4184,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1565 27),Z5093,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2394,(R (R Z6064 u6 6) u70 70),Z2394,Z2394⟩,⟨Z3258,(R Z7495 u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1068,(R Z4396 u112 112),Z1068,Z1068⟩,⟨Z1830,Z5357,Z1830,Z1830⟩,⟨Z2661,(R (R Z6911 u6 6) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z505,Z3750,Z505,Z505⟩,⟨Z1356,Z4544,Z1356,Z1356⟩,⟨(R u101 Z1998 101),Z5501,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2924 57),(R (R Z6996 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z701,Z4058,Z701,Z701⟩,⟨Z1505,Z4690,Z1505,Z1505⟩,⟨(R (R u108 Z2275 108) u112 112),Z5777,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z3136 121),(R Z7216 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4252,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1616,Z5133,Z1616,Z1616⟩,⟨Z2437,(R (R Z6092 u6 6) u70 70),Z2437,Z2437⟩,⟨(R Z3285 u56 56),(R (R Z7601 u85 85) u116 116),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3591,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1169 u24 24),Z4428,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u37 Z1885 37),(R Z5400 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),(R (R Z6929 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3794,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z4578,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2122,Z5578,Z2122,Z2122⟩,⟨(R u121 Z2944 121),(R (R Z7014 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,Z4098,Z729,Z729⟩,⟨Z1524,Z4992,Z1524,Z1524⟩,⟨(R u101 Z2322 101),(R Z5844 u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3178,(R Z7294 u85 85),Z3178,Z3178⟩⟩,⟨⟨Z904,Z4282,Z904,Z904⟩,⟨(R u88 Z1649 88),Z5171,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2525 121),(R Z6418 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,Z7756,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z7816,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4328,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1737,(R Z5215 u112 112),Z1737,Z1737⟩,⟨Z2586,Z6680,Z2586,Z2586⟩⟩,⟨⟨(R u65 Z450 65),Z3649,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4472,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u37 Z1908 37),Z5442,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2797,(R (R Z6953 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z639,Z3841,Z639,Z639⟩,⟨(R u91 Z1422 91),Z4626,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2161,Z5695,Z2161,Z2161⟩,⟨(R u121 Z2980 121),(R Z7069 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,⟨Z1547,Z5078,Z1547,Z1547⟩,⟨(R Z2377 u112 112),(R (R Z6042 u6 6) u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3208,Z7462,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),Z4368,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1811,Z5324,Z1811,Z1811⟩,⟨Z2639,(R (R (R Z6897 u6 6) u70 70) u116 116),Z2639,Z2639⟩⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨Z1330,Z4518,Z1330,Z1330⟩,⟨(R u37 Z1970 37),(R Z5481 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,(R (R Z6982 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z674,Z3880,Z674,Z674⟩,⟨Z1476,(R Z4667 u112 112),Z1476,Z1476⟩,⟨(R u108 Z2253 108),Z5742,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3075 u44 44),Z7177,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u8 Z791 8),Z4194,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1580 91),Z5101,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2404,(R (R Z6068 u6 6) u70 70),Z2404,Z2404⟩,⟨Z3263,Z7523,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3563,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1104,Z4410,Z1104,Z1104⟩,⟨Z1845,Z5371,Z1845,Z1845⟩,⟨(R Z2668 u56 56),(R (R Z6915 u6 6) u70 70),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨(R u27 Z1365 27),Z4551,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u8 Z2026 8),Z5515,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u121 Z2931 121),(R (R Z7000 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z709,Z4072,Z709,Z709⟩,⟨Z1509,Z4702,Z1509,Z1509⟩,⟨(R u37 Z2290 37),Z5782,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),(R Z7244 u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4260,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1629,(R Z5150 u112 112),Z1629,Z1629⟩,⟨Z2444,(R (R Z6098 u6 6) u70 70),Z2444,Z2444⟩,⟨Z3294,(R Z7693 u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3614,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1181 88),Z4436,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1891 101),Z5405,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z560,Z3811,Z560,Z560⟩,⟨(R u91 Z1389 91),Z4586,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2137,Z5596,Z2137,Z2137⟩,⟨(R u57 Z2948 57),(R (R Z7024 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z752,Z4110,Z752,Z752⟩,⟨Z1531,(R Z5014 u112 112),Z1531,Z1531⟩,⟨Z2341,(R Z5852 u112 112),Z2341,Z2341⟩,⟨Z3188,Z7365,Z3188,Z3188⟩⟩,⟨⟨Z909,Z4292,Z909,Z909⟩,⟨Z1655,(R Z5176 u112 112),Z1655,Z1655⟩,⟨Z2544,Z6512,Z2544,Z2544⟩,⟨Z3335,(R Z7765 u116 116),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34814 ok34814)
