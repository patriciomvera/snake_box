import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 1153043565162250332) (lf 90117)) (node (lf 3959775267) (lf 1144050653250650119) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 1022399588180606988) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 7674521155976508391444) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 139648580960368) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1022420480512458788) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 7231871356900223533078) (lf 2007267) (lf 2007267))) (node (node (lf 151736094466052) (lf 1035923578652311557) (lf 151736094466052) (lf 151736094466052)) (node (lf 1405189058262892584) (lf 9150548929844295155764) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 136903762043081) (lf 1044959922079203408) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 1153024869706203172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014031999119) (lf 1144026464464650316) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010416) (lf 1026932872743518284) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 8117450174931155845132) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 1153024871048380472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 12685025445) (lf 963869286907691060) (lf 12685025445) (lf 12685025445)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 6936768486617095995412) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 95668115906606) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 8486340039101441851438) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449541) (lf 1022418282294476848) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 8560117995003019984918) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 981883683873701940) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 1116991671688364084) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 140753059471464) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 7674692302657953431590) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 981902374027870294) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 8559955861018387841038) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8191210156016643063868) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3375457) (lf 1155205) (lf 1155205)) (node (lf 34637904994347) (lf 1144016570537721914) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027382927) (lf 1022424877485293588) (lf 14027382927) (lf 14027382927)) (node (lf 1941709) (lf 7674692292762348781588) (lf 1941709) (lf 1941709))) (node (node (lf 10671497359) (lf 117658348077063) (lf 10671497359) (lf 10671497359)) (node (lf 134702322458773) (lf 9371927869829187059758) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 1022438074040942648) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 1153035863883120662) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 963872583899070522) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021045) (lf 9371909862027747311674) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 6493929530858903093260) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 1153022671488221232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 1035953267547095140) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 9371972930014716657754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 6789194530728616263694) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 1153043563014766652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 96218744414351) (lf 1035947771666677850) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 1153042460818767892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 136350046150776) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 8412553066105004310580) (lf 12819259559) (lf 12819259559)) (node (lf 118211661586583) (lf 1022431477776384068) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1153035864151556122) (lf 2039929) (lf 2039929))) (node (node (lf 12684796045) (lf 963882479503720524) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866543) (lf 9298276008120105762874) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699579551) (lf 7231916387398939181068) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 8560172052492199690288) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3825606697) (lf 1135033558256893957) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1144039658134306916) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 7674728318260832927758) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309873) (lf 1153042464039993412) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 1532075) (lf 810743601041932334) (lf 1532075) (lf 1532075)) (node (lf 42336231399437) (lf 1022418279878557708) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 8559982885914686996500) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 1482931) (lf 6862999539014284247086) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1022438072698765348) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1153012774138593302) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 1135002771930857477) (lf 1220755) (lf 1220755)) (node (lf 16711622809) (lf 9150566944242804670516) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1022438076188426328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 8560226089090658467876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 855771350710796430) (lf 981902375571374166) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 1035940071998275660) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1153035863212032012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 15906349233) (lf 98966650617908) (lf 15906349233) (lf 15906349233)) (node (lf 130306155323533) (lf 1022425976594284558) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8117360107336654782484) (lf 1941613) (lf 1941613))) (node (node (lf 1207006482449645572) (lf 98966650789940) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538661720085) (lf 7896125293534955274286) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482261) (lf 936845486160740400) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 8117414151631694954518) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1035926877187244037) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 9372062981116543303732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 6789041407241773760524) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329366109) (lf 8117504232420335550502) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414891845003001860) (lf 1035947769988956250) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9371972927815693402198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 6493929531958414721038) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 8560172059089269456956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 112160790151244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966939847) (lf 1022438071625023508) (lf 14966939847) (lf 14966939847)) (node (lf 7584210991) (lf 1153025968144105492) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 119857371365383) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1035923579323858990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1022421581634715708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 1153043560464629782) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 1035930177937129530) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 8117243009348296425484) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 7674692308155511570480) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427555) (lf 1117018059967332359) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1117012562409291866) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 8117360104038119899150) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 8117459209618201296958) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1144034162723766362) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 1022424877887946778) (lf 7583965257) (lf 7583965257)) (node (lf 13577312604388730732592) (lf 6789095455934860443670) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 138549069406332) (lf 10403094675) (lf 10403094675)) (node (lf 16577454231) (lf 9297996781644673400884) (lf 16577454231) (lf 16577454231)) (node (lf 8191327264458147414166) (lf 1044959921273897028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 7674593222366639472676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 103364428988556) (lf 1026932874287022156) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551768223) (lf 8486466156383682871372) (lf 140200551768223) (lf 140200551768223)) (node (lf 6376071249) (lf 8560081960708442816524) (lf 6376071249) (lf 6376071249)) (node (lf 9445881521099197104318) (lf 8117504237917893689392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879653543) (lf 1144040758115811430) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 1117019159479058534) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129425576) (lf 8117504219226196017166) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522869) (lf 1153035867104346182) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 11745452171) (lf 981880386882322478) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 1022435872064864268) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 6936714443421567451156) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 1532083) (lf 8486313017503677579310) (lf 1532083) (lf 1532083)) (node (lf 14564352197) (lf 1022413883576811558) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 7674638250666331865110) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1026919678603984948) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1022439175968505948) (lf 50033349713947) (lf 50033349713947)) (node (lf 9187586568371679461560) (lf 6789194543922755797030) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 999903581552427150) (lf 1035945571099918422) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8338874188302428700867) (lf 1117004865827897420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 1153043559793541132) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 8191291218610912624696) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 15906349197) (lf 918836589168787514) (lf 15906349197) (lf 15906349197)) (node (lf 8707800064226900869260) (lf 1022439170734014478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 7010591491709087449108) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 102265185673274) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593222676) (lf 8043744282121173909550) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854691476) (lf 140749300326448) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114357) (lf 1153025968278323222) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 1116991672560844852) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 8486421110491804434490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 6493920523659648335884) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050138345532) (lf 1153042462026727462) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12148088997) (lf 1117012563281772634) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 1117010363386036310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 8117243010447808053262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 1153030368875036732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 97318524510375) (lf 981902377114878038) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 140754333892628) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 1153029266679037972) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 126454441230341) (lf 11879456911) (lf 11879456911)) (node (lf 12416606375) (lf 1135002771931398190) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 1022438074309378108) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 7231916395095520575514) (lf 16712130775) (lf 16712130775))) (node (node (lf 102815008776331) (lf 1116994971229945914) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 9371972912422530613306) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 6789140486433576091660) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 8560136023695180660784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 1144039658604183652) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 9372063002007264231514) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 7231952417295469838350) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 1153042463637340222) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1135032461027147876) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1022438072027676698) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 6789140491931134230550) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 139648581034110) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 8412634130898297126964) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798001593970114710) (lf 1022435875957178438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1153018272636338212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990895282450497676) (lf 112159112429644) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 516157) (lf 9371909871923351961676) (lf 516157) (lf 516157)) (node (lf 761937) (lf 8117396131735627300876) (lf 761937) (lf 761937)) (node (lf 141304291885304) (lf 1153040263674527792) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 12416524453) (lf 138547391594608) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 9372063008604333998182) (lf 6107521091) (lf 6107521091)) (node (lf 1117020815994978472) (lf 8191345238716696985614) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391803) (lf 1153040265822011472) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025451) (lf 1135002774213197870) (lf 12685025451) (lf 12685025451)) (node (lf 100344827939107644646129676) (lf 140752723214348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 8560027921910960783380) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 9371756733043346669614) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 1022431475763118118) (lf 14161584277) (lf 14161584277)) (node (lf 1728691) (lf 6936804516513626652694) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 918833289090400308) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 1035926877858742324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 140754334482524) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1040507) (lf 7674674288259443916838) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1117010364392734806) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 9372062994310682837068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 6493920524759159963662) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 8560280143281303289912) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3473755) (lf 106501) (lf 106501)) (node (lf 1062952877965000844) (lf 1035930179480633402) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027415751) (lf 1022407285298987028) (lf 14027415751) (lf 14027415751)) (node (lf 15906676941) (lf 8560117993903508357140) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 112160790323276) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8486484154289517969454) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1022421581366280248) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 1153029266813255702) (lf 2007269) (lf 2007269))) (node (node (lf 1270046982567772170) (lf 1144013269854748677) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860085) (lf 9371864826031473524794) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 8117234002149041668108) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 7674674293757002055728) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1368103) (lf 1144034161046044762) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 9372081014206750490710) (lf 14430036163) (lf 14430036163)) (node (lf 8781695141208057757862) (lf 6493992582353198022670) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 1153035866433257532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 1117010365936238678) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074081079438) (lf 1022431474689376278) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718383) (lf 8117504222524730900500) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027202705) (lf 10604290160) (lf 14027202705) (lf 14027202705)) (node (lf 16577454265) (lf 9372080992216517935150) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415303) (lf 1022424880303865918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 1153024869035114522) (lf 2089207) (lf 2089207))) (node (node (lf 14832328853) (lf 1144016568994218042) (lf 14832328853) (lf 14832328853)) (node (lf 12819325103) (lf 9371981919621785370682) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 7674593209172499939340) (lf 14967070879) (lf 14967070879)) (node (lf 141304358887615) (lf 7305793455477668479024) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7046766631) (lf 126452763590758) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 9298194966416557129828) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 1153022669206519822) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1153030369411907652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 11879702697) (lf 1135033560538775654) (lf 11879702697) (lf 11879702697)) (node (lf 6107586627) (lf 140754333941786) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 7674584207470803320854) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 918829990555516974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9298077846437966217268) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510664) (lf 140752723689542) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283609) (lf 7231970443788607258660) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 122606218076311) (lf 1135019264605519877) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094107697) (lf 9150566957436944203852) (lf 4094107697) (lf 4094107697)) (node (lf 843875) (lf 1153024868095590412) (lf 843875) (lf 843875)) (node (lf 17249042680) (lf 1153043562209460272) (lf 17249042680) (lf 17249042680))) (node (node (lf 15637881001) (lf 139646433361927) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1144052852273938544) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 6051207677487115059220) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 1153049061915164752) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1153049062720471132) (lf 155653)) (node (lf 3959775243) (lf 1144050653854679160) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1153003977911222292) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 1135043456143425656) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 1022424878559035428) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251))) (node (node (lf 10268876947) (lf 95666438012974) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043033) (lf 140751447810128) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956185305) (lf 7674728330355460833316) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 122606218043535) (lf 1144026463994478599) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7674701319752812838968) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 11879620749) (lf 981883685417205812) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323589) (lf 1022418280012775438) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 7010555462912068419604) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 95668115193863) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 837765195719196718) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564237461) (lf 1022420481317765168) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 1153022669743390742) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1026919677798285317) (lf 14429708439) (lf 14429708439)) (node (lf 103916399648923) (lf 1135006070466281524) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 140754334580840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 8117414160427787976742) (lf 2056411) (lf 2056411))) (node (node (lf 55528894308389) (lf 1026940570734198874) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 9150566962934502342742) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 1153025970828460092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 963882481047224396) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845521) (lf 1022425976996937748) (lf 16040845521) (lf 16040845521)) (node (lf 1957999) (lf 8117414150532183326740) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 117658348478550) (lf 11745239183) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 9150611976940543574062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1044959920468590648) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1153040261929697302) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698143899) (lf 981886982408585274) (lf 14698143899) (lf 14698143899)) (node (lf 1548475) (lf 8486484160886587736122) (lf 1548475) (lf 1548475)) (node (lf 1810637) (lf 6789077436038792790028) (lf 1810637) (lf 1810637)) (node (lf 9335178535360133824700) (lf 7010609521500759752752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005338443943) (lf 1035953267681312868) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 1035947768579670106) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6936768483318561112078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326231) (lf 1153049060572987452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188989886728814596) (lf 3408241) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 105015105872015) (lf 119857371545690) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 140752723296278) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992432) (lf 1153043560330412052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 138549069316101) (lf 1812127763) (lf 1812127763)) (node (lf 12819259543) (lf 8486340042399976734772) (lf 12819259543) (lf 12819259543)) (node (lf 122609976533143) (lf 1022435875822960708) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 1153042461221421082) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832279693) (lf 981896877879017548) (lf 14832279693) (lf 14832279693)) (node (lf 12819226783) (lf 9372080998813587701818) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 7674638245168773726220) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 9298276031209849946212) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 8117450176030667472910) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375413) (lf 1153043563551637572) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 1400971) (lf 837765198806204462) (lf 1400971) (lf 1400971)) (node (lf 51132727140421) (lf 1022424876948422668) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 1153006176934510612) (lf 1958125) (lf 1958125))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 12550840499) (lf 7527082325669036064814) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1044959919126413348) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 6789194535126662774806) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 1116994424494424216) (lf 9298140896832749518900) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 1022439175700070488) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 1153035864822644772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999886538786652302) (lf 1026938371710943318) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13624713411) (lf 9150621000632472748108) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 1153040261258608652) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 8560172056890246201400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 1116991674238566452) (lf 15906250893) (lf 15906250893)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194661) (lf 8560081965106489327636) (lf 7584194661) (lf 7584194661))) (node (node (lf 147339658502148) (lf 98966650126343) (lf 147339658502148) (lf 147339658502148)) (node (lf 93091568025198314593337380) (lf 9150503890549486485550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443285653) (lf 1022431476434206768) (lf 16443285653) (lf 16443285653)) (node (lf 16980582645) (lf 8560136009401529499670) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 1035926879402246196) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1152999579327774732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 8560226090190170095654) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348927599102173188) (lf 1035947770123173978) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 1035945569556414550) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 6789077437138304417806) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260687) (lf 1153029269363392572) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 91277957880799342247591950) (lf 1117004868378099788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13624729743) (lf 1022439171136667668) (lf 13624729743) (lf 13624729743)) (node (lf 8523735143) (lf 7674728321559367811092) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745353871) (lf 119857371734106) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 9298194936729743179822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1022424880169648188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1153049058022850582) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 102263507779642) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 8486529196882861523002) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 8559964867118130970636) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902529086) (lf 7969840213335401267248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15503515811) (lf 1117018060974129252) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 1135026961187209306) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 8191147080333092323342) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 1153035866567475262) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3359091) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 1035953269224816740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513271052884082760) (lf 1022425977399590938) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974965) (lf 7231817313704694988822) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 139648580960261) (lf 12013707411) (lf 12013707411)) (node (lf 16577257623) (lf 9371783757939645825076) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 140752723673156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496542763149099064) (lf 6789194542823244169252) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 120956615032972) (lf 1035940071326973957) (lf 120956615032972) (lf 120956615032972)) (node (lf 1144019321196232862) (lf 963882477960216652) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 778329) (lf 1153018271025725452) (lf 778329) (lf 778329)) (node (lf 9408965512754617893054) (lf 8191291214212866113584) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416524455) (lf 1144040758250029158) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1135033558256975974) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 8560226076996030562318) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277113) (lf 1153040265150922822) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 12550758563) (lf 1035923582410866734) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1022438071088152588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941675) (lf 7231862348601457147924) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 1466531) (lf 810743597954924590) (lf 1466531) (lf 1466531)) (node (lf 14564352149) (lf 1022418281623388198) (lf 14564352149) (lf 14564352149)) (node (lf 2056371) (lf 8117360108436166410262) (lf 2056371) (lf 2056371))) (node (node (lf 152833659912198) (lf 1144009971924451374) (lf 152833659912198) (lf 152833659912198)) (node (lf 32439015923739) (lf 9150611980239078457396) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 1044959922884509788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302006923448) (lf 6936768496512700645414) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140077751713934) (lf 117656670568534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1135019264605814860) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 1153049057351761932) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 8560226100085774745656) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 846773498378748044) (lf 963872585442574394) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707854109071898132620) (lf 1044959917650018318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 7231952420594004721684) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187981) (lf 102265185058823) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 963865985285799982) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070428668052) (lf 140752723509296) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549861) (lf 7674728322658879438870) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1116991671687872519) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 918836586081779770) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 7231790286609372577804) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1153043561538371622) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369314469) (lf 1117012563415990362) (lf 15369314469) (lf 15369314469)) (node (lf 12027736550504451858438) (lf 1135024762163953750) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 135805189808295) (lf 1153003977508569102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 7969930291925018607676) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 1026938373388664918) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845455) (lf 1022401787874983958) (lf 16040845455) (lf 16040845455)) (node (lf 1958119) (lf 7674737328758622568468) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 126454441230343) (lf 14026940559) (lf 14026940559)) (node (lf 12416606359) (lf 1144009971320356910) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881991) (lf 1044959920737026108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 1153018271965249562) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 1135009369605242938) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 1035930176393625658) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 7231862344203410636812) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953183) (lf 1153024870511509552) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2751782949) (lf 1144039658134208519) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 9372081016405773746266) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 7674674275065304383502) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 1153043563148984382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 7583703087) (lf 1144039660281905252) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 1022439171539320858) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 6936714444521079078934) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 810743599498428462) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 8486421107193269551156) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 1022438074980466758) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 7674674287159932289060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120958896734348) (lf 112159246647372) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228325425) (lf 8412697194487219961932) (lf 4228325425) (lf 4228325425)) (node (lf 729169) (lf 8560117989505461846028) (lf 729169) (lf 729169)) (node (lf 141304291885304) (lf 8191345257408394657840) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 15637749925) (lf 138547525812336) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 9372081023002843512934) (lf 6107521035) (lf 6107521035)) (node (lf 909421) (lf 1153042460416114702) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 8560280156475442823248) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 11879669901) (lf 1144009973467955246) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939109294114897932) (lf 140754333827084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 6789149498030877360148) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 98965106622469) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 7527109347266800336942) (lf 1482805) (lf 1482805)) (node (lf 14832836805) (lf 1022438072832983078) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056518695862450) (lf 7231952421693516349462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 963869285229969460) (lf 10671562903) (lf 10671562903)) (node (lf 94905178115550791936065562) (lf 9150620987438333214772) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1044959923018727518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 8117396146029278461990) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 9372081008709192351820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041039229092) (lf 6789068429939049660430) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 1153042463234687032) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3490139) (lf 172037) (lf 172037)) (node (lf 1062952877562298508) (lf 102265185501242) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14966989003) (lf 1022413882368851988) (lf 14966989003) (lf 14966989003)) (node (lf 1941733) (lf 1153022669609173012) (lf 1941733) (lf 1941733))) (node (node (lf 148435076464646) (lf 112160790339660) (lf 148435076464646) (lf 148435076464646)) (node (lf 103916265447573) (lf 981880383795314734) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 1022424879901212728) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 1153030366324899862) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064574753816586) (lf 1144013270325116980) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107765) (lf 8043744288718243676218) (lf 8389107765) (lf 8389107765)) (node (lf 1810651) (lf 8559955859918876213260) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 8117396151526836600880) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10846892702916925472774) (lf 1144034160575987719) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503777987) (lf 1026940569324912730) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 6789140487533087719438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 1153040264479834172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335879) (lf 3391851) (lf 335879) (lf 335879)) (node (lf 131404458762415) (lf 1135024764445753430) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065159822) (lf 1022435872735952918) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958063) (lf 8560226080294565445652) (lf 1958063) (lf 1958063))) (node (node (lf 936845489248256140) (lf 10604118023) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416508055) (lf 7527109350565335220276) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 140752723623998) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8117450182627737239578) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 963882476215304197) (lf 12684845197) (lf 12684845197)) (node (lf 12819325087) (lf 1116994970223247418) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 6789194529629104635916) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 7674728336952530599984) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3288670245) (lf 126452897808486) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 9371981942711529554020) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 7674692289463813898254) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 8560226106682844512324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 1144040759793533030) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 1022408385884373028) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 8117306065240637866006) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 963865986695086126) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9371864822732938641460) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 1022435876628267088) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283577) (lf 7674692301558441803812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 105014032031887) (lf 1135019265209892940) (lf 105014032031887) (lf 105014032031887)) (node (lf 499769) (lf 9298140910026889052236) (lf 499769) (lf 499769)) (node (lf 1876195) (lf 8117423153333391573004) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 1153049059767681072) (lf 3162371) (lf 3162371))) (node (node (lf 8560118009301034123428) (lf 139647037456496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 9372081032898448162936) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 6789077440436839301140) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 1153042465382170712) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1153049062854688862) (lf 90119)) (node (lf 1433771) (lf 1144052852743716988) (lf 1433771) (lf 1433771)) (node (lf 14698504331) (lf 1022407284762116108) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 6936669407425293664276) (lf 811051) (lf 811051))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 3959840803) (lf 1144050655398183032) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 7674593214670058078230) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 1116988374025961518) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 8412697181293080428596) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 140752723771472) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185273) (lf 1153029267752779812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592727) (lf 1144026464598868044) (lf 122608365592727) (lf 122608365592727)) (node (lf 4765294659) (lf 9298185946023162839116) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1153030365653811212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 1153025970560024632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 15906250917) (lf 1026919681690992692) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 1022420479036063758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 7231916391796985692180) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 95668115922990) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449493) (lf 1130506872374657072) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 7231970436092025864214) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 1026919680013271092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 1144013269855240244) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 5460875833932270125068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 1153024869840420902) (lf 2056379) (lf 2056379))) (node (node (lf 10773132748219717271556) (lf 1026940570868416602) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907840344261) (lf 9298140915524447191126) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 6051207674188580175886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 7674728343549600366652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 34637770743823) (lf 981896879556739148) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966988943) (lf 1022431474555158548) (lf 14966988943) (lf 14966988943)) (node (lf 7584211047) (lf 8560136008302017871892) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 119857371365381) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 9298185929530488422446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 140752723574840) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 8191345243114743496726) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1026922978682372154) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 981886980865081402) (lf 16980091067) (lf 16980091067)) (node (lf 2072797) (lf 7231799293808627335180) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 7231970450385677025328) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 125353251962980) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 9298194960918998990938) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 7010555459613533536270) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162395) (lf 8117450202418946539582) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 1117012564959494234) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 140754333909014) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153049057888632852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422740499) (lf 138549069389948) (lf 3422740499) (lf 3422740499)) (node (lf 12013854871) (lf 837768494254080052) (lf 12013854871) (lf 12013854871)) (node (lf 135804116066455) (lf 1022438074846249028) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 1153043560733065242) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832607381) (lf 981896878013235276) (lf 14832607381) (lf 14832607381)) (node (lf 17114325167) (lf 8043744298613848326220) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 8117360102938608271372) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099734106302) (lf 8560181059691454447664) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 1153029266276384782) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 1153049061109858372) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 918829992099020846) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 6493992585651732906004) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 8043591159733843034158) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 140752723410980) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 6936768487716607623190) (lf 2023603) (lf 2023603))) (node (node (lf 1253525) (lf 1135002771930857479) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 9371927873127721943092) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 1044959922616074328) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445854497302812360888) (lf 8560280132286187012132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581552459926) (lf 1026938371845161046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161600707) (lf 9298194953222417596492) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 8191345237617185357836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 7674737348549831868472) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 12684927117) (lf 1135006072748081204) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898132676) (lf 1022435872199081998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 1153018271562596372) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155211) (lf 98966650806324) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337364) (lf 9298077843139431333934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854691524) (lf 1022438073504071728) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114405) (lf 1153024868766679062) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393365) (lf 98964972896308) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 7896125300132025040954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 5534689831825006821388) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 1153040263003439142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148056227) (lf 119855693824090) (lf 12148056227) (lf 12148056227)) (node (lf 12027664485213765386246) (lf 9298194958719975735382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288167) (lf 7231799294908138962958) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326223) (lf 8117459208518689669180) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169870) (lf 1135019266887614540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939791) (lf 1044959918052671508) (lf 14966939791) (lf 14966939791)) (node (lf 7449927727) (lf 7969876226739257507860) (lf 7449927727) (lf 7449927727))) (node (node (lf 6420178585566483398790) (lf 125354929856612) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 9371981913024715604014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 936852083230507068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 6789194537325686030362) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698373275) (lf 102263641997370) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 1026922977138868282) (lf 2072765) (lf 2072765)) (node (lf 8523604059) (lf 6493947545257412608012) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544902398014) (lf 8117414165925346115632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503581351) (lf 1135032459349426276) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 1144034160576168026) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 8560081961807954444302) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 1153040264614051902) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187973) (lf 3391859) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 125354929684580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 1022431474957811738) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 1153006177068728342) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 139648581017726) (lf 14161191059) (lf 14161191059)) (node (lf 855785096216887446) (lf 7896125296833490157620) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076770979996205891734) (lf 140754334285892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956300009) (lf 6936768495413189017636) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120958896783508) (lf 1035940073407561804) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228358201) (lf 9150548943038434689100) (lf 4228358201) (lf 4228358201)) (node (lf 778321) (lf 7231952416195958210572) (lf 778321) (lf 778321)) (node (lf 141304359002361) (lf 8560226095687728234544) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637749927) (lf 136348368306288) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1144040757645934694) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1153035863346249742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309881) (lf 1153042464174211142) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 95668115734574) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 1022439170599796748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958115) (lf 7674584206371291693076) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 1466515) (lf 9150395804158429397038) (lf 1466515) (lf 1466515)) (node (lf 14832787653) (lf 1022424878693253158) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 8560081966206000955414) (lf 1859795) (lf 1859795))) (node (node (lf 1252047976952643590) (lf 837768495797583924) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178124558541550665770) (lf 9298185932829023305780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961242) (lf 140752253116508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 8560081975002093977638) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2617548835) (lf 117656804786262) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 1144026463994773580) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644005) (lf 5534689832924518449166) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 1153035866164822072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 1062952877965000868) (lf 981886983952089146) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854107422429315212) (lf 140752723230734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 7674674278363839266836) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758505101) (lf 102265185689658) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740181) (lf 9298122879135705120814) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269451923604) (lf 140754334122032) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072821) (lf 8117450180428713984022) (lf 2072821) (lf 2072821))) (node (node (lf 50031738707987) (lf 1135006071070359604) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 9150503897146556252218) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 7305577262904345001996) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719037) (lf 6936804530807277813808) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369412773) (lf 1135026961925505114) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 1144031961552912470) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 6493947546356924235790) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 8117504244514963456060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1035945572643422294) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 1022424877619511318) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 8560181044298291658772) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 126454441500774) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 9298276001523035996206) (lf 12819308711) (lf 12819308711)) (node (lf 135804653084887) (lf 140752723607612) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 1153022670011826202) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 1135009369739460666) (lf 10403094669) (lf 10403094669)) (node (lf 8523341871) (lf 9150620990736868098106) (lf 8523341871) (lf 8523341871)) (node (lf 122610245099679) (lf 7674584201973245181964) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358953151) (lf 7674701315354766327856) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1035953266137808996) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 8117396132835138928654) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 1153049060707205182) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 7583703081) (lf 126454441312358) (lf 7583703081) (lf 7583703081)) (node (lf 5839151171) (lf 1044959918455324698) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 7010501420816051503126) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 837765197262700590) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 918833287546896436) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901719) (lf 1022439174492110918) (lf 8120901719) (lf 8120901719)) (node (lf 136905775325369) (lf 8117396144929766834212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421577519247) (lf 1117004866700378188) (lf 87421577519247) (lf 87421577519247)) (node (lf 516153) (lf 8486484170782192386124) (lf 516153) (lf 516153)) (node (lf 1585318752055656528) (lf 1153022669072302092) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 17249059068) (lf 8560280138883256778800) (lf 17249059068) (lf 17249059068))) (node (node (lf 12416589993) (lf 139646433361925) (lf 12416589993) (lf 12416589993)) (node (lf 1679563) (lf 1135043453861691504) (lf 1679563) (lf 1679563)) (node (lf 893027) (lf 1153043559927758862) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 1153042464845299792) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 12684976293) (lf 837768497341087796) (lf 12684976293) (lf 12684976293)) (node (lf 114912724082885) (lf 1022398488803180558) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 7674593213570546450452) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 126452897726469) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 7896044228741662457902) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482329) (lf 1044959919260631078) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 7674674279463350894614) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 963869285364187188) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124557991190806554) (lf 9298194940028278063156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 140752723886174) (lf 122610379350171) (lf 122610379350171)) (node (lf 1007675) (lf 8560118003799113007142) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 1135024762902249558) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 8412697199984778100822) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003056068993060733092) (lf 6936642382528994508814) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 8560289150480558047288) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3539291) (lf 303109) (lf 303109)) (node (lf 1062952877964951692) (lf 1116994972773449786) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14027415695) (lf 1022418280415428628) (lf 14027415695) (lf 14027415695)) (node (lf 16980484301) (lf 7010609506107596963860) (lf 16980484301) (lf 16980484301))) (node (node (lf 1215997189164187654) (lf 117658348077061) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973625493) (lf 9150566940944269787182) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 1022431476971077688) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007221) (lf 8117504223624242528278) (lf 2007221) (lf 2007221))) (node (node (lf 10671579283) (lf 918836587491065914) (lf 10671579283) (lf 10671579283)) (node (lf 12685107381) (lf 8486466146488078221370) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1153002877862707212) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 8191183127821809025072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 1144034161180262490) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 9150612001129799385178) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1153011674090078222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 8191345264005464424508) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598023) (lf 3457387) (lf 598023) (lf 598023)) (node (lf 131403519221903) (lf 1144031963700510806) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065127054) (lf 1022438071759241238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856913457) (lf 1153035863748902932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 10604306544) (lf 1204243) (lf 1204243)) (node (lf 16577405095) (lf 7896044232040197341236) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 140754334236734) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 8117504225823265783834) (lf 2023655) (lf 2023655))) (node (node (lf 14832328845) (lf 963882479369502796) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 1135009369001164858) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 6936768482219049484300) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 8117450194722365145136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3825541157) (lf 1117019160351539302) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1117018059967430756) (lf 14564270279) (lf 14564270279)) (node (lf 136904835916005) (lf 1153024868229808142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359023) (lf 1153035866970128452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 97318457376912) (lf 136350046027888) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761491) (lf 1022413883442593828) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 8560027923010472411158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 151734014066692) (lf 981880385338818606) (lf 151734014066692) (lf 151734014066692)) (node (lf 8120639541) (lf 8043744285419708792884) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 1022438075651555408) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 8117414159328276348964) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218076303) (lf 1135019265344110668) (lf 122606218076303) (lf 122606218076303)) (node (lf 499761) (lf 9371927886321861476428) (lf 499761) (lf 499761)) (node (lf 1892579) (lf 1153025967607234572) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 7674692312553558081592) (lf 3227907) (lf 3227907))) (node (node (lf 1400875) (lf 1135043454465704056) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1022395190134030348) (lf 1663171) (lf 1663171)) (node (lf 1007727) (lf 6936651393026784149524) (lf 1007727) (lf 1007727)) (node (lf 3375425) (lf 1153043564893814872) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1144052852877934716) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1022413881831981068) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 7231817312605183361044) (lf 614443) (lf 614443))) (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 3959840787) (lf 1144052854421438588) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 1022435873675477028) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 8117315072439892623382) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 1116988373152940039) (lf 12147925139) (lf 12147925139)) (node (lf 16711622825) (lf 981883682330198068) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 140754334384208) (lf 16711884953) (lf 16711884953)) (node (lf 141303956054201) (lf 8117504231320823922724) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365592719) (lf 981902375437156438) (lf 122608365592719) (lf 122608365592719)) (node (lf 5033746499) (lf 9371972922318135263308) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 8560226075896518934540) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 7674728341350577111096) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 12685025421) (lf 1035926880945750068) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301325) (lf 1022424877082640398) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 7674638249566820237332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 147335430619140) (lf 98966650126341) (lf 147335430619140) (lf 147335430619140)) (node (lf 31339638464533) (lf 9371783754641110941742) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 1022424879364341808) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 7674692293861860409366) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 1026919677798285319) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 9298276004821570879540) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 6493893502061884063756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 7674728331454972461094) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 1035947767908483077) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15369609413) (lf 9371927891819419615318) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 6124994650483552600078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 8117450201319434911804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 1035940075085283404) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 1022435872601735188) (lf 16040730767) (lf 16040730767)) (node (lf 8523751535) (lf 1153024868632461332) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671480971) (lf 119857371717722) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 9371972905825460846638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 140754334187576) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 1153042460952985622) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111123) (lf 1035930177802911802) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 9150566947541339553850) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 7674521151578461880332) (lf 16980353229) (lf 16980353229)) (node (lf 69826438225983) (lf 7305757426680649449520) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11745419427) (lf 1117018060839911524) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 9371981937213971415130) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 7231916388498450808846) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 1153029269497610302) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253511) (lf 3457393) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1135026963469008986) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 1022420479841370138) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 6051225692985136201750) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 138549069316103) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 9150422829054728552500) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571270) (lf 1022439174357893188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 1153049058291286042) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832607373) (lf 1026932874152804428) (lf 14832607373) (lf 14832607373)) (node (lf 17114325151) (lf 8412679180088710447180) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 8191147079233580695564) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 1153030368069730352) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342766245) (lf 1144040757645852677) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 9372081021903331885156) (lf 14564335817) (lf 14564335817)) (node (lf 1117020816129425608) (lf 1153030365788028942) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473717) (lf 8560226107782356140102) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 963865988372807726) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 1022431474018287628) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 6789140490831622602772) (lf 2056429) (lf 2056429))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 12148170899) (lf 8412526041208705155118) (lf 12148170899) (lf 12148170899)) (node (lf 14832836819) (lf 140754334023716) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 7231916392896497319958) (lf 2056419) (lf 2056419))) (node (node (lf 1482901) (lf 1135002772669693998) (lf 1482901) (lf 1482901)) (node (lf 34638576115739) (lf 8486529193584326639668) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 140752723837016) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812229816) (lf 1153049058962374692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581552459918) (lf 1035945570965700694) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14161633475) (lf 9371981929517390020684) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1153042460281896972) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 8117504242315940200504) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 15906349221) (lf 1144013272002838580) (lf 15906349221) (lf 15906349221)) (node (lf 8117504253868195217548) (lf 1022438071222370318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 6936804515414115024916) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 102265185058821) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025196665124454420) (lf 9371864819434403758126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679371776148) (lf 1044959919931719728) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2040053) (lf 8117423158830949711894) (lf 2040053) (lf 2040053))) (node (node (lf 14563877013) (lf 1116991671687872517) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 8043699252721969889338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 6051198665889813790732) (lf 6241869901) (lf 6241869901)) (node (lf 14020088513050675216444) (lf 8191345251910836518950) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15369281699) (lf 119855828041818) (lf 15369281699) (lf 15369281699)) (node (lf 12027736542807803314182) (lf 9371981935014948159574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 7674521152677973508110) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 8560181066288524214332) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 91277957943849737030778894) (lf 1144026466142371916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 140752723279892) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 8560172037099036901396) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 125354929872996) (lf 9731956877) (lf 9731956877)) (node (lf 12819308723) (lf 1116988373153480750) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038389123694614) (lf 1022431477239513148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 6936768489915630878746) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 1116994971095728186) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 9298185936127558189114) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7674539165976971395084) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 8191201142220318539824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486285992611741450374) (lf 1135032459483644004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 9298276025712291807322) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 1153018271159943182) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 8191345265104976052286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3424627) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 1117018062517633124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912656949392) (lf 1022435873004388378) (lf 114912656949392) (lf 114912656949392)) (node (lf 958547) (lf 6493992586751244533782) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 139648580960263) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 8043699249423435006004) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061472918) (lf 1022431477910601798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956299993) (lf 8560081973902582349860) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120958896783500) (lf 1035940073541779532) (lf 120958896783500) (lf 120958896783500)) (node (lf 4228358193) (lf 9298122895628379537484) (lf 4228358193) (lf 4228358193)) (node (lf 761945) (lf 7674674273965792755724) (lf 761945) (lf 761945)) (node (lf 141304291885304) (lf 1153035865627951152) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11879653541) (lf 136348502524016) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 9298276032309361573990) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129196200) (lf 1153040261392826382) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3359035) (lf 1153049061244076102) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 11879669925) (lf 1116988375703683118) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939109294114947084) (lf 1044959917515800588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056431) (lf 8117306064141126238228) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 9297969756748374245422) (lf 12550824099) (lf 12550824099)) (node (lf 14832787605) (lf 1022425978204897318) (lf 14832787605) (lf 14832787605)) (node (lf 1859763) (lf 1153018271696814102) (lf 1859763) (lf 1859763))) (node (node (lf 152837887811590) (lf 918833288956182580) (lf 152837887811590) (lf 152837887811590)) (node (lf 94905178124558541550665754) (lf 9371972909123995729972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 140752723869788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1024123) (lf 1153018272770555942) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 1117010364258517078) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 9298276018015710412876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 6051198666989325418510) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 8191345261806441168952) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280492531852) (lf 1026922980225876026) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898083468) (lf 140754333843470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 8117396136133673811988) (lf 16980484325) (lf 16980484325))) (node (node (lf 1679501) (lf 112160789856261) (lf 1679501) (lf 1679501)) (node (lf 99517816152213) (lf 9371909855430677545006) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854576788) (lf 1022420481854636088) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549813) (lf 8560172038198548529174) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707979) (lf 1135006071204577332) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 9298077849736501100602) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 7674512144379207122956) (lf 14832853197) (lf 14832853197)) (node (lf 141304224653533) (lf 7231952435987167510576) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526037914533249156) (lf 1144034160575987717) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 9372062999808240975958) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394278) (lf 1153006176531857422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 8560226102284798001212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 117658348290134) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 1022425977131155478) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2089199) (lf 1153030366190682132) (lf 2089199) (lf 2089199))) (node (node (lf 14026940557) (lf 10604118021) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 9372062977818008420398) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881943) (lf 140754334220348) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 8117414153830718210074) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845205) (lf 1144016568860000314) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 9298194943326812946490) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 8117306059743079727116) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887647) (lf 1153025970023153712) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825541159) (lf 126451354222597) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 9150621013826612281444) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 8560117990604973473806) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 8560181070686570725444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 1369155862660497448) (lf 1117019162029260902) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 5839151123) (lf 140752723329050) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 7231862349700968775702) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 918829990421299246) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 9150503893848021368884) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426882121) (lf 1044959921408114758) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956283625) (lf 8560118002699601379364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014032031895) (lf 1117004866834595916) (lf 105014032031895) (lf 105014032031895)) (node (lf 516145) (lf 981896876469731404) (lf 516145) (lf 516145)) (node (lf 827491) (lf 7674692288364302270476) (lf 827491) (lf 827491)) (node (lf 17249059064) (lf 1153042462697816112) (lf 17249059064) (lf 17249059064))) (node (node (lf 15637815465) (lf 139646903238768) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1144050653250650224) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1153049057485979662) (lf 893003) (lf 893003)) (node (lf 3506491) (lf 1153043564356943952) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 12684976269) (lf 918833290633904180) (lf 12684976269) (lf 12684976269)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 6789194534027151147028) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 95668115193861) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 8043618181331607306286) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832836757) (lf 140752723427366) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 8117396137233185439766) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 981883683739484212) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 9371981916323250487348) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 140754334498910) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 1153022670817132582) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 1144031962022789206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 8486484176279750525014) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 8117234003248553295886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 1153049060304551992) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 1135009371282964538) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 1022420479438716948) (lf 14966988999) (lf 14966988999)) (node (lf 2072813) (lf 7231970434992514236436) (lf 2072813) (lf 2072813))) (node (node (lf 148437156880390) (lf 117658348462166) (lf 148437156880390) (lf 148437156880390)) (node (lf 134702591025317) (lf 9298140893534214635566) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 1022435875017654328) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 918836587625283642) (lf 10671579275) (lf 10671579275)) (node (lf 12685107381) (lf 963872582355566650) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 6051207673089068548108) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 8560118009296671146032) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10847144904496058220550) (lf 1035953265466703877) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503909063) (lf 9298185953719744233562) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1153012773601722382) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 1153042463503122492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335877) (lf 3285391) (lf 335877) (lf 335877)) (node (lf 105015105904807) (lf 1026940572411920474) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978770662473870) (lf 1022439171270885398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129454063665) (lf 1153040261795479572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 136350046134392) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 8043618184630142189620) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631447) (lf 1022425980218163268) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 8560226083593100328986) (lf 2023639) (lf 2023639))) (node (node (lf 14832607387) (lf 963882476215304199) (lf 14832607387) (lf 14832607387)) (node (lf 105015911243935) (lf 1144016568390123578) (lf 105015911243935) (lf 105015911243935)) (node (lf 14967038111) (lf 7010555458514021908492) (lf 14967038111) (lf 14967038111)) (node (lf 140204310257855) (lf 8191237171017337569328) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7046766629) (lf 1117019160485757030) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1135032458745348196) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 1153025967741452302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 8560280149878373056580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 138549069316208) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1022418281489170468) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 6789149499130388987926) (lf 2023669) (lf 2023669))) (node (node (lf 1243022085866012676) (lf 1026916381478387758) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120639529) (lf 963869283820683316) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1022439175163199568) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238713) (lf 8560136017098110894116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122608365592731) (lf 1144026463994478597) (lf 122608365592731) (lf 122608365592731)) (node (lf 466993) (lf 8486529206778466173004) (lf 466993) (lf 466993)) (node (lf 1859779) (lf 7674728317161321299980) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 8560136028093227171896) (lf 3260675) (lf 3260675))) (node (node (lf 3959808043) (lf 1144050653720461432) (lf 3959808043) (lf 3959808043)) (node (lf 1794251) (lf 1022398488668962828) (lf 1794251) (lf 1794251)) (node (lf 909387) (lf 7231799298206673846292) (lf 909387) (lf 909387)) (node (lf 3408193) (lf 1153049062452035672) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p34399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443638e86290e561a9431d8b12a21711cc2a58512a21318fc3bc51078d8e192c3a45105839a09a2881c61d0d2a14a285bc835216d440632d8626a1ff170433150fd83ea0c2a85fc3e50101403e1fc847f0a6e14a2806c725201a0cbc8078297053242fa809c3450e4a18f480947c590f61f12839d07300c5403639286250426085480650fb83e617ba3f6c83f0fd943e623984caa1ef1b643b150f58b5e17b2871c64721c543ce3468328a1e3191c3a450ef90ba1822440c6d70ec51e163c28880a1db0a4484b501b8e4a406a84fc71b07de18d484f478b8f1621fc39650eb8196116a874c3a70859438e38d883521c642da86ac14121a9439632090e4a1cf08241a190e5816e08e2871c8330e921e2c335887f0e5543864478832a16f1c6c28b85150bfe42da86fc7190e9d43763648b1b152a2c04423c3bf201120d638b888d11221e2c3c2887f106a43723c3c787108d437628b85150bee19bc39550db88fa13aa86cc21502a242e286bc14121730d6c39290b8a1171c94148908aa1ab1c94148835b065542ae2408483006d13be10484eea0ff1b7c09182f689df28ac39290ab20fd13a6277868b09d1434e20083fd006d434638c872b219f424c866c7190d8e192c3a550cb8afa194c1df86db0b7943261fa90a4a18f0d843b250c586ca1d92861c57d0b02073a42cc78b10b2182241dc787107543064418834a17f10142018036a17b0fec1fb803697132e2441a50bb90a6224a85cc291066142de33a8748a16b15fc2c08036a167221c40fc869103d42c6230845aa15f198c856c8811106218a855c35b145542a680a8860a14f11f427647dd8fba223c43050a58c824182851c63f164d42861f78719213f22443c28835111a1e2c43f85330e5619bc289509d8c8e426e38c874aa0f70a44392835b041e41ea84cc35b04120a44392907aa12f1b7c09182f0a12b02dc11b5093a0ee2232848c6c7038a2c6a429c87910a5423e0ff82488e8f1d1c304508d81aa09f283ac75120ea0922845c35b0651422605b823aa10f121436f8555024613c23a4c7190e91421635a873aa107144c20b8833111e206a840c131061541fe148907aa0fb07fc1398248a0f705041985079906641de447887e8fbf21a43ef50758fbe21a444a507390be1e4a166c04503ce065c0db42c385861a141665071890a1492075c0ed01d61a6a02fc05f010e029a837c28b065141b636f8124a0d70a2417850098dba4022834c57d0b62189a833c6bd058d419683086270e46054a831c1e903ce08d2830c7250412189a82fc65307ea189a82ec05703d6020282dc5210c4d416602c83df0101415e2be87210daa1a6a82ac3e90e0a17ba3e7c87d0f9d414e00880050002018c1d6878d102321ec408504b8e2e412428b8317106619c43c5887f0e65412638b87ef0fee1e2c3c3887f1076145428b866f0bee1cca822c20904760574197501f87d202022fac5f50e6621fc3c587ef10d60c54302867c8beb17d42fc867d062a21bc43c87f2a017196c22f4bd5911e1fba5e1d04b0ae92e263c2889090b7402c2954803819609aa2feca7517da1c6442d905117d62e2443f878b0fde20cc44689db178617f433a901f1005276e391853b13b52e268288beb17da1c648298b19171241541a3810f208a2f54318872b0a5a14d48249024a08b1af40da82cb0516411282ac3470d3a1a945ea8337036a043c5a9903585160b2a5c4d0350d3a1a945ea857b0c7606d42cf83a7171218d429a8730a0a71a9c19d90358e5e40d42988bc2a04b0d1c8125045a08a2d4a828c6b520a140a638f9028a0a318fc827c71f069a40a242dc54910b5276e0a1855913b516662bd859897571efc43887a895931b7c34d49db88fe1492401c80310b61c644ed904f17561b243a485fd0c86193c5e18ac90e460ffc065852b08b6117c24583db0781413e401904f209a2f0a827c80310b61c6429885fd0cea144c2ff81230e9e0d3c827485b8a9a153c5e18bab0e46050c42d504f8326032c1aa8ac8a03f04cc0a18bc30a6214522fec7190e9217fc3a6834f0a62144c80f847316a617f45d548038e3215242ac8bc30a62157c5d586c908e6200a826c72310b5200e3a485ff0a251e263c48802a09740544205049816e2e22823c7310bf20c52822d045066e1cba822c53117860cdc81a50438e4612142a983ff0a45410639184850aa60ffc295503f836a40f62bd83a70b3d40ee3928209065d40e610490378e4a0a4419450358e5e1cb429685350c5218c45c48bd5016e0e9c1fc8434a05f1c6481a47f18e3240bc3c5887f20461fc43c28891206b1d343a7866b0be61cb2811c3170ce2408a819c8912063220c3f8502f8e321fbc44683170cee1d32816c281062940ae2a2873aa05315143a150278c7e1ad439e5025821e05ca811c3190bf21cb2810c719106620d43c5878510fe224439585f30e91407e39287190e920a442ff864f0a2e2b24099820f066140763928133203708241a18291065d216e1ff84850a551d1e441885a8bfb19ec30085fd0e8e0cdc18a47478abe193c56480cb0bfe17f41a787470246064c09985310a2d406627a86c5202f1a8c17e86e8a02b223c44650138a82404635a8742a01f14a434c832ea01b14a4805c48b091a00da804c57d0caa07342de50078db21daa2f4c5390a45179e2f3807f0bd1) (ReplayFast.packedGroup 6 0x13c0dd4101807604021cec03f073906ae01e81aa81ff00ec07f40fd807603f21d7c051075d0ec602883b0875b01441d643b380a20eca3a6c7190e99169e2bc85a6903b220c40e48279106213233ec88f0cf9205e44788268eff217c3bf480d90be20323e8c85f0fa11e7e42f879e8f57217c3d5481590be205a3bec8710ef9202e438880a8fb321c43ec47bf90e21efa3d9c8710f65201643888148fd320143f4482190922082427c86921dd20fe4348866906321e443b47e590f21f92407c879109d1fee3fd880e90331fec41848098ff620623f0c83f10ad1f6e41f87e08fab20fc3ed47d3907e1f4a3e3c87d10111e5e43e87c68ef721ec3bd479590f61f5233ec86b0cf9018e3cb80628f1f1e54031478d8f1e018a3c1c78d00c500663c180188eff1dfc00c47818f0200623bec77d00311fe63fc880511321d4218ac71d06290c7638e831c862f1c7418b431b8e3a0c6a395c7170e551cce38b87328e631c5c39847518e321d4228bc71b0a2d146e38d851a8a271c6c28945158e36145228cc71b0a3116262bb85888b1715dc2c5458d8aee1632873c64121cd22063908880a0db015483650118e3e4042813c71f204d41c63919070a0df1c94837505583f241520e7c057039d0f0602c83c08ecf1c843b347658e421d923b4c7210ed11d8e39087628ed71c843b550078e42401a293c7230a4d1496391852486631c94198452b8e4614aa291c7230a4514a639185288bd31c8c2f4473f8e3e1cfa0cfc581033d0e462bf83908b7b15f42de412580aa0492066c0530199166e2bd859a8b3b15ec2ce45bb8afa16ea2dcc57d0b7116de2be85b68b6b15f42da41b7808a06da1d4c04707510ca6392832886571c94195432d8e4a0cb2197c725065d167e2bd859e8e871c7c3a147418e3e1d0239ec71f0e791cee38f873aa2f31c5c8bc500f8e46403a8b2c04522c9440e3919102a187015c861477b8ef6006204ec6cd22b1026e066809b013a189a8c6cad504e62fd28c5c3c10afe0e3434d51898d3603e48c24487890e122401b51879f7215cc7dd51858c3e187405190b4a23b447417751839f020dfc7a951818c96169a8bfc6810d121c2a8bec05300ae09a283fc29106b641fa8bdc54d14cd45e638d871917a545de2c0861f036e08da8bac6c70d922eb28b3c30922cd0476184811d05e545ae08e916aa2e71b44357917189fa1c3a565c64f0c962b2a38ac47d09651c4e389867f0e2945be20080c7014545b61fa845aa2d7140c27451698d5e11fc34d5167860e02028b2c069004e06da8b1c6af0a0a1c2a3c5c7170f1545868839015109541de38b9076a2bf1a94318872d8e2e1cb2815c6cd20554576020804504751cbe38b872ea05b07fc816515b8432189a8acc6af0e19446623985510a2941de39690772231455e2a887488fdf155c0a9478b8f161fba8aac88b0f120e02867c717219e1cb28a9c28105554536358914ca2a31f7c3fa514d80860114144914ca29f0fd4218514d860a0b228a5c5851a4145260e98c9ca25344a4031514780c644a4055514597aa1ff28a1c043008e12cc25a84f30a5a15d28a0c47f0a7612d289fc29105dd21464348850a27b341c676840d18351e96025887b0f4a02ea89dc7210e4a09641b551398c9616923c8c8710f22018a412c82500c543ce03190f3034944de35286310aee0b2416381a1066616243969135909e21e4442513386ea3372898c129010144be12a81ce8f7721ec3dd512d80b21162436c88310da19f23c9c79300c51ec643e87b0a257018c05391298f361e3a886d10d198d449e06f8114a24b015402b82f6a2471aa4437c87910de19f2890c87b0f49447e363864b09da13ac2a483ab0ea242ec2d2479b90fa1e6a88ec18505e5446e02280471a46323c2c28ceca22b0cec19b8ae0a2271e6c43e87bca21b0dfc65a5109934a268c04050f780c6069c879c7cf0f1d1e4e3c980fd10be1ed2412c79110e2209286ec9d113aa0202863c0d30101428e0988080a1231c7c2a29010896f0bdc17780ef02520492257c4af0d0612da842c299052e42f2815c7210cb2431a446c7210daa19443b245398e4614e4842485d8e3e1ad481548338e36153488d4313862613bc573482ba1e61d923a7c87910550c4e18990a28bd311fc2f4474b9fba16147854609900a1fe2189c3130c122ca42b18a2a8c132c8432383130a92190457b871d06a61d3c446888f10fe14d488643138c822bdc38e90f71652447c886887f111e2234189860916121d2c33b833706a6444a3a5cb210c8e4452304cb210c8e43742a88b01212244743a54313964243dc594864115ee447c886887f111e20cc443886910ba191c31d8b130aee1c74314847108fe2c241f786090a32144c18983110aa244248488b00a23f14cc88f847f161142463638b1b0d7e183430583bf224242442de51218c761844306860b077e11542da83e90be1442659090f71652191c38e874b0c762c4c35285770c822bdc38e888d1126223c43c887f10de443433e8471223d21564348854a1ef4424307860b21ed447e308860f0a5a14cc2918b08a23b13bc1a98ae6a2370d4c3a750dd89de2b9c38c87490e9e441c1ab90dca23322343f791178e321d2c33b8314a22b1c641a9874aa2271c74308860f0a4614ac2968133221a0c5c888cbd510fd443e331827104cd)) (q (ReplayFast.packedGroup 6 0x6aa98ec0f50d354c6e06f80fca6331bc42f686db0a114c5e0cc81b6858307cc01880eb05824c562ca81b6a627165c2f847a180c206943e987b70f424c0e07f800d014d003e007801326054c4697781a4a61f01dc2f5530d8b5617b2985c7b50f3e02aa984c2df05a61a6a983c2e50d354c163ce80a6a607029c980d28b01f94bfe23e86df09d54bf60ca81a6a5f7038407e52f990d24bde3de92f58f6203f2979c1bf25e31e543e652ef8fa61eda976c7af0f2a06fa96ec08525b94bae3cd87a6a5d303fc94a8114a5cf0a3c01b52e5810a02f2971c0df01764b8695c87a8a5bb02ec96e87a6a5bf038c09d81150f7e1f2296ec79b01514b6e04380a702761f143cc5117a02a2f5488b52d98d2e1a2417952d7a1364b568198314a5a70ffc2ac852aa5a307bc0db50afa15e1caa967c6d305dd4b3695d80e30f521efc08a50bf808e42fa965c01507594b2641886e6a3ff15448ff52c78d8a13d42a584c8a58b17cc84d52c3a26a161a960c67706294afe0718112a57b04b415d830aa577023405d52b98f7e044a95bc03b007e00f470952b589061a6a959c20504d14ac636e85bca55f0f4c68052ad8ae633ba955c7d30f1d4aa62f9872aa54f1b1c86690bb10cd4a960ff824ca1130f6484452a39062224a950c1950349314e05d808d18a54a7e2a184b0a53b0eac267529b8e4a0a44564528585224a1294cc653039616f294bc0ff252b1ec43de52938fca0ab2948c29105e141be107906ea51f077c839528d8d3e1cba933c29106ba499c934432b85220d74195528b8f3e1ed2944c281066a0c5a943c07504f94a161ac820f066120be839882ea5071b043a6521f86c2487a417c82f09f149463699250a5030a441ac9240a4ff1b243a6527d839a0bda93dc6350e6149e60778124a4ef19d493ac5ff0a2549061079241236d49ce1489272a35b0c148d6527384120d0c1945271912e2224937d0df0e9a17cc936c66b0e5549ae32b92698db20d743b252678c360cc2932c63f0e79498e148869aa4a31ac492852618d8248f292fc6bd0d3541163279044a4bb194c36d83bf0b69496e1f585f0a4b3181c18e5257867221aa8d6c2892359495635b873c90e31b6432c8870a4a70a4c0e75251860a1c3a918d2310635493e1448305058949361028238a497081413552498d761a6a923c2050c4d49160da82caa0df0cfc8375243821e419a920c15f066148fe353919aa36b1aec8da523d8e56424c3a6519f8ca6467a91dc6030a2548e636785bca46f06d416150b7a04242da91ac1b50b3548ce41a874ca463181c28b522f8d7a043c259522d8b7e16da81fc6b9207d48ae353872ea45319f443f522784e2439a912c7910f51488e34f919aa443189411c521f8cb2083c415521d8d7a043c258521b88fa12c290cc39f0959485e0da8848a42b01d4237521385160b1a81dc343207548461178626a41f1ec43c6520d836a482e31d859ea01b0534806520987f247ca903c63f069a1d0a902c2090651480e1fc853d0a5120961ea81e5104a11aa900c83b112e1d328ffc6c10d3e47c28fec6310d4a1caa8fdc5470e8547e6104906ea3ef084c8fac2152155467e1df84548bd30fe48cf45398bd2184429c51f38c8202dc21951f1a042144c2fb85ff0e56424c3a451ef818609aa8f6c84310821e1480a872b0be61d228f5d0150a2617fc3a451e98b7e1c2a8f3c83b0a29479627986e4a3c711fc25651e1a1261cb28efc0d304d5477629b847f235e44bc1d383eb0a1204bc25a518fa31e22228edc72d23b3444418b51d78ca21b542de85b503da17c28eac81323a71f1c1cc51d190160e728e7d0c10a2547361cb87fb00c5472e3508586a393150c21643a58c720e942cc486d90da224214fc29f0b11471e17c82c4a34f18dc8d351c5813203328e1c6af0a0a1c3a8e0c78510e946fe0fc85eaa37b1a842e186e6a37707e42f751b983b21e428dbc20f065144be31c912ea36b06d416251b38f8e0e5a8d8c3ff08fe14ec29151af88fe14dc1d384aca35b1ac416351ab8f761e0a8d4c6b90b31469e3598598a1d318e487451a58c7a1cea8d1c52f07de21328d0c5350a7640028cfc53708fe148a8cec52f228d466e29a91998c6a1caa89bc639226d45de31e86b522ed465e83c872ea32b18d42999169232741e439548818cae22028c8c4d30a11463e3c38574a30318f48bbc5470e7545a62398533228f0fbc289513983ee17aa89bc6b9225f0e9c2cc50d18c6a14d4868512789ea1b9288fc1ff063944660fb85eea2171b34877c6570ec543163a784c888af186422b50a19e5a168c7f5508987120f02841c719223d41d601c9146a08f1c5c89b50458e3241d2816c71b2105408e39290448beb1c5c2fa488f8e2e411a04dc0530135220e2bd9176896f449425b485b8e46216a43ec717204520ae390882a90f718b485048798af2460208ec6d1023921de391916890e31c84862486b8e3a40b2434c04d224d219e2bc913890bf015c89748578e324462426c71b22152126320908886331c7418c45878aee161a2d2c5790b49069e01e81a6835300f40d441a5807a06921ccc03f07310e5e01f8396873700fc1cd40a78072029a054c039015102ae01c80aa822b013408a4117809a045a089c04d022502f602580bc8177012c05d40bf809602fa0dec04f037906fe02781be8377) (ReplayFast.packedGroup 6 0x3412a02c42107c20ea291ac0432469500e6458c4d054e330aa00c0630ff60e729ffc3e101ae109423753fd8af615f403580690bd54fee660837f19594d5606b9354a7f304c404081f503e208da9fbc0c921694fd60f881b6a7e707649b453ef8d521614155537d998a0dfc659530799ea342c2618c5ea46b03a404990b4a38715ec2be807d00f617aa87ac6b30e8527260a58147006d241e32b8563200d1ee632386c1213516ce35d92348b63028407a815289cb153c59d449987be43d202ec04d1b6601440278de71b7e1ee42d785b10b66139402e870b26fa1c3202ecc35186e013c6df80511bce1ee42d984e50b5e017424c8def05ca4c8c5004499809e36fc16d8dd90f720b9c6ef888d120d017602e804f1b7e0b6c6ec8c35186e01446f387b90b6613942d78df7059a36f48e18def13921b8c49982a71b46126498351c3809e36fc02e82cd1b7a30d461b80511bce1ee42d984e50b5e37dc172869b2646124c8e144e580a2379c0278dbf0f7216bc6fb85b300ba30dc61a86850d720b6c1668dd91b7a13946f79323094a470e6f293f31b451ee602e804f1b7e01446f38055186e30d417582e505b637648e184db09c245cc6f786b9059a1ee46de84e51bed470e6ec804f1b7e01446f390891bca470c35786b9059a36f43dc8df709ca16146f78927094a0ad23dcc1ed0f71470e0288de7211237640278dbf186e462c1ee83df238637bc4e49329859a280631d8598939337dc6f28dbd0b3a27223dcc3df0bd9139635c86af13921b8c6f2893309560ad61538da280bb013c6df80511bce30dc61a86bd00ba0b94270405d8d7a013c6df80511bce30dc61a82b500ba04a409593ef1bb237bc2d786e31bed017615a805d26521af40278dbf00a2379c02a8c3705d60b9416d918b1bb216bc6fb86e30a1237ba15ac05d26521af40278dbf00a2379c02a8c3705ce0bac1728ddf2316073444684e480bb4ca435e829b009e36fc0288de7000e30dc61a86e1056a368c07f87b9103228040288de700ba12e426d84f91bdd0ad635e8a010d7a138415a9172a653043c0288de707be37dc1ee8def0536013c6df800700b6368c07f87b70fda0b6c9948dd8a1eb07b487a49c98dc616144e453f3854e16144934a0180aa0bac17282db0e1a16bc8c54907809e36fc0288de70b5e07346fb86e309cb28041aa890689c31384272869aa7e3373c1bf8dd8a7df01f41e0838d05d64c1a9f6d06d260d4b1e23992c6a7d70a5c1098328a7d3167c0f98598a7cf18e41d0859ea7cb190411d53a58d424e929f1c0d501b210c20c9c05500a6064a9f0c4730a354f7e1ae9006a7bb15f436d925e8f971eac3e5525f88fa497a9edc6c908e64f5a9ecd1e10e914f5e29891f0a7ab41e428c53d38e56470437241bd83be06f29e8c887107e19829e7c661215a1caa8abc6c922ad498e3699262a79b11849e5c5bf0cc14f262e786e4a78f0a8c2c4505f8afa417a931c72524c54f1680a9106a5cf081c10592e6a07b1ae481e53c3839e0bba9d1d3a30dc94f0684d860106294efe373883110c9454e17e9152a77b173c33153bba546426a9dcc3e507514ede41d88890e6145168a28380a76b1c8436c93b385121a6a9d8c5bf04e2198a9d7c5bf226d4eb636e869aa6e7191c36085cf2716426a8fac69926e647d4197503f8c8240fa8e3c8951126214441885890dce06848e3539ba73622529d5c82710c54ea69648892a25f150c1d3912f095e12d41f593a788fa14229d2c5cf0b0d4e8e413887490f7191c2a6887b0e914e8631c842d086a166406b85e50bc602029cfc47f0a7648729cec5c10b0d4e6e41f8662a42f082490b53998da60c1483553978d4e0ce43965395a1521d229c9c14d201d4e462d19002a71f119c29a8574a71b0e9c25a52358c7648d29c5d0a90cc14e261b38124a70f11bc069845ea70b03c407986f18dfa1bc434d5383848e06ea9c0c2a703494dfe82f83c0a6fb1c2437a82db0b6d4dee07980f10d35491e1fa865b248d1eb640487aca6f3195413353778256136c092537581be03fa21bc5eb247217c2217c4370c2210ba9b9c29704260cba9a0c3c5070a03f49a08396a6e318ec2cd536f807204043da879f20e64db600280a8a6d716ac26c83c0a6d300e402680df0f254d9e309862508654d961f4846ea6730fac99c53638f8e1ec403080fd020200540d1839a88bb1aec2cf445788ae11723edc6510ed509de3c787db04ed4d862b98ffc837b013c01e819521ee06f43ca87cd0f0617440d3535f872e1e8e3fd87a2a6bb17bc9adc07b0a114d662b58f70a6af036423750a180ea14227ffd0a11ffd4d56213846e883f107c237528780f64a1a9a9c113002606ea9a8c6570c4d4d3e3d3934d8f36029a9a5c27d03ea07dc38952098a7a48229a4c67f0d1612c29a3c60b0c3210ca9a2c6d921dd491e3209246a687143496d53418ff61ee299fc6d90ecd4cf632f9004a1ef00f42e585c121ed4cee2e08398a6731c242f747a5811a1e92857c62d215d4cde1e58790a66b01fc13e53338c5a1a9c19d872ca6630a24967532f8dba19540e685b6a65b18fc35bc6b70e85107e20f84290c4d0bd60ee803d009a41ca176c2f50d1a0bb2995c1f907d61c242f853298dc60c02993c3010b8606a2992c5090d5e1b3c34d53238922128434d53218c8210d298fc7b50fa2))) (q (q (ReplayFast.packedGroup 6 0x75c78982eb1d1a074406e8ca3194a52c407480ed05823b3c33f85ad275a08fc36985ed0b22044c3e087ab28be370c1308239004a0074067810301014eb601881cf052a4eb295ac2950d3549261698f4a895713e497a882c893304c4a50412d994a328ca6a8eed03a63c4c16e8295005600c400e80250066077c7a884ab0b5e536c243869b0dfe126492480dd05d63a3425c812d022912aea6a8eed03a63c4c16e81df1ea20a546518ca509561bfc95a44ab9e8e535477681d31e260b740ef8f51052a0bac746806103a203740158025003a00c46518ca5095604c41f594d90972121c08a869b0f82128440a8f45070a0ec42d085ed24925282255cf4729aa3bb40e98f1305ba0a541758e8d01ba00ac012801d0062328c6528f4b098604543de87c10f622054855869b29be3d1425594d0a9bf0184a6ec385075953561758e8d01ba00cca6a86dd05ba1b4c36f8f1303b23d44a6c8f4b29b63d1c26181150f7a1ec43e394dd05360af407f8e20a9bb01840e88031036e160c2cb8f45070a0e6aa6dc3df0781536609894d787d61422a6acca519460a54241869b057e0bac74680dd022600c40e881b70d5a04b63de87b101ba04b4a68c0fd1c4104b60e8812d061552e650081b6a963388417593159d1a165606e94b085d707446518ca505d63cd416d82df1e2607640e98f51262a3bb2175d4b9194632940eb81dd03ca3c4c7768f5105d616549bd54b981ce52e40789066a97352e47a894d103a2328c65282db0dba3c4c98a81d31dd95346a688f51297307640f294b8a9a307446518ca529a24dec35d86b10bda0fa41f58f4929a715cc7a554d181ce03c4a67c67f05be0b1a98ac0f300624dec15f9314a4930a2492454cd81be12e497c54cb810e02a2a64c6d70aba51daa63c3c7075953160fc8080a98714eca60c47f0a5152fe24d8f44a97b104496e54bb8882370aa5ccf3505b63c4aa5ac61108bd52be04280ba9e874dec09242d3994652bc24f849b093a15142478e211e8a0b4c7a483cd296a3d0c7a987070a121dcc9da94249e873cd48c183751e8652e4a5d87930ada07947a78f510eb61c0c3b954bb9946329406f82e91d1952e6027804d1e260b9c74654b5825652d2169d4af093e3884247849d07ce52d46518ca502560ba428486d31e861a6c16983751e6952de098905ca95f3d34a5785671e9d0ba617182e90d3552bea57810d025652d471054af9e9a15c47a483e71ea6142438387031ea252bc710816d291652d674694b381be52c607e87af0f765112a57cf3503ca128c0848f45007e0f44a578e8d009a1e34839949b0f8235740aa92bf1d9d52be092818506ea3d0aa56c7090e06460aa55c0e703020492a54c2d9059e1a6a82cc1f320b1529e1e284411e8d526e3cd87c72935529623f8524a94723c44768080a94307e4185549f87ce1422a4ec493094a4c22a4dc411072e0044054533780a24cdaa4cc01d004a020200dc01b0046020215fc2bf05661a6aa45c17929154c0e3cd9302a92f4deca36438b87160ea2a4ac6d10d9e0f02a49c051070a4732a48c2b3036d523e0fc85eca91b422404bc6530b6d025604a80970c4d522e26b9278a913165c1d45487848e02f23c9c03b0f25521601d83d30f25520e1c285a3075d52060bd91c4a8ff10340545279825649e2a3ec47d09e110f621e84470c4d51ee1f3846ea8f30f141c283ad072e1f1c40954778cae1daaa3ac33506a221aa996c69f0e5922062ae888088a30d24996444b88961144313547384a60974313547182f249e2a37c0e1054e03fa989c3e5262516562ca82cca8db04ac26b8124a8d7013c1e585a30f1e1f540df5469807a01341eb928ea8cf137c0798124a8cb074c0ca81a8a8c711f427e86af0965407e06c901ea8c300fc1e79072a8bf023405e545d99720dd46645063a0c6217c178545ba8b6328c1bf8cb6a8b70dec1be8ca099730dec1b88cb8a8b300fc83954579a1a15ac68d5455813242d2a29c4c325995146637857318d9512630f9448a89f0c149fa544d80aa015c96c544b80a60194137827c987f30fc63f8cb7055230f2a24c23b190208e2827c63f0d02413aa23c40d0155511606f8112a88720fc41c54398b822e2a587c57b0afa2c3c58985c916214526a1c8ce9079a340263dcc7b2292322a0d2c0130349510615492a0a87f187c8ae86950d2e15ec3408057059a42d416382db01f150f63da80fca877033c04880cca847021c0534c818af616049684b1ba8462c6a61fcc81187e0a8c61c4c81854a0a9c6404c7b83be076463d543987aa0f446705437832a43caa19d4330f1950d63c8878d0f3a4c0e3d89302a8671ec408054318f221ea405d542f81a2096413e542d857a4fd2a15cd010ae63432a04c65f281132466488caf03aa3272648c1e303b23242a05c3dd2815342e6858cfb0ad633fa685c5730ada342aa14cc470ae63112a13c07700ea0c2aa12c07d00fe0c2a9b9c62b26e5508e2e08b20a8431eec08953f58af616049fa541f80a2013462b541d8d121a54276843f09d5506e060845aa8331a2434b857d0b02073c1b282f0a82f505c2b985711a11505e67e856f19f550562bd858103e606daa09c1f3046d50462a5940f88e61452441c06d00ee035c06c8882a81b15ec2be91bf22724df2a05c57d0afe134c1e05409848609daa03cd0f0ae6) (ReplayFast.packedGroup 6 0x534e32a85b8a9a30fa4a5fc1f70be152ee35c859ca963024432d80cca95b1b6c2dd52fd83b2161497e54a78d5a166a1ccc07f00f2196c13e406180c202ac3d18398a92b196c22c43978b2e06da005c03f10161e440058396a90b03448e2539d8c36189422f5385801e1e829b5c2a70201475e8eb85e6a6bf00a41d4501f83ee407a993c0a1013e189a992c28d006d4c7631a83ef0a66104a98ac65906d21d928dec33b05fa457c8e091bca6230a3414790d2a61b151c35b52eda0764184970c149028a42d2924c0d1013546de8568664a1eb09cc33150a1a576038c970506da2421eec05d800d022509b603c90a084cb09b430d8264849b19241264f4f8af2191442c4f4b97f62fcc56c8be71e8f17749974ad795ae40245f84f358c6e43d2789c89921bd3bb644388510b19329614891b6994718ac9ce44e18d3e4f621d9c60b0ed50bae09d82dd8f8a1eba169d06d28ce1a6a076c4e3024901d66518ca500ea01fc03d82dd1d1a0bac25c80ed1e960b4c28440ed81da0f241d98f4681db0b7474680e71c4203b406e84e102323d1a270c2eb0066138403a807f09720f040e2807500fe00cc17584b907821b746e144e180660b74746807500fe0bac25c83c10b42039c71080ed01ba07b40f981f91e263bb479a8195054e4bb407f42eb85ba3a340738e21007601d407680dd05d63d1c1d984e11ea207b40f981f91e263bb479a804f054e483c07f4ecf8f36532a270c4e11e960bac7a383b305ba3a340738e21007601d407680dd01fa12ac3da86e31e6a07ac789804f20e513861758f4705ba3a3403a807b00fe00cc6518ca509c10ece16e8e8d01e201d403d807f0066328c65283b31ea20f5c1e88f4b1e8a136c284949526450ece16e8e8d01ce388403a80ed01ba07b40f981f91e263bb479a82a701fe1ed43e892a085d70b7474680f101e601d403d807f1946329417583c9078a0f2c7a58f451ea21bc4250850909ba4dea175c2dd1d1a039c710807505d63c4c0f38eed03d63cd40778ecf28de0b7474680e71c4203b43da87b70fda1f443d7881100ea0bac78981eb1e6a079c77682a703da3d441d983ad002e4c9a175c2dd1d1a039c71080dd1e9e005c17583ac9e9f0b7474680e71c4201d47a783b30b463d440f981f91dda3cd415382dd1d1a039c71080ed01ba4c4407f4f4f85ba3a340738e2101ba0bae97a881285bb0bac25c82dd2491370e04b83c081ef03dc98e42dd85d6013407680dd098613047a38f4f087e3d241e98dc31d9e03a4710803b05b94be620792f7810a02a26e1c2eb09823d3c2618f47089e370c06e92e125754b8e2f3903d8c7240f2175c2eb1d9e03a471080dd25f14ad60ca81ba85d74ad47a4804d01ba04543e092cd1b861ef43d880ed05d63d1401f94a720e50bae9718f4d0ace0baa971c4a725f6388295ac04d01ba04543e080ed0ae615c47a58f4d297e184e01f83cd20e516b61c283c5072d01d608480748b2b0f7404045938072013416ed4210f05040e16e869a80eb01d47a581030ae63d22081ce2102063d4403a8f4b07ae03b406e879300a2012ca5d8f4685d711147a7407582063d4403a8f4907aa0bac7a38e21007603b42ca8e8d01de3b3c2c98dc3009616ae91292ba8b2b03b406e804d0f25164e227856d1e9d01d61758f47088238841758f4707ba009400e8dc300ea0204710812b262901d66528ca300ea3a3406b82c11ab901d603a83dd0066138607980f10b590bae0818f510796014471080ed01ba1e4a169cf530df21bbc9bd4261810e44a4a3f423d881a4d7ca3f410384c208f40818eed1c4200ec07680dd004a007427082eb1e960fac16980810a12033c06b84b91b863d2497b88691d1a03bc26d8ecf1e8e02341e3943085a704ac0988e8d1e6a0a9c06e80ff0f5e1eec08a84b905a5138617594ad1e950bae1758f4504c208f471080ed01ba52149ff8f4885d7388406e80fd0f6a08f4076946084c3098417586f71ea50bae710823d04c20bac7a584e101ba03f43da80ed28c23d142c985f089c303b406e83c30f250bae06e86fd09423d1427082eb1d1913861f5823d01da03740958793078a3d1c26d850884c3357406e8e21047a03b40158025003a00c40198ca3194a1e4c1e18261290a0f247a48f4721564ad46518ca50d1a16ac1e084e108823a346e182c1810a4b8a130ce21047a0374076879301fa1ebc3dd8f4b04c23d1424d817284c30f0c0198ca3194a0f147a3936b26f60b04746423d809a098474642338466184c11e4261806601440278f471e2604841ef85af078104660288792820716547468025003a040c1308f4907d2046404042618b2a3a342b98f4b02560fac98641039c42040c03c807504c23d24a69930d9c421654746810301da03746518ca5270a1e4c284805109b63d1a130c0ed01ba034c6e1804b0f25040e2ca8e8d01e203cc0198ca3194a0f0c0818f4704c23d141e78f4b025616b626d9325078116562ca8e2085d74bdc160c0dd022509861ef802b004a00740188597215606dc14786bd20ce1a6c379930c825b018c3fd839a82070f241e28f4b1e8a0fac0158025003a00c46518ca50b2e42ac0db828f26461bc436e85ec81db0bac746812d1e6a07947a880ed07be3d1c1f58f4b09860f947a2838500c2037408a87c1102a0eb2076c12d1e6a07947a881dd1dda)) (q (ReplayFast.packedGroup 6 0x4f22af6c3e3096957ae1c984b4a4ab18fc92a55e9868e2a5aaf3c65b2495579627a8574abc714ec83855e18c1222643fb883b08e615443a895df8bfe146aaeec62504d1576e2a6919cabb30efc27855d7842e089431355d5a4ba28e21fdc0af07f610caae9d4d523c157460ff95ceaa2f155c1ff95172b1d573e18a91110e655736a8585bcab9718b439551fb8c7a47ea914c577245247f2949d293110948ee442887f10de438491d53b1841a4ec2ae4c1430a4d4e8e2e793a327492e2636090f090af215c5c49156ab8f15f42f38d20a36b1b748da55c585020aba96bc3570c9e07fc96b46b786961adaae1c5490e99570636c95bf8cae1d92862d0c5112556f630d8238a58b4b1439553c1a02a2f549e054f58a7a53d2a6dc33929b556ee1409229272d56e636c8766ab6f18ac42755b582da05cc0498152ab674c9c0b455b18522053481d55af8dbe1214091855509d556b60cc869aaa7b0a4ca9e55aba09e18fc39182052a6d41c60a190708fe30d4c3f855a99f763f0c3718f80ab4f14fc22855a58dae1a6a293c3ff0ab2149a838c55520e1568e291815f0a551d9e3bc8766ab43011402182caab3f155ca3b54fd824e53f2acec3552b2d566e4449198ab331ddc39f52018aa2480442b55978c9e426aacac6470c5a4782ac9c7f311264f02a6dd4db10d556467cd837f1eed02d605a8432a66b01e499a558f8aae43baa6cc55b02865362ac6c20521c9562e1fa91f2ab130d9c803558783121d6c0c5529781be4a5aac2c3692b07158ca3b5581aa5610d2abfc2092649042e144810b06060b1aabec6510b6955ee4838a1eaa2709cca89557988c2115aab6c6d70cb255b2abbc6370b3d55c61399570aaeb0bf4a6f556d8ac255b2ab9c907146d55c63248664aadf011c022859eaadb0da43b5556b86ce048c2b08190aad30d4450d5567903e104a244c121091203e2ab2c36314d1054636e82ee829f1a24148835b21720544892814f2169558e09490fcaac30d8c887555f958207345e351b58ca616d233cc34723691816302867906294ec60e493b08d631b4c35883050e215576020804302d50d7e1ea8790865b0d7c196555b8d9e16d2aacd5271575489691292baaaaf015c02c85bcaaab189411b5553820e2e42aa8c3ef082d553e0a694ecaa9b065c179554b832e073a94bd2970225552607080fea9e7172436186e6a44b0f5491247d58af253ca3c0c7d50f0153ee14994faaa8f0ffc875524f8d62493aaa2c36324f9550e1a881ff06315506242869aaa7f048c0c6553d852a00daa9dc5192a73181c18c55378cb60ffc3135153866a454a986c63d261954d616a826aaa6735bc2058d6caa634eac33054f38d9621ba916c7df107e092433181b924590a3614694f2aa5f194436a85b6aa5b06bc11a54f3840e53caa95c6110c4a08eaa94c045008208caa93c65906ca401aa92c45b07da213aa91c62f0c562e12a90c3f508654ef631593bc806700cc0a9524581ee054a35dc6bb248941be1af906eaa3f055411d551d835a08eaa8dca7f04e628628fcc33d23f154661b0820f06592fae5fa8bdf0b862faa5f7c5cf17dd545e345852aaa2b1b4427552eba5d64b92a89c6490cc554462ee950f8d9e16da652c3591949543654282fd145d542e02c83bd006d425e148909720fe07ac0e75379839a4de293ec6dd24f954262e48bdaaa0f01540298190a7d34fa42f78598a1d7196c8755505841e0d7c19851cfa2ae11cc2a891cf1121540e42c8860aa0304a409254ff839a1b7499782ef0b7e0be437353b18caa099c9d885b6a73709cc9cd54fd81ce0492a7dc20d038e067aa7cd15f10fe2f5480a86a50c62476c18c86770c02426aa7bc6310d4a16223ffc6c10d3e1ffc3fe8785202a4b1439650f58c9243d2292d4f713921494293848d080a00daa7bc48b0806148aa7ac3f9016e4c82a79c1ad033d53c634a8626a9df0504a76c28b207553ae9cd86c106f2173ca74d3a90f714e6e323862b0f72173c9cd510f8caa4cbc0e685bf221d4f9e43f860127cd43fe13990fea9cf19342e090f4a9cb0534148832ea5a319049f292d104714efe9df8662a3c3478484d54e3a72e444492b441f81ae107a87bc5cd21ed4e8635693a0a10715e484140a18c420282a49c3c5292551ae0ec946aa89701a4a25543f8c1a50fa897c6b9225d4c661f19318a31701648c5502d87de40b28a2c3352289041e1a38106a1eb18b487a53ada1864eb2270c6c109c1164e071859289cb1534272533983f24ce29aec3eb26b9477635c91dc8fb71b5c3ed548387a2520aa20c1d32881517617c945ca70307749c05217867e485a1cbc1f3072d4c361a5930ca92307c4a4854ab824e52aa989c1f3262552261f29488a543074c95048838c1a220a9d2c62b274951263069448a6630c1499852998dba4a628d7c6b9235d21e6363887890cf1b1c433485f83d2217aa58c0cf29610176025805c920f0d9c483520d8d764832a70c65b019609ba050c0f70142054aa6fc33504e645128aac33b04e64554999532586ba40da147c28f2649421685e9085028a0cba8a9c6a322a545161a8914528e91d061a68740a9b71824445872ea7cf2f5418a41078d7606d442493e70416081c01b828f020e0b2aa6cc3f90a7a149a92ac34924a953562f985f925ad1f6e32887db09c616f2851c1f52145) (q (ReplayFast.packedGroup 6 0x59a45d8475193da2c845fa85310ef20cec3a890bb10fe2f5453e8b5b28ea27ba53ec20906864c923a8cbf70ea22fa41a98b5a8ea32fdc3a89093217527b61a389ed026653b45ad8a7d159e2fd429883370ef242ec7e0887f202a1d442b18bf6959f27b409994ed16b60d4c1a8877913de2fda4f6cbf513da0d3c8fc8b5b159e0d4c5fb4acf97ea27b41a791f916b60d443bc89ef90e22b3a4f6c9ed13de41245ad828b207605140a490b50a6220d43a88bf72096145c41d888923fa4b9c5ee504b87da0fbc5c8865721494126aa98531066e4124a9c904aad33150c0b9555393de27b431886352aa541de3279076ad2f14cc8cc5553aaa62f72b4ac2ef02ee0bca85dc73121761cbaaf0c47f0a76148a92cc65708bd42ee3538b210d4a2f7431a903f17212fa65f48355159d2fa683d8a7c8ea3437c3a690cd0c9e1b245f48acf108e2ec218ec55108e6578492c831d112218043a84879a19a42ec43c55938fca564ab49c3db0781573e14086a72b9d5a463638750ad1f072c958568d8802031c22f55b78aee56dab45c483215642f4057c0af08691e2e3c5831a88371634407888522bd105620d85f7082955462be857b0bd94b5631a85332aa141de83b968b0ce24b52b45d09b0cd641dab44c62d0e595a1e31986a50a661ccab42c83b112e20f4304964ead0741443bc42978c5a538a109c29704260cc2b40c50f109d59fe1d184b4acfb145c28a85ff0cea1d42b3dc1cd29c1577e80a90e108e61544aef9156acf31b1c9ec567788e6154436491f0aceb07b417642cba9da05240a290b5067a47e414586bd0e4a484c08782cb035a42aca545673812600daaa0c7232a811fe633d867506ae1fe488f56718cf619bc30085f30f160c52ae9c67b0cea19bc19b94d586a64f9ea6a95d327ce1cb2b37c6bd008a010c164541b88da506ab36c4670c5e55c2b35c7b301fd4bce0ca92f3254150de0279436acd31de444055818c82560284ac6412129599e034806504f9449e36291268b4b19342d25665885a059c218566383fa42e2b30cf630b0a3bc2b2fd1c1265959761ab8a18acb70cdc1a990ceacb3191c3608887110a21fc41f8831202a198c37383730f710de641f8378a3d743848f544f789ee0ebc26756578d822e2495193c8acab0cdc27556538d820d4c3a65651a02a593e1a992c0ac9b193c1aa90deac97424c86f564986ae437a94cd5d9077e467c94c812121a54b0686f874d0c024b02b23c7d10fd559162e08a76a9f30d4ca7c56438ab229f2b20c3770cc958fe32390dea9b353648cc563d8b825812b1dc56321dd14ae2ab83ff0a5558e61ef81f30be10de61bc8662a7a71b0c31685c927a54ea636093a9171158de443883f21e92f8e2e485c117c558d6357870eac672e24b18c467178558be29e9042aa5b081ca96562d88aa58ae1ee83c08a470ffc2ab8522ac5311fcb0cc3ff0a5156e61cf94f4a4e3110c31351938c6a14bc33a866b23264672922c52f213e49c43a6883b0cea576a51cd327248913ae2758a38a9e34a2c98d54d9a15a55c2a62c4f51ff545b604c815296b302dcb0c4b5787d253125a9c2fd0d461b9a5a5c647239d2d0e366876d21dd2cf62b1910a966313d480b4ae38a9e252636490f0928f1b4c38844eba0a22d5c8b684eb10fe251c5a944eb92922cc42758b3d21c2468c4ed8b4292932d5c4a48b5909d62cf45508b4327b61a9c3528ae3207e2d2a8b6c5350a622cc45a18aa18286403a4a4cb571292158c1b395b892932d4ca6c872109d62cf43168563268a58ac1a783690eb22a841398947110e21fc3ef883f21c255c42338b3107ea45b405c817b049a07f4303884d16861904a7892d2928f251c4a4933323fa58a2a6cc5350a625364598562b8d9a51dab14cae325ce2d2aa6cd4d916852d5629891fc89d7157c48386df02462d64b128aa12c522cc423e84eb09fa2d54360959d11221e14911962aac53241c09186df0abe150c8218b4308fa13ac27e8b590a9a58a4298962ba0a22d5ab14d0012c4f41443b956258246157c0658363032145b6230916cac4711f427e84eaac43115422c80cb0ac9587e366876aa86f074ca1b53538f7e1f649a9561d8d561ceab0dc3e3008e014c06890a2a8d70654a354f8586ee3e12b0cc3a7085d0cb610781410659421632082090686212405b83a7035e421421a56178d7a0b2ab0ac2f924270cfc08786bd242544061079100ab3720ecacd5135a9ee44d48fe561381f612d2b08d1292845582e41f87f4a5cf0d1c087920d2c161aec1d192e6ac1f037c3c9560d87de213a79ac5451e69571e2bd95c6aa6f1c8ca9b539b86aa4e6a9edc54d27b5053e30f814eaa4718b4a9155478ab2551aa48c199292150c60259430a38f1a848e3560b8c760d1c087920d036a08ec35d83a3015a0a3aabec3ef0a5e105a808c34d0c7e40423a0c63f0e8155be36a957c899b014402684cc8c6f18dcab756098196402ab03c8430ae958163228660ac0729e42e48a7ea5d3037c974560183fe0c528ecc33723b21cbaaecc6db2bb157fe35a9598abfb15345e555998a8a5662afdc335055548de0879236abf30e241d45259a062430492c4a018d722802afbcf9b0ae23e52afac4670c5e1992af9c6470cc157c60fe8238a58b21d44398785202a4b12a52c53b2949496692c851aabdf186421a53c98d42) (ReplayFast.packedGroup 6 0x27d4633944d1992048c94d4cc981ce010c66294fd26fa14a4113837519b652ac0bb918498cf1a2430f86970c1a15f42c082f125b2217c11a8ad782c208da4fac6970d020b242bd857d1a4232346628c4f054e4b223f3c6890d2e1a3c2bd857d0b021a043f381b7059a01fc17782f3209e27d40778121023e462c633877120760dac6908cc5193e33e411f8ad698cf1a2434089f893eb0114a2690b5015a0114a2690b50b0215ec3f386890d2e0b3417982ef036e3204a2489f5230a06040648c6695af4b2417e85a315ad319e30a861d0d2e1834976836a93f31dd438649f58d2e1a24177832101325a549e2836a8fcf0d1c82787750a511f8e07391848a5333541bd8cc4863727dc18d8b5f13f6185430e86970c1a4bb218dc57b0afa1a24340831b0b8a14a42f385c78e1e0faca0645c5a09e1dd2294c57b17c215f45f686890d0254e218dd5790af62f842be8bed0b8a0c6c6698b24863755e417c904f17f20a6c2e2944927ea27ec4fb86950c3e1a5c2c0857f109202b45ca80370a520574633831b02c603e418882d719910c6e2bd8be105021aa4abc86950d2e0c6c15680fb2c8514a66688533179a051c881431b8af62f84318861d0d2a1f8c3f28bd5110a0c6c3999687026614b42948bcc8b8b581cb048305289e0c24827857b17c215f45f687e70b8a171c59282812c12089c17c957913ea27e45fc93ef23915a6e1f184b0a39315ec5f0863105021aa417c89f513f627e44fb85810afe472409989c9179a14c4609873310fe2f543c8831b0f3a080c05351c98af62f8431886a90c3a1a540b5852901f62f3429891c8a7df18c42df86a90a5a057c39988850fca4fbcb18849b0eea45fab18cc0b2c2231a23f3cb25044e07d417c89fb13ee1a54340963101020f0c3f383e507d612b40b284b28fcf15ec5f086a905020be4abc904f17f218c44fa89f90c3a1a543068c171916068cb4d8c4d23920ab40b281570fce14a44288bcd0b0e14cc1c9843517295a6e3c89693a0e61e743da80a72cb3003407e563184e209ec8a28ad2ac1315ec5f0857d17da148c2e1904f2c11581e2bd8be10afa2fb4b0396590bce148c2e19630acb3581ca2789fb13ee1a5430f86970c1a16042bf823702b602b40b080372c8703e408f8a80ac63187434a861f0c1a58c49fa904f046e2fe40b380b702b6344c2948b950a662f32b18c305069658263b895c6ac0f55e42bd8be10afa2fb4b038cd3860a148c2e185e719a555e619b9578ac0f187c30693f5046955e68278bf8aaa71c3c1f59138a8ab03bca2a55398e1a148c2e18d20a96b1a242bd857d0d02179c0f6870f27a70fac2f553c58c2a187c0e08268a52715ec949532587d25542964cb29162e170c58f529b950a2a042e48a7a842b41fc10a529388fa1ae494d50c787ce431a93ad2c9110949667fa856d200147fe7fd85731fe92d6e23e8b5aa1db15c42b78ff0a0ff01bc021804720fe0d6c87681eb29de518c185421586b61b7c14891250282541410a51c9a5261cca8d2c4fd0e15468619b8730959354f456450eb88e647fa4acc60b2969211634f93d28887110c02c8053108a256485dd0972175211642284432177019402c805300d611bc22b484580d6019c85d8509128221144aa844300b2015c02991770dde1c0c4a691370b76191c571894509d622542e0862b107e55e433050bb8886016402a904b88fa42ea422c44300b2015442289432096121485dc6df09e1412e42289432176256422184f312821b242a785e907fe412a85dc44300b2014c82cc3ff24b12116221805900a6211449f90590a9a256484bc65707ea117a82cc845127e14c4221805900a613cc22b83f508c2117c2ba86570ca6210482c8958908b110c02c805308ae110c2798461104e152c2a6894112b21b5c23e8bb0904f14c44229606888713cc8288955104e250c221893f0a62152442288430aea119c4a65049a20e13aa422d0c10f0a46743379696888714c42a4805900a60fd44a6862d088611642308575108a210c41f90c10f0a1cac33792752091110e1fa85310a92182c32b865308862564275910711221e148fe8945074e4722413d05112aa1524279855307fe155c4a089590d92412c29b894d0c5a43c43238895112220fc824860b0ca6110c21684eb074e25142e08826a093253402c805700a6116423086610b7e44dc2dc90491289412e032805900a601ac49f8535209611bc22c5059a78a13aa825c6430e9258c44a648278c621a9441387850b0e47f41c9852d0a6210b41fc8942a09317042754bf78ca21b54aab4bf58d5646921bcd0eb2d2658221b6c69f0c5a191c3608bf506f20db41b793be86f32fd434f862d0c8e1b043dc94e906f222525fac62d0d3e59649964be9a3462d145718b4897bb011482c42158246157c1ad90b90426085484b84872bb12f262a7854d17412ec602a805909e12e4636f82930d352d6e357929a8a370fc428d4b218da621da4f7c37d06ee3e8a2cac0590b291d46532854d1509148e3a88bc90a4614e629d90428a47148c3a896431791148e2918bf71762153c3a88bc90bd22e4429c8bf50ede468229cc5230ea22f243bb85388a471d445e489ef16b6148c3a88b2117912d6e3a8847f17912c8629f8778959f155ca9349ef8ea22f2436c958e93db04a4a384751a0a21d442a6854b17ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed402a80fb0d2e16042bf8681008a4b2c14d82c701fe0374070803718d2024c605969525ed4b2e1b780fb2d72329c025803b0af60b34a0a8c95281233a2009c7a119c215a43da83d300aa0dbc65d803b0af6004c641804528aa31a407080ff05360a94166941519963254674822d2d86302c879c79b2845004e2b487b50f4233841e9836f197600ec15380ff000e004c879514983d2095c86145698f4233841e9836f197600ec344868120e60144027804b19be3254613856900fe0f741ef90c319c633a438882570dc6329c32f85228ad300ec3d08ce107a641cc0258c2700a2337c8e4844f19c615a467343d387860f4c1e396bb19c51e861b780fb0d2e1a04987836f197651743d08c6901c20dbc65d914901fe1ed43e880fb2d72320c2be858106ea336442f92a1192945263d08c6906de32ec3b580fb00761a2434a86970d1e15ec34082a7054a320c6658045282a4594166822d19d23254605804f28461e743c893372d4e337c22091888f430dbc65d803b0afa16041bd837506fe332c66c8ca70442056c42f8c831816325415381950f4250da3b5c57b0afa07440f28ce907d217aa1b7cceb01f61a5434084b300764524653857d06de415467481e32d824bd462a96a700c62024094876b0f620f9c38391c90a12337c25c92cb01f94bd63b587b1263545268a4876b0f624bd460580410126088c0ad8c8319960aa407f80dd01be42d402a8c54a5eb1dac3cd80a7001a4bd29a6c25929014bd697a876aa29331a43b587d78f624bea1b7c0fb00761a5434b85810afe0dbc64a804f269a329c0ea837719b21f5c11f8243184e014cb5e91490082033c04880372d5a03328a4d6bd06de32549a68ca703aa013c8a4803b2c615af69a68ca706de325401d804f0ed607541bb8cd90fae090c6138053047e1ec42c0857f29020264036803701ba03f23ebcce10fae452413b47d78fae33aaa22c085014d4d36b5e8c27288a302c042934d0ed55116113822319060dbc64a876b0f9e5112b5ec76b0f62014cb5e8c832d7e010404890b501ba089c66582a901fd5afe01d836f192a1dac3e796bd1906074c8a4804f0f36302ca208ccb2c6202acb4ad69502be3392b5ec76b27ea088c14d930318155116a208cca86df0dbc8a4c3c322910dbe1b782db18aa5b04b07436f83d6430c11f94450f821eac1b78ca704ae02fc613436f85aa33642bd81db19060b3415c836f19951dae3de876b288b0b6ca2251bf83f21c2499251498af615f467083d32292338c384948e99a31d6c67547d78af615f432f96bd19d11dae64a87d70d121854b6282d7237e1dac6758cd119d20764b5f81bb032a320ca27904f0ee55afe66c86890c2a1dac1aa80b499a31854675861d0af615f4382905519a2523a8dfc03b2d7e46fc67496a72d8546fe8df82d719b204a402a804f0fae07e4b648c83032a4e0c0dd8c27047e060c06696c700355b260fc804501025b1e1e1878cad7f0764b5f8ce8a37f15ec2be80792d8e07648df8ce8ad8f01e416b8cd9009e1f5c2bd857d0f1a5a9c674948f289e1c246418ce3032a0f4c9c18ce101a6309ab62c7bd288b511462a56c3809e07643c656c1809e013464a82db18a95afe2bd857d19d65af638285e6a6a702fc9a987a8ad4f0f0cb5383cb2d77472466f56b98d2e1a0411082c7190151761bf8ca6997304fc85a4cb79972517465b56b7808627e2a5ac6890d0252d438656b58b86170429156b38cc642b4b4455538d1215ec2be86812aa61c32b37d66f1275483e08080510796483ab58c0430b0215fc04c80e9006d5abe316863117c15ab60c080f88fc71a5c340966f058a0b1c11187e2ad57312c60a936918bd326664c8ceea55f4abc1eb83d519f54abe9578d0cad530f2c1e48d0ca80b15ec2bf9404993334042d18c98ad4b5a946904eed8c621a9477691fcad4f0f441eb8ce2a05318343409028ad4b327c2d18cf8ad47104483a56a19a4233ac2c28c8c865f187c34b832ead3f0facb4ec1f72aa15a56605840f19c15a1e17e9144acbf1e6c0555647866a2d8a575c33b066e2baab04c57b0afa07e4b0456438d2a1a04259560987ca17b2b03c2b9047155e6b2f86e6aa731b0c8de55098c3e183411b540da8b62b5e30f860d15ad4fbe1f59550a78b07a486142358c1a187c11a4c2598460dec612530f868e0b1a0fdc1c103f54bb621283a8a5931a5434084b4a53733cc2b88ceea39315f42bf84db0781462e31a85350e610cbe970832ea2ff1a2434b857d0b020bc442f92d897cb14bc5e94bdd8d96169a5edc5310a6a2df2057c61d0c1a02ba4fac1f317ba274e1f584368ee316042bf8be48b8f060ca36431b819e0202155c28106720aaa05ac5c50b8e15ec2be80b50bce46fc38483e9280d02d62e3831b1a4227d48bf831b0afa15ec05a8bdb0b9627d418289d513a2513c64681df0ee214148b347718af6274c4418d0508ce41d40598c18816b27d4a278c8d060a18742bd860d0afa15fc2e0858513d627a467583e309360ea48b388830169171e344857b0afa1a043b885e70b8a171a669cc8d198a0a9c6274cd187be1152664c57b0afa01e49874c678602591c95049f58afa27d25f2c9c9220527e60ab810902c246124fac9f50b9e17045f849f58af615f4a848be48fcf197c65947718d121a0482789f90afa413c3b88d210fce) (ReplayFast.packedGroup 6 0x4c05e9405058e32fc2b98cbc858f02f400984a70fc631a434486810e22501495786950af615fc29d929f07520f6464582c7188e30440ae879301c231ba163c52d0d2e15ec34086e30ad615cca148c0f19de05740b39451199e0b1c07082a515ee2c4c58484ab0c6612ec8164c8b802615ec2bf86950d0202f4253929f07520f64a028051255a33c263fc0e10f251f8e344861f0d2e15ec306857d0b02074464581e303ca077c0ec8ca118fe324c0db82212d72015c8a487e320c5322e0e8857b0b02330c0f081d703ba32bc64e8c8b00ae45240db82212d7245fc3f1c1590fc533462bd857f07b23342634c013017a5014957857d1a1650ac861942918d232fc0f2918519e24224271936918b546160f2803900a24cdcb494c69802602f4a02942b218650a46858039255e011c2b98cbd03ca31a48c28cef00a21e343d886150c3a4c6c62c805528aa11628c2c0130afa4224271936918b131a600980bd280a342c0529451023233bc2278c688233038408c50c38026129c05e50bf83c6076c0f08c8b285a330a616c1f9217d309630a861f0afa16040f581cf20ba0b5406c91de98133014a168c0893f307940ef8cbd285a321205ec013017a3104a0b40bd817a1a5490e941500260f943068ce3034b187c11b40bda82e1a5434084b1021a042405e89f9243a309486181a51859430e2bf85810026011c02a8037010615ec1f083a9080e1a5434084b118821a248c280d30882020496c81d12596430ca7e52cb8af6060c97a82cd25964bb40288cf10ade33ca97ac6890d2e0bbca1692cb192e4bb63c6879b015230442b58c14984b015400981091882011c344869505ae30948c284412956430e22284e6984b06940ab8c2493f3004ca0b86950d0212c405e8055243a310405c96b7289102f6009941707c21a5434084b1243a15ec2bf83a91882011c30f858125ea02e405e916513f24b4205ec57d0026507484492d9283e3104976801318824b2c2bd857f07c20ea4203808525ee1e743cc87912242430c11f80bca5eb505c34a8681096204240868013188215f4a0e908925b24bb461680390afa004c1f0941d2112507c2bd857f0752101c62080470b02014c06980370102020c0e8878d0f3602a4976cc110ade304a96cd6a919e20f5c67b4c2d985a15bc6174c9780a2013c64b4ccb999633ca965c03d00723012861c1d1218631ea82ac7eb060130e601d803d187134261bf8cbc963731841e58c5696331ce43bc4b0f8afa2c3c58d96b50b9e2c62675c7052c1133a602980470c3a15ec306857f07c6126c09883a9063610ca58dc57d16362c3a673c57d00a6015c6148c33185e30842d1930e997304f465c4ce58f3e029a286c50d098e4b7a671c57b0afa44e2670c3c90f21337e2bd857f07ca33462a183a8999734242618c5c9977077c3c94ca78d2a15ec2bf86812d360ea264ac6310d4a433a3f3cd210fce3412634d405008e185430e86950d2e15f402c9089230a116c25384e301f131062bd857f07c24bb2605d307181612fc2608c56981733c42638c5a8f2f015407792f48ed71c0c2f3436f8c3a185422d412787ba4722009c013188215f41b781270f2e338c64a84e319be01441e48ca702b2058c6348c0b0072508c3ce87910ae63384675876b197650b416d905518f5329e3cb8cd8992b1e5c6734c558d121a54613c05500b213b23cbc12709720dbc2be940b09ae337ca0f8c550f2e015c64a8c2719d20f2c2d181d9113a23543c18ca70f7631a4641c0e30229309e3cb806900d615ec2be85ed0e0633aa3cbc0131882010c08490b50106043c093836f09ae31546418ce509721e5c63480e325be04543de879b184e302c29780a8984f049c1b784d718aa12e40098c41021e010c08490b50f2e31a404892cd184d1e5e0098c4102ae0554a24412786de004c62086890d2e049ca7e8c550f2e0bdc9658ccb19a21592965c36f2596502c66f8797192a004c620812729fa4b642be933919d2168c46a530f935614c44f247978026310409394fd18aa0dbc02b8ccb259604bc3cb52cb8026310409394fd19cf31546418cd98d2a1a042564c83802631040ac8c829997004c62080430b0215fc3b889c91907320c6344797a816015ca7e80430d12185430e85650f2e07ac16a90c30eca1c1c2e3845902124fda3cbc6890d2e1a0417894190eb601fc0f6870d0a11049e1b780131882010c30e861f0f2e015409380e728e206140c190b519b2028c0b0837119951e5e62a8ca70f2e31a2653c36f0026310402186890d2e03a409f817f224a42d23cbc01318821e5c0b08ccb190633940098c410ae215bc1bd8ce119c633ac65d87070b8d1e5e6418ce501c6302c04381130f7a1e6c3cb80a90a5e04ea3d0c0e30f41320e07180131882058c60587a1a8464ae43ce45c7825e527a2b4c0e70b8d0dbe673836f0ace33921e9c10f28910dbe0098c41093e339c2b58ce2834b014cb58401380260dbc65d80fb03c2077465396b91905004e0098c5501be1e841b78cbb0af6069407f829b054e320c16692d8834b037c0268ce1007615f42bf87af0f6a1eec83983c3078e337c1e084b90229004e3d08ce106de32ec01d83d30ad21ed40098c2700961e343e792cb19060a9c0d280fea5eb16042bf80412ce54b2e3d08ce100760f4c1b78013184e012c3c6879b0ad2)) (q (ReplayFast.packedGroup 6 0x13862e786470c621b04878889509c24ea442893c68233004c1c992c881f3004c1c98cd881bb004c1c99642817b0fa4671401580260e4c34a8681021212d2009c0dd007602f400980150936128c65383e3008e1874306811908662ff43de80f90ed6344c9fd8d17026230943838509193612e4b618869079631748e48cf28ed703e4009801509360c6e3b58d1681f3004c00a84a30936046465380dd017a101c2bd85810ace03e458d81d10636307c58987970f3a1ecc080931b05362ffc0db876b18f6500c16d8c609627078c0f281df1626328218dc015017a301c0f1831a81f3046406e8013002a126c2518ca7080e03e460f8c152816303207cc013002a128c24d811917fa1ef43068ca70c3a10cc06e84070afa03e460080df26361ed408a879f09724bdc8448c0c9803004c00a83e3180233d48e48c5e9803502c62b948b18d52c6e2b38013002a128c24d811917fa329c06e803b080e01441d5878d07960c6c60f87970f3a1ecc98d8bff0ed631d468d948b16352ffe68e8c63291631da3cbc013002a126c2518ca7080e02ac18d476b8af615f43b5431b8af615f460c876b182d046606e80bd0026005424d83e3188230048e4879725362ffc02892fb0f6a0c6c2b88cab0232341218dc013002a03746208c010f2e2ffc97d87b517fa1e9c24d83e323924a6c028812b00aa00ec0238cfd078e4aec8398c2f03a20c6a600c0131882037401d80bd002a126c60087b5180633f46568c5d0ada01346888d1728164a6c1e3907303c607846898ceb1981300e0098c4118021ed405e8015093615c42b38cab18b233fc682804d28164a6c08ccd0901ba00ec0098ceb1a0204643714c0181ba30042b8931b18b1300606e8013002a126c98d8c5c97fb004c00a80dd0f624bec24d84a3194e101c3d2931b17fa31045ff879718b215c462e4bff8026005424d8c6d0ae231c25fec013002a126c6098c031802159ca458c148f4b1e6c3d88c08823302f400a80130c2a187c2be858103a232446749535039d0376009801501ba126c2518c492816159c62540dd8026005424d84a31892310c06e80bd002600542518c3b023231348df837f187904661e580bd002600542518c3b03c631045ff849b00a2329c203907481f3005407c8c29281630c207cc441088a33d205ec0bd0026005424d84a3194e101c07c811918262ff467987a5183e31c25fec013002a126c05e8c130c1a128c653861d0866101c22092dd185d1e960098015093602f408c8c1307c6128c6538ce31a2603e401d840707961e9461792f70f3a1e6c3d993372d864c6c0f28c9b18ba0b6c66047a58026005424d83e3017a338c08c8d13182603e402380532292515464d93f318b90466009801507c6183424d84a3194e187405e843319c6011c2b387a500a611048a4961b2d7231ec08c844528aa346c67a83cb2d550466009801507c6183424d84a3194e187405e843319c61e948a4961b2d7231ec220856701f2111468d8c7319ea0f2c08c47a597fa1e9460e4c1fa5f64a2ca654c1d8026005424d84a3017a05aa5fec56701f2004c00a849b0946329c30e80bd080e0f8c30a8c31182a4bdc3ce845f0f66472498d8c5e8f4b03e4009801507c6183424d84a3194e187405e843319c60364023940b29161e945fe8c331852307c1e5936903ca076461194b718411e9607c8013002a126c2518ca7017a101c96e94b3180103e63068013002a126c2518ca70c3a02f4219840718922ffc2b38c4b088a4b7460e40bd8026005424d84a3188202f462480dd8ae2311205ec0bd02b6004c00a849b01ba03e42b88c2f18e24bec215c7a50f5d03e60098c4101ba02f40ad8223002a126c1f18cfd190a30ac6368567009633fca058ce3253634040ef83cb18fd037605e815b01aa004c620801509360f8c25180470d2a1a5c0298091229242d406e80f9025647240408c97253607440fb8793078e0f2c68040bd81aa004c620801507c6011c30a861d017a586c89690a2817b02f400980150946088c61c849b187e04043da842b0ae215b46448cc11a220774a058cf318d301441e390728857004c620842a8dc70f2c839442b997a0b1e1bd8cce817b004c00a84a31882311424d85711891005605e801319be004c05e9405058e0054371842b209e513c3bc940698b732441118c7a8dc7005437181df058e004c05e9405280e15cc642944f1823413c3bc4b138c3e183463e960727e91b8e00980bd280a50aa25fc0d1269910ae68681df190d005625f8013017a5014957857d1a1610ac60880152112138c2538c5b26d250a200ac2c705f210ac58984bf1822004c05e9405255e1f8c6788015080e004c05e9405094e50a4006c78d0f3602a40068792802b004c05e94051a1633ec2bd857f0752129c03e942900c64da463f88090f26316ca28801528e212e4a63442b802602f4a0282c7255e15ec2bf84a7085650a41d483d90fc631fc0ae9450897f15cc1638013017a501495786e30fc631a401d878d00c61ec440484bf18fe5144637815d181d31be67780fd26d2005462c83b105b63262634c013017a50142539428988f3b3c3c64c09acb202a2589c03b007a00e46048bfe8fc7325c16d941e897f12e4009940519de014425f84c319fe3164094947118da31fc2538c448dc7004c66880bc858f004c05e94052856) (ReplayFast.packedGroup 6 0x1ad4279871512b918ce319874b0b7e17b435985c3130201bc021804700e612bc354850924ba26a24c0c6b30bda1d2c2e185bf0c664cbc29d89a88e9717b42c185410c6e1d14036807100e617c423787770082011c6c98fe5081a3fe225bc6a10086011c449889110621e1437291fd09e614b4257420f841e4a141488847039a1b74a7084b68c6718dc2f686b30a9a18cc3a589808c6718cc32385cf08ce4e2c5c44981980e27c23a5c6370a9a17b435986a10d82160c3a2807100e6465484f887b220e17c44c046b38c6e1d142a085ed0d6625d42c1806d008a011c03880730a4617c4237876f08ce1d2c7fc48df8cea43c22f6c045008e17b446f89c68bdb011402385ed11bf1ae490546e78d82010c023869f2446221443f883121c21b9489384f3096611c423f847d2bb6261a31ec46727a117b6373854100e201cc4b3863d0bda1acc4e6869f244622144189127108e262a373c5bf0c7b011c02294bb138e15044b3863d139a1ace35a88de8c7b488c43f901500de01b403880730b5e18dc883932f1381150631b87450a821dcc31b8541008a40f431e85bf0d661b9c4e685c3119b4cbc4f146e78c6e18f435985bf008a40f43a286e7119a14c487589971316271492e85c91381265e2df85cf0b8626064c9925d0bf923364d685cf13451b9e29b86a88d6716fc2a08045207a01bc021804700e6271c4fe86a52d6a277492e89970a124f6c2578537136118f60388073008a40f42f8854100de010c023863d13fa150c25790030a1214c482189b08c7b01140388073207a17c478780431cca150431b86c10d6627c44e286310c7a24b435e8543133d1ace02280430a8240f431b806f00da011c03880730d6627342a184af09e6142461796568d670db431b463d8d3e0aa415395788c6f010c022807100e6233431e89ff13ee313431b8981207a27442f886a11842150450286b30d7a24ec3b78e651e1e0aa4153927522bd1ace4ff8541008a40f44e886a100e201cc2f889f713fe28146268043008a1dbc7328f0f133e14b4ae5888510621acc373499f80de010c0238073133d15060378043008e01cc35a8541133d18de46689f700e218f403989b90c6e17c44ff8c4d181a4cbc4f4864518422744350862f00820114102863f046e09c417e93be981b233449d8c0d13713086466863d13fe1b0c99789e8937323340218047184224ec35e8c23228226e2611cc21119a27dc31e89ff140a1a7c626806f00da01c403983ef0a665a5c442887f1062438437386750b5e144a373c93b0d7a010c02386e50dce13cc17c84b30d3259ba610c8cd13ee18f44ff8a050d3e3134037806d00e201cc61189b907de14ccb4b888510fe20c48708c210d7216bc4e885f10a264cbc33a91bd13d13136037806d008a011c03880730b7e173ca5d90dc9843233431e89ff0d3e01bc0368043008e01c403985af0a2611c433a8c20984723344fb863d13fe281434f806f00da01c4039847f0a6a572c444878718461ae42d78c4c984727fc4fb840700da01c403989d10be2173c237876f08ce3fe24cfc4af274e12d246fc06f0086011c03988df08fa31ba46fc043008e31ca354c06f0086011c03984af2086142231ec043008e1abc8a088cd008e010ca31899f00de01b403880731372453449d863d1302468c41d88890d52437431b923f14091aa6466863d130226e44fb84670c5e01b4039846f008e010ca31899f234620e44288837229a24ec46f836308e61c6c2c186a918461624102967b008601c403989e90bd61f541508e5a8c7b2334022903d13a218f446f8363016a01cc32d80cb040a491c925826f0eea446c0e691388c7b010402385410c7a31161fa843491db15dc89148df91da23366228c592b0a237c6228c592b0a010c0238c85095e2334341847f08fa231c45f854b18da151447248cd8086011c64284af0a5a311462c958509661a7435e86b90d6a22a446688e50c621cac442883118fa406445f4c85988a01bc039850918fb0d94a644c5980de010c02380730cfe316263ac4f50d8a1ba2639c545096931be2848545095d311636695852a4e152462288c7008e010ca3188bf0d5e31b4472876d10e131b602280470a6231b48fe920b119931b6298847310fe43848b48515117204cc2a1955c98d7010c023914098bf18b43984c598d161b5c28484b298af119c4134c4d88ce450a625c6990969312633f868b0969311602380430d5e4502621c1df18830f449b44c3d8d5a482a61dc641046d308e2df932f184530e62338f6e980702149a792e48b5f16bc0408c03185e30e2132c0cb0cb60d8c13582650c4a07341bc4c39819600842a48c31039a0f041bc845707ea11ba618c363040a5382617cc0301960d8c2a4812303211bae8e086ea985715344b14c2393ee17044f44c21a3ca12ca60ec6df0d7a0a24aa04c03980615248d846b3854e1b9a31bc6b30c6d30361a58c08980f0d346034c038b5e020460188c698131af414495a0980716bc040854d1805301e102863f22b9300e2a4952711d916be2a4952700a601642d7900b17fe0d8ca514c0180ae015434c868b05ed2ffe02b80530c4a186413745af80b2015c02980550a92196c80583ff273a09bc1b1904b1186154446543df83da0f7c2d785ea97fb0f64afc4b1ba7024bbca374797854e39123b5d25d09d5))) (q (q (ReplayFast.packedGroup 6 0x113431340ed803a016486980ec926b061409242c98d7a0b22498ca310a6a28fa496c12928ce4c2240ac2891029246e00e8b56902b1b7c92f47ab8072311a1d6c7ab102a02ec00883ac922f0e141e2839a92230f3401f878c920b00e43c148ffab82159247bc07900ee17ba178c2ed24a60bc2472c6af096123661f39356918f0f341ea8fd6917f1b1427a93c8917341443ba48b1a0a22b62454c6d10d5e4692450c4672346152c87088412bc920061bf8f848163190410580b1046d1e2601e928e8dcf084406480a28d531fdc304883b1116146430dc5f70e6117b600e8081214607dc38645a9803a036480f90a30e1903b66e183c10b52116a039c01d00aa44c2038c03f081a0f348e6406f8c16186c11d401d93160072036d6372665010e35383392ba1008635395ca803f38b41548f52803b007402189f7004203b4036807104fa007a020c15f1eed007e0218021122201cc502933310fe2f54a3a897b12ad0076354801d04e6241c01088a0803b241c00e807311c9007632b80ed067601bc36686a92666222c3c4804107020be44839333110e20fc3168021003e01c445094e321ea22c42df85ed003a55bc0e740418d5201bc3668657069e587ca6495832b3e1524076933310fe2f548708021114222fc463947522d222c402088b88d53241c46c406f81da0084036807104fa01cc037830b0d521b9c29146a980e201bc18580ed004201b413e80730d522414373c2fd0dcd1aa6076933310fe2f54038806f06160084036827d00e651d435486e78ef23d02354c65701da01cc17e894f0ef249a2076c0431276241c454401d80de00741ae93df052203b417845ed8db20d7489f44b7810a44aa039c02100da01c413e86a8808f17b47bf82a91c71010e010806d00e209f43548042808b18ac1aa864f21fe42a4866404380860084036804500e2011c13e88ff1de1011e03989f104e61b9a021c07313e21b9c13988ff00e627c4373802100da010c022804700e223dc13e83551c5a453449a82a9054e0e0425b8801139a20fc31596610e2923de47f891700e627f403780712a5223dc4a9833d126a0c2c17e8f40922f0084036807104f9242e2078f5a91ff1d143ba48fb85024b5a47bc6c106661b9c03992d705020d1c49a4797854e38b2373c02100e6414448546a9869a54a22f6c2a30f2d13862df90ae808300840368041008a01c4320820904fa08da204c33704830d5c4cd40738dce0084021804700e6090443f9015081223dc571895d28c625d43dc8357117241fc49e44098a861382120c07309c214b437395cb23fa1a9c2a1804712ce483448b4073808e1aa403988872446466c3198931241a271a039c06d00e61b9c203846f0082119c39387450d521dbc6c480471fba10240228f0b1a06191c270852d0bda18b438c8021107e213c33086650b7e1614a5d89c711fe09043dc46a98dce191c270852d0bda2b8c233862d0042010c023946311f6453448d86a729b117b6233862d112a224441f87850cca1cc413883332a51138637387270e8a01b403984e1080e11bc2f6876f0a6a119c7fa45ed89c2010c02384af09e61b9c3579463096a11fc2f686a91292315c4c346a9912e1e1c9c744e18dce18b40218047125a13843579463096a257434c847f15c6258c44893db0a621e143538731122e0cccad044e1925a1b9c4cf89750d3a1af435c891712ce13843548c2a925b011c020890387ea4c82373c6e7125a1a9c01089030c9e25c48cd887f202a2f544c0894b132e264c364898e932f085446c46e79352148c34f86c10d7a0084481864f12e21d14022804723361b9c43f85bf202a52ec3a489c50a9e265a4d4c6bd0042240c32789710086011ca3189930a8231ac4d649a38d92153c9ec49719316010c022804712e224b481e8641138a18c44d489a30d821b242919463132526a601083551205268e35380211206193ca7191e112960ccc104915c933707fc83b49318d3e1a9c498498f8a9e1d224c5c347181126061ab925692f70d0ca94496da1e2249684995ca923f225441f95f2919b1184af947158c8e198a31bc7390ee912de02280471879008625b86370086011c60394630042266c3648715112a20fc48f820513e2191c31589250b7e1704466492580820114330866308ce09c461d897a923f008402384b70d5e011490589cc8e2b01c4037806d00e616bc31b87490c8e27c2010c4b70d5e011c0219463229a008438a862d12da247c23f84b50a5a1cac39886a706662494102863b22b9247e02384b70086518c35787150c5a25b48a6891f06663294102915d0c76445248fc72d0e621a9c298891e804312dc35780470086518c00e863112da47f48af852d095e12d434c847f1302008403983c1066618dc3a2806d0082011410293e52a564574237860b2c412606369932f2012073438482f3259e0d8c9bb496d80e201bc03680730b5e18dc443887f107e4054883896d1302191cb1f834f040a443a4c0c07100de01b403985af0c6e264c364874d069e0d4c107894a92db18dc4c7894913b11d2e29891088e2b0114023920b13891ace026960e8c671a948cd45ed8a9e15344c3454187de14cc8e744b780e201cc2f685830be2150431985ed0d661a8431b86c100de01b4021804700e201cc2d7932f12da170c8838893096e20c44bd86e5224e) (ReplayFast.packedGroup 6 0x4de06082070416275c01b411b88de09f47b7890b19521dd439c87470e6e57c2082c9a70a92153405a823f0136152c5da864914ba1f741dd83b70dba194caab83f513ba09cc1a4808104fa046c4f1864120c22d041a881370eea1c7c82f8207041631f401b82f3020a06e4581908f22a251d209bc641080e29743299557196a3a5c82f8117040e082c3de80370f3604f47698137015202dc6b549e382620c243bb935886932ed413986dd038a16dc0fb81f303f217845db87771e823c5c77882fd13c50c0e5d594ae820b0c0c1a4810520cd278610580ad027e45ba4ebc11f027a062a4dfd05117711f768da8653256206e42df80b5047e026c5da89d707ea277422f8455017211843ee89bf03fe1c945a049bf88c216fc4df81fd0fb9275e05a823f01362ed432489d7236a194c95881ed0b7e5a3c36e955716e214bc233862f13c20fa431089e7a75a30aa1f4c45507d24e1a4f0cbb50d3a1ad49e78bb893af194cb46968f0dba555c61047dd84e6192412587dd0ccd26fe05a86270c824d9204dc6dd0ca6555c86583bf24ba072c0f689bf09ce1a442438401233e117c1f480d30102026c9b2916b0c7217c2273d25d219607b40e583bf0dba194caab8c8b09ce5764090812b1856327422f49bf8246275a4d3c54d0a9615244d386dd0ca6555c4df8ab71436432c1df81230396275eb46848709e126fe0e68847186229724d3cacd175e589453d4781809e1e0428d496b867a53b4104828b0d7618ec0da951e849307fc316864904e61cc4443887f0fbe20fc5ea824d049255c4a89954303b24892494c71b2c19240605b952b23e51056353841491a34f2c385489d8d4e5a5a447c33706a6426c44890310f0a206e3978671111d163601c803d007e3c141118d8288335774a4a4415807a00ec19c95c4820f041c82889e0820f275c08384190829041e083853512d51056083896b0c5a00e401f8731110e207c23384148833163427582090666041c4b5841929ca269a2c6c3391252041c4b5889d007a00fc64389bf0a6a3bb2083c58d09d6041c40d8339195a24a240dc03f002616342758107134e1c8c3169247120209044f385570bd116362c6888710365a241998209211623422c6c58d10371a9440d89be8b1b20fc42883f50c5a00fc009803d0b1a26fc31c90610cae279c913862d275e1c5240dc6a7242e24a220cc10709d618b401c803f0a660fbc20c881b103e438444396970cde1a9c28c8929026653b2083ccb9113a00f401f83391252041c4b585331dda321c4df4cb993ae32e448089d70c5a00e401f8cbf12d614cc1f787312166106265fc727007e004c01d92470e421dd42988c511a32129c6764107913a00f401f83391252041c4df85311dd932e631688d1120e09044f34cad934e553cb2a4cab86760cdc56d4c25a8820aa43e887b526e9007600e8c24994f007465c4c9d803a431a64cc01d25c10cbe00e832e8ee300743b84595803a1652564c01d1591324e00e900c9917007494c4c89803a4212643c01d25cd321600e95cc98fb0074a9e414f803a053a639c01d2a15149600e852498df00749884107803a041a147c01d051d31b600e90a2939300744e44c6b803a407a62cc01d27f1315e00e91f6989b00748fa4c47803a4e82243c01d090d30f600e9188985f00748b34c2b803a434a611c01d2179308600e90aa981b007485a485b803a216a604c01d20b900de00e803681030074040490b9812242c7b4840d1eb9242e208890a981335946b1840b1ac1301e34a95eb00252e4639095a4865300748fb869923ea0ca4099834f24652e26136947a859700741654b57ac965a2258dc6590ca2073a502c63529b1010e140804293ff014467049fd8672573a18ec6c9063927de2a69244938b1a944e249b98c5626e2450c52f114127c6392910085571a9c15549e98b022e423fcc64f0ff1278e0e992f293bb0fd4a0d45558aaa41324ecc3c529b91b9e20086e6841f0d64107451b83a64ad223cc4790a3527462ab905889130a54244410b8d7a042a4e6c6bd27690b1635e82c4938f1af48e349c58e2e48a24e0c71b247526e632290fe93631af482349ad850257ea4d4c6a12745267e35394da93371a84a7549978d8253a2050c61d0141264e01f9492931f015ca25498b8a9a4f5a038c40d00161e740548005002201c24c3c40d299525ee1ba8f8092eb1e148188281272e17e418a4971803a53b419e86bd021e052481a81ad2155259e31d86b9074e40f40d081af055e584c00e83a72d15258e36494d492bb1b6409184fd0ac2436a109c01d0d5e053c86c814124c6084c855494f8c3e0cc2079c2f705de03cca80434186823292467c05300b2115c47888cf0aca230c02c805307fe23745718895292a229441f966d241222ea467c8f100a601644a984570a92410c46788bb1196258c4ae88e92326253a4aec8e1119614bc25c80250046014c02a895d11ba119c75e8de9259a3b741a2815292c7232c45d86c1129e4044474494fa13e441c3a488d50c86253a4aec6ab0e85253e36d9556919f11f44a783f521d2016402984590ca6254c216839311e2115c2a488cf11ba235447091612749239623e84fd11c9255e02c80550da213f485349538c16184422c494f80b2015427e86d109d9252e6a2840f1d652526171869a927b065458d493b88a6)) (q (ReplayFast.packedGroup 6 0x2714140829d0e220be414f854f220e0a0c3a486430c9e0a842da85b707560b3426794b3067638fc72285851c210a0e29691fd10fe40542a791070c621a9c4e28281131622143a787e50666059c0af82830562268c321864f054216d41d594b3099d0a8655c928109d50a7e5138b3a85070a0c150829f0b0a34cc96d8e06853f34ec96d8e08853b14b44e2828123fa221c42888850c621a9c2df9135053e0a8414e89df06862d124efce470e0a38ba14fc29f11d90ebe2ee83ae9397192c44749798eea494244bc54d2325205e1a480e5102e125c1c348678cd61b245d188258a9a219a40bc49508fa11c42a1853b0a5a4834412854d102e1a94433d1f127b6464c5b648178a76150c24a920d102d20965d18b79177a1b242a786350d4a48f41a98a6529de2d1a40bcbbd1706272c2a689f7213e0d548838a6f1586047c5eb467daaae277a19fc33f1899133614088ec869315142a1847d0a761a0c238868b091e0394266834916de1b245c990f1112a21542968b7b0c8e473c2fb91eb10c22e5c24a84970cfa2ab45c9877523d2544a33ec52d16f62e4c32388570cfa25f49408b37149a04d408f8363171a1dd43858e491f8e16fc9a088668cfb0d54556928106a62cda266c54f0a9a2e921a4c53b0a8a1a0c238868b08fa123c07284cd233a20e441d883f112e0d24883834f0cfa3004345869922ae2b8c32785fd15a2073408f80f28cfb2ecc31784670c8e5902266cba5179e2f2c364862f08ce43c444a883f099757cc2df83af8eea1c2a1c3c3472359039629d854501ca150c238847d0cfa153c360848f092e14b440b88931122225c3a7883121821e1c27a8575099a0e1c1d7919d12f225f426486a10d462e146438af8899313d489385c902590ebe27a83ae870f1b0437084f50aea132426583c7070e0ebe5bd963317950e1e4268387075e204c3b987b12636397a40bc6c10a5a153c88387490c9e205c4da8bc5157e047c53348178d82153c3a485ff09ea1b848f5851310e620dc3a784cb202e1dcc94b8e5e8cfb26745d28b6f0a9a576c41d8897104a441c3278bad156a047c52d40e58d8214ec2a2917908fa1a642a1869f13c603945b289890c6a488c43f9015144e2cecace833706a62ac48678b9f023e2942072c48f092a125c23885430a7614b433e869f0d82039233ec69f11221e148cc95cb16ed03962a780e50e9221fc954411f839a047a072c8170d3e1b0427a854f099a132c8f684c90e9215d42f985fb078e1cac33e888501ca20c4a598113224e1ba472687c103ca5162513ca5102825414ace8ab093c71a7c3608471131527761a3924293af57b425849a79d5a4a5c723497586a6426c81992888273021c09c48d383ea07c41194007800e0014b359304904b1b042a687488fbb0ce44ba412d8dd220943724017a992560c09240098012005c096474781c604ea39cc57b0d5a1a6a39bc09b0a9a479a278c54d01361d3486f883b24ed0b1631d94a6848b07549a9411f8ca64ac41dd80cb06c609bc108820d18fa00dc08f95448137153444b874d0a9a225c86f86c90cee153444b92832c7e13c429181c50e8a17f43fb86010c9e026c162852f041e211c1228bb316d60c54355833323f50b1633a854d0bfe144c04d8897038a58fc3a285fd2506148c32786c9041e0b14122409b8a9a225c0e2963f0e8a17f432786c90afa026a278c89711121534298926e858b1534b428335058910e636785df22c50ede33d831686931514296854d112e58fc4448349076e1d3486f866b0be6193c3958ad1108e2eca1dbc54d112e49fa1a4c54d112e49fc2a6889721be14b444b88890a9a17cc1a4926d0e990d262a68897038a2eb42a68897038a2b2cb128a78858b15f4162809b9566026c2af8a14858b07344238a5715fe0d8c99842459546079e4238b3e838b192cb48418f87de5a5c29993d4820f11f427340ed8ce25a22060c0c1020e152432895890afa549c2a5809b01da04de8288a5a81db152c2a495270ca256242be809b141e4f7c51988bd118203b452b41078a9203042a5890714aa195c9ef84eb120e234ca938a13020e1c8453a80ed14f22d0c53b9575144e0d2c814881481db0d44298833704910306060854b0a9a2ebc53d821509d6269c2a4835101da2fcc298899f163e046c3b98a7b024602d440a810f18ca52cc628411b8246041636f962281db269c060854b0a9a2ebc53d8549020a2fb41398649042a13ac1a881ff02461b7c4f5823f01da2c7ca3a91450fea0be43ef908f049a06e405c82f30d3213c41dc8c7d027e062a076c289060a0d2c07682f2820b03042a5854d175e29ec10a84eb134e2fc42fe87772aea495458f40ed858a079caa540c1934e15342a58549020a02d411f809b16e22ed4233862f2ae2218c40e957d014a0fbc2978413072609cc3248a5d0fba0eec1db86dd0ca6555c38d80c108de046c0e285b703ee17843bb8f6e81832dc45da84670c5e55c4431881d2afa02941f7852f08260e4c81890c114ba02d438d80c1026e4d5c22d86210c4a100463e82450eea1ddc355869b08e2146409990b9031e062c5a082e7023e51d4076828d160509166f694af010a4d3a09bc0c1176a18bc233957110c609cc32481371962373c3a381ff048a2d041ad8f56826f2ed413980b50eea1c7c31f81370c4e08e421c87391215) (q (ReplayFast.packedGroup 6 0x7940f08f14957b3c7c0ea8f40956b189c2908a3886bf07941af46eb9e7a3e4432f8f9c848b1a7c19d82fd0dd64cb2121c243048925262688948952753c40534a5d94ba2a4c6c7840b1b052a4e206840f1fc129767ee8d8908223fd2528c63f0e75289e2df956e93c71c740ff86492a0655c24f0c39f006d277e1f0846e93831af42be86dd276526c6102898b8af618ec313498180a632724bcc3e126ad258e30b862108b124a630e861508b1249601d94348003013483680bb00021e0a478c0ef2a01234638b95ba913b0a0419a86a712c5225e5a0854b169121ee068808090cf182c2de485980aa015c176483780ae07b40404825978658fa40bc5bf1151200e2a6854f15f91cce586854b16051ca69b08ff68d073b4c770865f1dcd19ce3398a690a962972339c54f0a9a2942326c56d0ad63fc22fdc46716bd17d601f803d0072354a2a0c5f70cde1ca428944cd8b7e10e63608b52875f100c202803686f31af4182870c856b0ad46de431983fe0d5c18c43498cb6200a194c281066a0c52158c30524250a0e34d84ad04cb0e4c0094213930a119c4fd418f80fa4852072c28304ca151407283490a862e6c8d1883d0c1220dc41c883f04262d8c0c7848f092a1a2c34183790562483459542b18b0620c415894750dc20ca47a54379850609942a280e50692150c5cd91a3106e084c5b1818f0a7645e42388be706f2133459543798a8a03941a48a870a8a03941a48a07092e10e21a4c26504260a0c0c780e5092a11c42a1852d075e152c2a08337053e0d241bc8a4e8a832ce45a884cb8d4a46521bcc699092e14b42a180e5050609941a39617053e26141bc44398d320d1c1bc9616875f152c906834915d60a7a1a4cb3919562bec35382810691099629d80e50a5a15148bc818f05062f4c1098b490a862df431a91a1110a21fc5ea83af161a0cdc2478495092e1a649068bc104ca1dcc5e884f5068e3eea1d7c831066e1a6423886a7050251d44e285f50faa2b045e0834f178e53fc7a38bd086f306b44f08c2086932704397433f8c5e119cb02432997f21dd423386450c5e234214fc635276e468a109c0e50a860a7c109898518ae435c527429f81ca14ec4de8c5721ae29a2109c0e50d161a64109912506b623c2109c283234620dc418818f01ca151414f897116560ac4543835b04250ac65988bfa853f0a0c8d1883b1112039431a9223113a0a7c4b88b28853f315c07284970a5a1cc4199908b235a28ba141c18f01ca14ec2a2917908fa11c42a1852d16e22e9c5dc89a10c6a0a0c58186a7053e2d0462b82b110762224b4b42b187de146409990b914b90a7e353828106721ccc44289c110de15e4060428388fa039429d8ba70a862dc41f78545177218d44d091790902120c238852d050621fc870919d0a321524060813314ba16842bc833f038e2d0455b864d03fe2162141c63508fa26848d089711681063e14f847d01ca11c424184810506150c5b8853b174e15145dc8635134219cc33591932336063c2a480c1110e21fc0998a5d0b422f540e382b1156d071e1bc83630c4a30ac0e394e085631934a3a89292cc62d0214fc0e50a86151429d86c505622f445cc829f17f50ac636580e5091e1a2c34185430a8a14ec1588a0717362f4c5f991a3107220fc3ba870b0b7e2fe4317951315b2047c54342b18d960a0c33580e5091e1a2c34185430a8a14ec29687750e1e1c2c2df82b116fa26f45e3863508721cac6178bcd110e119c036883f0cc22b04aaf827b040a190c061826885631b2c2a5870b0b7e1c3c8c98985171e2e5421c806d185e2abc32d81cd0543030c13d92b2853f152c8c9428381ca123c23e85450a760a7c1418ba7161a1b144bc8bd0853f2ee459586c512f22fea141c5450a8611f424780e505062bec5b886c512f22e62141c0e5091e125423e84972326152c5818283176e1b0c0604283850648345d442838d32099635883050b7e26c2072c47d0a8614ec1a4881704ca03943648aed112e2bf2072c2650692205c23e85430a7614b40728afd15de18d4583864715c6119c44a8891107e1e14332837d0e61039623e8349102e09942a6828310f6039457f428388e214b48f5887f0a86246457a862d0e620ccc1948caa81cb11c41a4898b0d4a14ec2a180e5102e0994141854110f6192c3278b1115263d1c2fe428396122bdc43d852284cb0d24072853b0a8a45e423e869908e2150c29686a704ca219c4128ba316f2153c31a919b247a221443f834f202a1d242fd864f10de2af41409241168d09961a4853b0a8a45e4247847d09021a2c34c84710d06150c14182650d8e1b2414f854d23262da41d78b66853f2e7c1d78b9c84cb1a9c296898b04ca153c14e8b772336221443f9015220e1d242fd864f10de0a041508bbb1e8e2aea14ec92515c50996353898b16ca18d48cd888710fe2e8441f901517aa191c8788467053e1524332898114a209c41328ab085070d2429691fd10fe40541418ae3110e20fc318848f08fa1a2c34185430a8a14ec14e8b6508ce132a14ec54308e211f41a4852d23fa21fc870901505062b8c32395db09e225841a788331486084c5964283869214b48fe887f21c2205c29d854522f2123c24a847d092e1a2c34c84710d06150c14186c91742576c5b542838a5a47f443f9015110a1d3c2c186a71316) (ReplayFast.packedGroup 6 0xb4e0f283d100e10b0e224956e832f0b4c2d98347021e05cc05b80b3032e51ec1614197815a02dc1a3810f243a12bc2408483032e0ea40358cb885870d1c0878173016602dc16985b3012a35946b382c3044616426c1cf5306f63d02161c6bd2c2e0b0c34c81311aa712d44eb8d529acf34242c84d65816602dc1a39051021e1af43bc8cc30a0a141c92182c30d3206c425a8d53a6be0202686c7750ef21b34ac14d0b9a163fe41e58fe89a170f541e38fee91cb330c4724d0983de07d41614acd959a1eba667cccf1c3d0de636983788cd30f9c7168dcf1ad63a5c9ba87b516861e7c334818e9a070f543594cff8ace3724a578d6499f7359c1608dca99e351ec2ca9096999f0dd47114cbb81be0f5465d4cbf997e3dcc2b68f68997f15c42b38f6a993b014c0678080924b38a42b88e2685a7043c1698347124a05ca647ce2d1d2e35ac54980851b9d24961a3810f0d7a02dc05989250e120fac28392370586490c0f98699010212d401493b8924b043c90e84af0d321204a4496168cd3101c97b42d3821e0d1c49282d326560a2435d46678cd217cc3334b8d8c5a1a7cb59459f9e820dd47ab45919eee12462b88f6e85a7043c35e924305861a6465f409596a20c141698b510b3e02549958491241902562cf8c8f092a0b4c04a920d0bcd02562cf8b51171a0b4c1a380e5111a19443458699021e585c64e80950b2258e416a85bc812b1a5434880952b65323e16983471249167e1448ccf16a22e341698c8f0936167a647c10f05a6333c5a8932b0b064ce45c686bd053612d498989c118a2323c0ed931f0201333e169810f245e4c4c1448cce8b3f04c41f5850926564ce435e93dd0c1e167c15c837d19ad3116622846e99df183c310843299db457c35292c28187030c06d4ceb9c6a35bc6e982c11d3933a671d8ea31aea0b046ec4cd984e23362672c6552aad33661be9182997f4c4c25a4c9d97ee06b46104b8d868e0b4c5a88c9d05a62e345a84c9da6563cd46614b8d8e0a2e344924c4da64e30825f6c33f2886468a492c10f243a12bc34c93132c2d0ece5a890511981099635e922f04ca1a6a169c2d304e2043c14d83b3189a32743418bed02d6126c675865f03c639744928d8897db0b4c6268271193a1a0c5a8810f053632fc32f81e31cba55243da87d119b20ae47858ce51d822fb43594ce586ee0b5c7e54cd985a6313466c8cbf9952059c6744c9d85a631341d98b51021e0a6c6768cbf0cbe078c72e8d8902021ed43e88ce505723c2c0d58007193933960878e5d1b12078c14d8173093624967ee800707a2249265fc29b19ca0ae465f4ced85a631340ad8ce499d33fe42b89002997f364c7328275000e24949c28f0e8eab1c849c4875526f531361d98b510e0e5a0a1d9ccbf0a8a0ecc1698b5104e2043c14d8cc119d21a0c6268ceb9b263994aa487b50f3e508a674c2d316a20ecc65f85451982043c14d8ce9189b197c0f18e5d1b1231347f84ce996a232fc0af8545198232a265fd02507670b4c65f83b302ce33966548cd98cbe0df47dc43b38766043c1a3816c997f0ecc5a88cbf0a8a33061828778997f043c0b6834b197d0ece169810f053605740ad8093243a4d242578481090611f40cb948d19b2197c1d98e5d19d23fa21d9ccd90cbe487423e810f26920b4c5a883b319823392674c03b03c6483a66cc2d3243a11f40879349095e523414d8cd887670b5c4f68305076533060f1837d1f6633047534ce586fa3902671c17d22d9336666c803b02021ed413a837d1f6e31a47d74cd986fa39120cbc057032d33460878ccf868e585a64ec5d1124910961bb8fd485a70d1c16943db87961aca169c4250a8615145a8810f05360b4c1ed83e7093611bc0698cc3199e327401d8ca90202078c3da805d20e60f446c18eb905823792661c7070ef10f6e16984250a86043c14d83db19863344670922f13be034c66c4ce18d1643bc0724cd9993a00ec08087b51952078c02e907307ae362c76182c11bdd33461ed8b51199f0b5c4f74cc387b6043c169829b088a10fc64e803b02021ed43cf8cc31b2651146fb4cc383c60174371907307ae3faa660c3d70d65065e1478037032e585a1edccc108490b4e2128543031e043c35e815d26aa2ea41e183db07ce1a4434c868b0d2a120c0728cc32c7643bc16984451952078c02e8ccf0d6631fc7364ccf9c16380c72f8e5728a6368a661c42526aa0f9c660c545197f1ac43bc4cb9851a02b46104cb19cca2d0c7654425821e05cc06b842507ce32b605b846e99530df47e14c9d86fa391a212c10f02e64874257869909020f8421286bb0751322e1be8f7c8dd709c41bb85671f061d6c37546e380a21b8a626c3d7020224943da800519c930c61e886b297e327343ba4bed8ba206aa5e1c69913b9239660387790eea1b34388850711ca1c847a14bb9abc2054a5dbc759264d2eb606b846e97570df47bf49118f6224425d4d35527fe0f9c2594ba386f63aaa1d9c7790eee0ecc8484b9d81c64d0a5c6c5450ef12d4614489dc968f18ec401c6ad0b311cce4018732968753342844b3b90d24a5498d4b3187ba136c58fc12b0a112c0e261899084c30f341304afd9b1e3f847718087070a08f256cc75b0ee52b3689094ae95973e5c3ad8f9a95872b0c56581e303aa3c72565cac31e22076479f4ac383ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac04a8047044e05ac25f82ec808f05b425f8046812b0f341ea83c71c9e523472a4047812a0bd402382a306ea38f204ac09505eb38bc1b88e30815721ec0f481ef03a20bd4055822702d612fc23486b3081e0a9c1ba8e74881f00ec7508d431cfe3a7cb61840f0f4902ae055846588d21aca055c0ab1ce20aa474c42f590f607a40e884690ae21acc5e1804f1d0d003628386ef0e0e1414381800d05ea05cc11084650de619a401e85b51b3e3654692840f009a41d22dac04b0f221e742da46f38de638e40ef8e0e8de707740f28e1888cb11941ea8da125ba34ea334ce171b2e34bc025803922524be22dac4670ae24bdc69c42f58dc2088c113816d06c207442da866905e91aee1518dfc8cd3011c15185711c8516d62da83d51c8a0dec71c45b5812a0bd62b88e36812b011c02d837b1bf9016e17a9054808f0dec708400d8a0e1bbc38385050e0602540238173044211a4006805b051a16d42e6cea103be39c22dad31b0f6a16d46eb87891b7516d656683b38ae235c2146c1dd03ca52cc73e400d80761acc00682a71d3e36ac6a192f9009644a2006c6b3007634fc6d28e7b081e012c00640478446089c0b6836103a20a341ea80471dee0a9477f4361844603543578c070e424234040821b045602dc1628659131e189c6a9836906c211fc050428d8d6602ac0c7c5711d3d02ae15282a71ce5025638385070a0a04043da879f031e05cc23384690ae2025411080ab1aae07746b8418f82021ed400380d508ce11a42b8809503a2020405b8918812b00ec83986b3009636c2003c103031e0ecc35e810f032e0a340038094895f1a2ca3b428d8a86034c4ef844519c212ca04ac095051912562278f6687cb52cc74843998a8a1dd2053d423014e02146da4265a95e4aec6a6418f87ca0ecc0cb854304ca063c0038095021e1af414d849501ca2ea41cc4495853622047168dcf02021ebc8909345257651c476943e58766001c04a810f05360e641d98197000e02540ae8dcf1d2e428476943999c5a373c6b58acd02010b7e3ba83671a1909960818095000e0a340cb854519821af4081810f0cd20254003810304ca0a367b885731edd09961c98013032e12542a28bf084bb130496642538c9a1ca2112cc1b180630da003cb5103ea040c0cb85430a76043c1d9826500a6034413e8347190e095c146839902d20264610922f12f207d4068827d04ba095c6e08bfd29a60e4c009828d00a60264610825904a61af414d8de10566089400386872bae0e2c615893b01960f0c077876909d219cc7318ec91e660b7c80240078e161a6c60d8c511a46342c00385cc8733043c69e822b18dd099608181970a86043c35e8d6504ca25e49ab84b3068e01ac1cc86910d32585c626816884cb0ecc5a881f50206043c144826507ca4cd41a386bb24a217c21f2c265051235941d98b510206065c08786bd053608fc2578deb03ea1af424a8cdf07ca1a6c37989c10bdd09966b283b316a207d40818197021e1af466882b902d20994259869101ca21c413e80650cae3132132cb5119a20ae41448d650766065c2a186bd0726125400981b517fa09944b1930884cb342c02e810f235a0a6c13282d9134e0dc46ef8eb11c920b046be42658206043c14d82650c2e314469185b50b9b17345e14cd1851233426f5c4b310e20392257cc51183612bc61b4dc187ca2ff421b4d65832e043c1448d3c9abb1034a3f80710f3a174c8e84c4d8d2a08940d68c4c9a7b059c11196169987077c0ec8ee898df1a5c349805318de51ca5e1c03b286519a65e184b287d33e541ba8fca870f02640bd815285bf07643594103832e123c2a18545012a043c35e810317520f9c237935701a60e1c16f87091a790b7e66186bd053619a414482df07d134f60cb8545070e330c1bc43e9996a32cc34d43878206065c2a183e708de034c032807726ae1af4087848f031e2ea424d809505360e1c69e8cc91aba19a42f794d71662135c65a86db0ca6497c63783e89abb065c2a18103021e02541c38d5d02be46b26aec3e708de034c9ab829b1b9e3b4c716842b2a9134f67bd8f411ec638b402e81e5007e0f44a194387821e15141c387789a130dec6ae45d98f5e1ed489094af1b5237346e08db91b8e0f4417a458d9ab634c46b48d611972350215fce271eda3d6c79c8cb91d21040e0878095032e126c9068b512656151466182bf1c5a0a6c08087b10076123c35e8cb51966163414481028b1b3dec7b78d651e2d0afe0cb849b241a2d44995854519860d1c247810f1a1237ac0b48289235a585c15f8d3d18a2399472e8e5113820f542e68070857f330c35e829b02021ed43cf858d00aa03bc16f82bf014e02ac041913d181a4c222c6ccc3265616346838fdd1ff2362476089c107a217349b4458d853604043da879f198616349958e0307aa382c1ee93352012173437186b31d7517362ec85d30b9a2f5a705ccc3026221ec28486df1ba60afe60d8c19057d38266c494451bd9380e6c994471fc937ae08783470446378614496169ba7511c05380851bc9372e1bd8e209b5f04043da879f1b96029c0428deb1bc236bc0f28c409b97361c6bf8cb91a8d21ee029887a930f3b4c6b589871ec50b4e7138e2b1a62387c1698e249acf3db41e88f5a9acb0f54b6144af895e040265cc1e5186112be3d7912125c9) (ReplayFast.packedGroup 6 0x150c14640959d3a38d47c98f871de6310c6b7405b8d5e141405584fd0e420e4c24d801302e60b1410c8229031e016c7c68e9d1c6a3e4c7798d6f0796077c9b4400d8d5e1c0c28286ef0a0e1db405587070e42035402381ab297606f40aa8161001a3df47c98f191f0e3bcc2c280952b0e32f410d822b25fa1f34225881129063e3204ac095144906f606a8047044e06f49aa8e9d1c6a3e4c7c38cc3186106f606a80470d5e12d40b6869901260d8403483828357128c9ff82271d3a38d47be8f19184a3bca055c721044606f40558493091e06aa0dec2230946126c0d5c22102e5067600485070dde1c1c28287030d5e1b8439081bd0a86127c247849b11b24adc16385b5035607a4023941910f61a6c0ce835f081e396a0cec1e9033a2c6c02b8721043208a413d89e70c4d06ae0d5832b06bf07741bd8e411d4e35dc6208fa48357057c0d58e5b1dbe24f479541ab83ba06ac7008e4b1c3a013417ac3d125564bf2163c167058e39e470a8efb054a4a5a163c37b1c823a9c1539296837b002428386ef0e0e141438186af0dc20bd424984a3037a0a342fa82c71cf23c1c6aa8f031e1201341e881e529361e32163c1090e420b1c0f494190d360e6c1af837b1f6d0e6e0f4819d1636015c3908219045230ac31342c7858e0cac1afc1dd06f63a9c0268fb51aee0ecc7d242c783ba04240ab821904520b1c75e8eb31d7e351c74283d10822013c83a42c7858e3b7c3d08d86858f01340ee839b07820b1cb33835e8783004c67e83b388220eca1afc72106be1a6a1cdcd7f1a9e356497e80e328421f321afc72105da1d64313829318550b1e32c827910f60f020dec70305ea128ca5d80090eda141c38385050dc205540b0800d037a0dec77d41bd81aa011c19582c70456086c06a80470b9a06f2195c1dd1f6e3cac1518c66837b02dc05687210736189c19583ed06be548cac3837b199a3ed4790893113c606f22e6c21b01aa011c32c8279193a0f061b2826e876700f42c283d128010bd600485070dde141427e87030d5e0bd41d984b5256e120414683c10b6b39e470a8f0319723c221e0c1dd07823af47598e011d7e351c1e88411054e4dba1e0c1dd009a0f040f4887b081e34dc72c8e4b082241d41e88e5a881f0a9c6d743c19b860f047f98e5b1b0e3f6c7f380df08224d021e0c1ab1c3a51ac72941ab83ba0a9c9b587b50fa206ac95085851e4d0ece3578c0705ea05cc38385050e060b1410c822900b6562c390838b07520ecc313803503d22c6a1d9c7210716189c1cdc75905d90bd628386ef0a0a1c0c35780d5008e089c0b6809306c201a417a84b50d320e0e6108207033d0bd638186af058a14146038721016e0e2c10d822b26a10a3648188d8831f2ff41c4937e80b71c844bc841d26a1003605b88d88013141c37787070a0a13f438186af0dc21c84003800d093e123c24d80ab0012016c0e886f310f60a342e6931b031e077c6dd8acd1aa1063e6eb8acd1ae5016e95b805b031e0f3417a80711a850bd61e6807105e9016e95b94bb000e016c1e6807105ea34b469f8d4b054e16144938bc285eb0134359878f00c634ec69787e10ff616142ed839b122e16841c183c11a69016e234805b1bfe351473b82a708ce4dba02dc6b31c2634cc2c98e0702be016a004c0070e42123c24d80ab093e059c0ae80d5134e035402392b70012063c1e682f51bf639fc734804f18fd0bd602686b30f1e38e470782f51c35063e7198f8b1a063a6a004c0d5008e4adc0c7800910f6024413c835f920e03320d4c051009e3a0a004c3cd06be0ecc5d180091bf231fc73340098b0a00240d443b3809e012c6d341a9a0e61e3c3da87d326d61aec0d4435f809a1acc3c1912106f6367495d8e04831f03540238c4d031e37fc7408e77127a39aa0c7c6b30ed2016e71f82a300b5003628386ef0e0e141427e87030d5e1b843908007001a124c25180ab06be034443d804703a2063c2078963079a01c41d9440f881e33442308eb51d02351475b894b0c26013c1ea87ab02ae39aa207ccc10ae2277c25f83751f89063e068804710f607440b0840f031e01344b1803f079a15c43c78ef51f320bd478d440f8e5221ec0e880d1008e0134207803f079a15c42338993239a0e0c6e1837b1f59103e02686690ed200f4151840e86bf001c39080ab0b6a0d7c5f8857119bf3bd40ef8f9897e307740f2839d8ae23c321afc35f031e17d4230804d12c60f3403880631aa235c46b987fb0b0a54cc1ce435f8bea2fc41af8cd1879a01c42b88d4886bf36b46a28eb71d6a012c1af4bf197e233061e68c6f80e20dd42b685711af61d6c6c64bf1809a2fc40ab8c4d0f221e7423385711b024bdc6f14c4d87aa0dec7d44bf18ae2277e7ef8d8113be3b6a1afc35f0f3a4be24efc3d50b2516d600387210156055406a85b5134f07448468081043619641b2898e8b6b03542da89a70ae23bd24d3c18f007a011c0268963079a1e343e785711e364bf47cc49638ae23e222dac2270b6a15c41bd8efc8ed30dec77c45b5844e16d4394c57106f63aa2309c37b1d4916d601e804d0b6a0a8c33486130f8215c495f8ed68cd315c47d345b5809a103e82a846920e50bd63e992fc815732040f795ad2971025619d8a70808f015c0f48080801b141c37787070a0a13f438186e1001a21ec0e881ef03d2)) (q (ReplayFast.packedGroup 6 0x4aca6b850900fe0f8c0d4848300624e240cc4483a9721ae40db419983321b64177446582d6089c0b6440fa0a2103a008c011199d103e207877888ab18b49e883e488972f8c5f78bd8881f1bbca3b840f0a0a13f4357800902561d643aa93890d2a18740938109096a150c9c38454881f1db427e87030d5e002409583930946126c00988e50eaa34321f2c6a72d110f061f590fa86c300ec01f80391a650c8ea5c931706c10bc617883231fce0f147ed43b383c21aca1cec3eb0be2475c03d835e8737129424994a8835702ac0d5438b8822002a146c28d05e50b4e169862b135233b45414033805e00ca1c1d52f05c2415a122c62d04890b1e1638a6f0b9229aa1afc3dd23210cae1fa845886470f1c46342f18ba2175c2e58bd685bf337c0ee81e51e190b4e5388a6f14be29ac2988844858f173cb2242bf8446482a146c68518950996241847f2b6908be297853514cd076e2338571141a28c450f899f149906f636c82f083532804166419d8bde179c0f99576814f01340d4401186fe0ddc718400d8726004c1168231043e166c1c5862680135a0c00681bd057e0022005c00b045e5a8a004c0070d5e1c0c3838009037a0044055800d014d02ae0f181db03c20672053c7070e06029c05583cd07a20994a3d80d306fe35cc05f8dd684cb0dfc7c940ab815651ec069837f1ada374405fc2731805029e05380bf04ca51ec06982c706fe0a346d542c786fe350a132c37f1d42197c74e40bf807e0134359826528f6034c05f96a3012a0dfc6cd849f1ba902fe02687910f520dfc13980bf1a510996359804d04ca5a8c038837f1c6a127c7c7426586fe35bc32f8d72814f029c1328eb70cbe3acca3d80d31b5a0a36025809484cb0134055947b01a602541bf8dd081570dfc7c3865f1f15029e1bf8d6c812b021401c912a802306f40068095093e240c04a849f037a003400487070e061abc00380111ab63cdc7458f3f1e7600e402683d12936029c3c640118012003404a849f037a1c1c38186af000e06ac008947b01a609940ab828d05be02aa146c28d1a823a4c7478da90072526c025878c851b0134055803f0f061e348908d09293652bc6e44265858e0994146843f05a60b7e1e88d691eea52f46e642d39ac23d747688b9d1ebd0b1e6a08e931d1e52f46d44265809a0b1c01f87830f1a44841328dc92936349a163c04d1ac23b446e392bb22422412008c90b05a60b7c1638157015600fc00591cd0f3a00440548d0885bf0b4c02680051a823a4474a8d5d1d1d0b4e1958d66858f242c163803f001647343ce801118de02a46b142c79ac21eac7684095837a003404a82bf8a86240a053c1df014d08be3ce936c812b06f400487070e061abc00380951c3e3cdc7458f3f26360f4402687b50d661e24053c35f1dd50256004800d037a1c1c38186af000e06ac053822f057e51ec069809502be0b4c1638e291a623664a5e8e2485a7350474a8e931d1e36a420883d1009641d2163d31b0d661ebc1469121087e33fc67d40959b96025474a8e8f1b523a341e8804b054a2f0a04ac6b306f602541e88f44851b0a347b083c51ec90a361e883cb1eb1029e35787030e0e06ac377872102d608bc2c6848f057e51ec03b806501a630f45a380a7262e1e642ec912104ca36e49b58d98845f1184195858d045e0b4a0d5c35f035508be35980711d1d06f600387030e0e141c004800d0946126c0b586ef0e420e4c00993230d5e03dc0de83930026126c3909137073e19041178199059a45941768bb7006d08be32080b1046e081c9b3803700d2014c03288590eb633c20dec6af0e061414377800d0946126c0b587210726004c9918173064603dc0de821d045e195caf089070b62189a0dec76d058a0ea401782df1771003600487070a0a1c0c006816302c20b1c0de828d00b6322a0decf3b0ae206f2163c37f058d0d862c0869a858f1414004800d02c60584163837b00b63d221afd32915850cae1e683d51ec10b1e1bd85711e9906ae0ee81e51ddd02ae1bd8f44801b002438385050e0602ac00681ab058e016c71a42c786fe016c71341ab835606f402d8f871d3a3e4c1e881e30d6506f602d8f3883570dfc1f2805b81ae32b2006c0ab00121bbc38387030d5e001c00681ab00b6197c7508f8b009a037c1e6879303b6067656193291ded016e3908e8b1e6e06f41638ca1009a037c1e6848f0f261a6c0e8819929710036006837f00b6059c6e5405b8ae238a2006c00d02ce016a006c46100b608b400640ab80121c1c381849b27fe02ac0ce8f390dd63e3a0cec19d051a0b1e2b88f3a833b08b40d5819d02b606f4146c65f175506f67458eeb1e7e013465d41ab9c3e197c71c419d833a197c2b88f98833b3a2c7758f3f1d9a01340ef83d518fd02ae9ff80ab033a08b40d5419d845a016c04a865f1b95016e04a865f07aa079402d40aba7fe02ac0ce41ab86f60dfc7a4419d86ea0dfc7aa875b197d02ae9ff800c812b0dfc1bd8f5080b71acc1bd8e8c801b00341ce865f07aa079470686b31cdd0036006805b06fe3a5202dc05b06fe38aa02dc1dd08c9003632f83d5001a15c4749400d83ba1acc49240098dde1c1c38186af000e0024055819d001a016c251849f051a3a747c98f871de635bc7c7804d07a2077cb51405b801a1abc38186ef01561c1c02d809511b2) (ReplayFast.packedGroup 6 0x6f2132ca6f001a057400486cd0d5e00342b18a6f02b61c8408c8a6b06ba09944b1443187ea10c2537c00d158629bc28e817294df2b0c0048a6b0ac600340b9848f14de1bcc25f87e694df1abc366872101ee1a6c1928a6e9587002436686af0e1a29ac2b1800d0e420c840af811901ee29bc28f94a894df1b34357870d22c61d841c380a10066116416a8dc294d70024528c6cd2b7d23966f68d89010a2392512c3eb0bde07cc97149e787ea52524f1c7212aa6491a39fc73f1ef5274e4008d82801b003405b800d0a86274c4efc4a31205274e2a1816a88671a0434b8695187910c63208433093610c24d3cac3134d26a66c98e65183e3b9a4d3cfef13263f923f0cecb0f033a5c32f8ec08e7f3c5c2d18f668baf19041038236881f182caf7416f832a1e02008cff91f8639947cf82a5081d00360b78009002205bc08181fb001a0024232416f82de1f84282849f001a05a49aa85070d9a12740818009204e1cfc2eb9267134e197c66c87091951269e7a98467195629324b1d4a90e191d763a985e682df00342b1816f0206002481381fb0eb9242e117894a8ebb545c1178fbf06f63e6a0b7c5570012141c28286af001a1d740b786cd0e7e3efc1be8f768f334b746c7475d8fc200340049027045d1cfe43885ec8d7725f429789b48bdb035484680690bd9175e7dc837d1edd120e355873e88cb33646c143c38f323da2170ca4b0b92291a038cafd1fd90036038800c846309a452e94ca801b0024006849f0462129452842699ad6364c32f8d88846300342b1800904d22e2409794d7093e252c2ab822e833321c40de40ab80d6019c284400d801a01c61348009002321c42eb400d801209a400687551712126c247849d04da040c0b3819900221aec2268657089e02ac9ae80708157223436a905705c216f2038d081124a1c84ab78d0b0bb252ec05582c71216364c0388fe480231d540048187111a4d743419081100200444828d6a833300341348b8902ce040c24e875504da066435d823087230e447164199801a09a45c481030012126c24e846502560614a6b8683025614241e1800929ae1d54840805d033202ac63f801088cb00341348167020608c600487552102220a006c46500121d041348b89046219fc34589d718921b543ae872126ba00340b543919cca197c72e42318aae0e44004816b02321c841188591045e120a1c8c0092c7509a6134800902ca258c282935709261abc25186cd0e4256fc32b82290721258e1348963088a10ec21f86cd001256fc24984a30cae1abca3d806500ee1c84b5b869b059e1c342ec82e12416274a4bcca4d143e28c4a718a0c92c709a4249961912c600247fa90510fc208ba4b1c2690fc253f400481610ae2252c23487092bee3ddc6c78ee31d8e07842c9494b9fea3ddc32f900292774b746e74931acc23dea118d43b0462081449d492984e60932492c57d0af64f4c3f346bb801251b409586bb29320fac3f349059872307a117c22f149a14c452244839fea11a402e8ee31cc209d463f43b388d22b2c76383b31cc110de06885ec84d3141435786cd00121c8432b95bf04d208a4113935702d6123c24d8391886e1bccaa9805301a231b2134c009020609a40b38483088a2414438839092173b0472e8d0b0d652416306861f0fce505411b43918fc20d0c36680092b7e120c22682690936123c227839102ce1114029834f069a040c35787210d761a6c63e808303b623967608e5d15263622463c37f1c75120e1348167091e1f8436680092b7e040c28286af0e42120c35d869b059e220e4638c8e89071bcc441846e84d31f8436680092b7e195c1a683430206141c28286af0e420464241816b0d7608c410f893b11ca45f4134808103da302438648e588de112476094b31cb911261a781da886f0864110862724160ff420084490d3652a41708c7d0e1a01a421b48c786fe33a2422cc7f1c591f860048b3c8fa717840404257889e095c2de429f8a620a7a3d0c0990de64c9a3cccebd1e52090c6f4442d8c1a1874216478f8c1a187421a402b9846278401542e585ca09ba3c4c46715b51db610d822b20d11da612a827c835708a48ad40ab835602ac77581df1e7d1aee09586ba8eab01fc9ad47538c764fa2394c1f710f507ee09881fa8de7502c494423b8c1a187c11d46ef843608ac31346eb8c1a187c11c46bb8e42049436c937a8cd3184491046138c1656f22d8cc210b61176e2e785c916fd176610e92108baf4a1c99a85088867190421945d186ce53222e6c4fd2d0516d635c967e8b631ae4b3f80368b37526400d81528b1b1ae49b8440f881e119c57b440f881e119c57c440f88ce2bcc42283e395f214c457742ef984647ca00bc6112aa9002600380090256005c383840f09ae07eea128508835304aca1281230a1100ae01b8c210721005e004812b000e103c3ad948b0ea61d5c26b83e30056005c0d481fb28da03c417741fb8ac6103a00bc0090256103c26b801700571c0ca6b40178012103c3a9875b025600ac08480168057002420787530eae1d6c09580550e425a0c35785050eda158ca36949711ca519c01580f10c3e049c2a192cf0b1a07ec04091ef275907ee03b81fb28f60334494458d8c3a452446c8458890702cc0b543e382561c84251849b07c612840b5816d0a121c0c05b800c8333))) (q (q (ReplayFast.packedGroup 6 0x55c36a81750b9a05ec0de46d582b6055c2e6855f110605dc400868d88923dda181cd8f1cc237cc763830310d119fe9f8837f180635d2314c17f0b3d18960bb859f9002167a2f7ce9725d238b22f6c55f08ad176e39a86f90ef1148600487768a3f190400b84348907159c7fb445d811a1d1a224c5671ef110a62b88ff6883f3fdc99e8f7887bf37d496e8d9087871e646f943afac5215921ced5310b110e2602c803718420e2425a439b8d724e321c3c35506a62a6a0d7c5db035d0e0e84e90a90e290d7e2bf857d0c3a1854b16432789464ffc0b54325a4b617bc22e860f1381054663e815081b719042179367262608da008c0db00210b4e13d827901010b0e1d794c0857f0f2c04a42bd83660b1215bd3950cc900360068009268909b616390031b263f94a5e8df68437058423241afa8722e0a07ac2c701e906661f593e90bcd040e1f5911881eb3e7c1bf8f7a81d3057c23240a19fca10346c9409d8c5a46dcb44409987a20f2c7ec409394ba39747f493411fb9006e8a892a48023504c040400d801a00440aa800d0022006c0ac89de8037006c5c4800d002203a40978009094a124c2b1855704da0d7c049809919c6027406640938aae158c32b80e90e421bcc4a984590f4218940a9815710561d7c049409d82ae487a049c7210ec2024a00dc00d0022055400d40938d360c9451c401b802204bc006800900361c240498761013a0284306861f1992554ca5a89f5046d0286004800d0022006c049809d02fe141424984a509461b340ac812f0e421a6c19280a102ae120c119952326ae44e40fb8bf7010209ec927834f14ba25e2050c2b703e64c5a04ec761001a05fc00884930d9a03a4390857b0e7218ec19293270fdd024e00d870914d5006e24984a509461b343908a010e1a055c00d8765073600cea16823a8037234c30a806f0d360af498b4011801a02740ae81190012003400d801100660fac04e87210126446410d94bf111a194436a898b0d72148405082bf064a4c8a049c01b0022003404e815b0126046439080ab073a4d7435c863b0daa03dca9685b0806705fc446935c8023003404e815d002202dc04e40118aae0274006801b0012056c8138b890ac61c8400882c32ade54bc3b6890a8023006c5c480330e42003404e809301561d7c07a8563020600240ad902709e607ec163801081eb046435c80f701e900ce04e801b001a00240ad8b890156158c0cc85572b7e19fc346868b189248144eb80330751066681380930b1a03d41118147121503d62c681af0b61027604e801b001a002439085630a8603d4512857d111a194436a817306420e748ee83de81eb006c04e85430ac60034004872109e603d40cc843f02e655bc08c86570aae0b4c3af83211206108c2508a3885a70ccc8bb87650d7e31241c982c705a50666218809c81eb44dc04ec1990ec21d7c193801b02061d54136809d17120034004872103f6155c1c18099097e113c1c380cd04c6249407a80f70b7a4c8c35c849d26ba297416389a68707155c00d81990ec21d7c193809d1712003439086f30786123c24e8ac314720e0c31d839c8787006c5c486f30aae06643b0875f064e0274006872107860e741efc6b90c7628e21e1c00d2916006c5c48009013a040c0b986f303f606643b083270e420f7c16183c287bf1bcc2ab87610ebe0034004872115861ae425082c714ba364c96e8df6878706ac44141998036002444681030eaa0034a458198876746a416343278036040c3aa800d291600240bf888d033307ec0cc41bd9002099204ec00924d5006e366800d00121c840de83e700362eb42138b3d0cae155c3b2809d0e020c9a04ec00d003600240de83e7167a155c36686570eca2eb42138721013a1bf4193cc07064d0276004809c864f2eb4214841f064e28e2146c4111ad5099674b822ba96638b200dc01b0e1206f41f3800904564d5c06c81f713c609f2115c1bd0012003400d8709088a522c441401b80121b34357870d0a0e06f41f3800d0ac608ac06c81f504fa006ca4c85572056054a115c00d0d5e08ac603815f0dd508ae00486cd0d5e56fc390822b12c6123c0b9422b8012003436686af2b7e1c84115851f12c508ae0de800d088a002436686af2916158cadf83210e421d841a784610a9213cc0af8a3902061d04314864110e2323c1398a1112f2209ca8d41bd801a06f40ae8009001a09940de828d14a21d8428386fd07d61b343908119076617b4115821b20562ad21d9c5570d9a099437e800d0e42046407b8009037a0a34528815b24ca141c049870907d6522c2a48153016e02cc81591c5106e0f0c11783b31b050a3628386cd001200340bf82650e124c540de86fd07d617b40ad89d2837b10c4390800d04ca29bc37886fd0e121b34004828d0a3a06f425f838726fa03da0dec721001a09940de8a6f0de20a34a45854502be040c384800910e21124565837b19d50a362ab86cd04ca1bf40068721023203dc53786f10ec206f4384948b070e2b0c0198a390bba254c9dc83df05191bc6192832102e6123c37893fd19312b2e6bb8e411d4e0b046ed4ac3806628e4b158952878708bc1e14a6f84ca1c24004800d14d7522c4469675033106f63668265001a00240bf888d262a1c24a4581bd001a09940bf850702fa1c241f5948b01b620dc17641bd83ee) (ReplayFast.packedGroup 6 0xf0a07ac00f01cf0f9c2a19356814f31b48998cc68133136c26b800f07ce4d5c1fa80990e4222043ac81aa813302641a1812306d5026612c900a812b0b4c1b540938c5a463c398405b8c8e191453d400f801e016c27e8b1881230f9c34486810a060074386405b801e016c04887e707ce4d5404a815f097231dc60c809318c5025602d80910fce003c1f39355002600fc24d86150c3a12e426b8127270e101c6908cf9162602640734091801e057c007805b0afa470c1f58cc9106e15ec30a89f5267205946628c9f191a31dc49e8c4e80b7003c0af819d001e059c27e809507d6003c23e84ff093607b4053800f0122127c25c805a814f003c04a84fd07d6126c24e875d09ae041a048c095000e07ac04a83eb09fa003c24f8091033e11bc47b847d2bb210ec32981c1097244342ec81b3014d024627e809508fa003c1f584d7012211bc27388f6812316d424d863908da024202dc0f508ce016c39a804d01ea11a413a837f20ea35d20f6c1f929420ae4192405b9d2e3b4c6b58e2d00b63dba0e0c0d328f506ce139867e81eb362476080931dc1036e40883b0817f0d1c1664095817e067ca3d80d301ea003c24d819d09fa0f9c24f93550972057c06d8b31012903d605f819f24ba0674a3d80d3001e126c27f849d09fa0f9c24f9355097206cc0e08b31058e03d20e0c3e70bc906ce92e83e70ea5067e2a1800e817f003c0b385cd04d202fc26b841f001e127c1c884dd093612740af8683183e241489e83770ada25247e540bf801e059c0ce800f04d2057c05f419d89fa2c640074199ac062a0a0a9c869075a1f02073c0510f1a018c3e3880901cd025607a80951ad63d9c7b181531b9d03d66c98fef1fca054c6fb409586c202640f180f50129054e4ec80850f5a02ea07ac05d0f22414c3c187a9102202ec4ec8de4812b01746c280951bcd039e1c2933b0761036ea3d80d30df902fe25c86830fc2024e071811521e61ef202dc86908ce1b52007c00f0b9a016c27e857b0afa0b1cae3409187d613fc35c819880e34d1c89785f10bce07b42de40179fea3fb41e38070802313fc27d91370bdd003e27e805b001e015426b812b1662024c27d801101b6058400b84570b6a50ec048821f193a08c40d981c10b6231f40cf409f86860daa00bc01102c2056c244401189fa003c26b812b01262cc4268805501b602fc07781570022568c2928619002e5a3c1e0401189f6016c2da86b9252612d48b681530b1e027c00840bf89fa003c04980db017e13ec26e84d10b9a016c00385bf166204ac279816b01ce128c25282450e3e21740ce93ed10cd036e2e68093001e135c20f8567129502fe0078093016e13742688055085e33bc250937b13d20bba049c4fd001e2cc409584d709ba134402d80bf28f6034c38080930b6a23dc35c85212195024e27e800f1662135c05f947b01a617341f38bad0126410c02d805d045e1a346c790031be63fb40f182be817f02dc27e800f02562cc405f815701b644bc2da40db801e016c27e85cd226e036c16b82db21960b1c2128f7a81b713f489b805b0b9a497407a40bf89a20154193816b0df2103c07384a513d200ac61185d90161024e8bb86b50b5251ea007c0db017e13f42e6805b069a0e6c1f584ff001e05840498ec716863982049d043045d003e00381eb0b7e173402d85f502ae56442e6857103d63b047ca8d891cba120c06f931b09a61ed404987d126263c2c00793808beb001c279816b0946091652e8a4b149a091450f439b89fa02fc2e687e109f613fc2fa80bf01b60d342e687e100b612e4134839b1216142c341808725bd0e6e0ab8b3b0721036e05f84fd073602dc06d439b817e13f42e687e109f613fc1cd85f582c22d0c1c8439b880e10bc13484a307224c2c98d40bf8b9a016c1f3839b175a51ec06980bf20860d34117439b873605844ef439b89fa17d42da847d073517d627e85cd00b611f427f839b07ce17be92e85e5858e32c20ccc199106e432a2edd2cd1bed16d62f3925b03da432a2d4c73b01a62562290d37b27d912663238b5681e71a6407943898a8632221b7c1e90ed10bc63188cec859f0cdca7c42bd8de60dba118c4810b6907ae38484988353179415e41978c9248b20c6c3e70b5105d602c8ce6827f1b6c64240a79de217bc3cb8f4080b713f409f805b02c2055c15d8131257a50940d494a1284e01a40e881f103d611f429084a3094a17d4a5d81750fce1a0c118879b032e52a40c684d3295a029c178878c832f183c3118c5882eb240ca3d413f80b605d427e84fb027e04c41678197035252841c88b430f0232c2167c4fd0882157c0cb81a9209505d608c84fd08fa176c3bb8b91059e532209fc4fd00b605d409f819709fa13ec09881a92942252c1c88b430ae23b020decc5125d2319209fc4fd00b6065c09f815b0abe06a40c5413f832e016c0b5813f027a13f4a13908128f607c43208903046e175c2af84a107124e720bad56b0eed02fe6c78f77017e37ca02dc1bd02c21734ac885cd00b613f427d84ff02ea124440088c703022d0c39ac37f1d4505d60ba86f100b706f427d805a837b06f42e6855f085349642b38428837b05d40de947b01a6157c091818a8e03185c310845e837b277c0de46fd8abe062a37cc60f0c4210d2378c55f08ae136c0c546d5a226532a0dec16b02eb)) (q (ReplayFast.packedGroup 6 0x15cc7e641cf8a4613d452b419b8c4607a4128819b1382073a2edcc2109610786391905a824b078455e40f1824a00c407893c28b9b184c33484588b8b1b049dd86e88b6b076437145b1807600fc72845a9830a167a2ced5c719a62c3a1f4c3e91b15154e2a9950e8b1f177440145538bbe1f4a243c207090d1506583854b15fd14962b18d0d267d1486034806706162162068c35701a25802281c5c11781140689b93cd16b113fe2618574874b1ab42f183a489f71784388439d8c560e72273d2851565031e36e91b5012e0eec063433185220cc226cc6552ab502662bc809889ab582cab844cfa50e31aa225c44b17d512fe36585a48387070c2f0950e896b07fc1a889288943194c0cbc6cf032d0cc6804833124f90edeae983530d5221f483c83b68913193c44744838d82565a22ec655039216f21dbc3b72a7509261a88248883f0d5c20f433182224a720a7c35b0522053c19886d32249071e202840317fe00da08fc11f038d115e36e8ce5023d114e844914e85071a24141443b8e4610ea223c111099d10ee23f89c0886f1a9c46844358c8e1152218c3a7188d10a6819836080870d44021442592f63e8a20fd59720660c6220dc3310d2e253a0f0c1d703c23c5a198c6af24c60a4462b833085071a0434b86950505103e134800714fe102e19b8a3a84d309a419b833b14390fa62b98d8887bf021c0468d2a87831b4c17743bf8512419a1dcc0d926c90bae07082eb2a910ece4f78f5306e23d5a1d8c45d0f964aea1d6c5cf138d0ea62119270873718c4352841a80071a9c140878a800341b400087830f52000c95c43919ff63b1c2618fec86df139444b436186ae447a193c6410cd2439421a820b040e2782192c83f2be90c7e32d89b086071bdc376869a85db247cb1f408b839a0bb2044c08b0112213a177c6bd27650b86b2e8a3e858f1a7c93042bf86a628ea15ecfc104db10fc7d84269947e0cd45164255a1da47fa10fc21f04a90966103803684ab3fec2b59000848b1abc90c421f8ace087a118c56f1ee1087e2b78ffc83db468c41d809a83b715bc7dd402b816200aa0e5c0130822102c60741b380260e4c05b878e835f0d8c176419f826243f20cecebb1d96168c7444191888e4d1a0adcfe128f23fb2096c01307a20f1467b4103825a15d2068c6091e250336029805908ad031e0e58036816b1b1c4e540a79fda4e4479840958a620252050c3652731027e1a983551415027639885410e5d026638c86c710da441a04ad5d306a6153427896851122144c3c2861a81270d44b004091912213c2008c54d14c5003e008904f00221874306809100260e4cb32800f012613f4b3440938af615f43ba8d050126067cae340938d121a042808503002f005c15e4091801e0044110833301220024199800f002208842e2809187ce4d5cb1780bd08c2004c1c9857b0afa1a041388881230202d43238d212d420244225809d03161a7c2988bbc812302f42bd857d0d02024410f805900e35a944e14011869a004200bc053086d0046007809329921dd404a84fb09fe00440298453089a0b4c04f401189fe13f427d80950aa6134c26b809329921dd40078071013212e400b815b02be055c008822f0605005e00b949517fe0b4a00bc00721fa089c1a18431045e02840b584a3002d02860b288e519d20dd40ed409f81a2014c99a80a70355025604994c90eea003c038809909f613fc04f8053012a0b4ca424095801e53243ba809f00a613fc27d82d3001e13fc27d94c90eea027c43d81ef0e52497406884fd000e43f4a1d80cd0b1a10c401783a9012a05942144095812a02841f4409f89fe13f427d800f0972115c26d83bf0206025465881570365025608182c70d7210a4110849b0b39024e007807101320ccc27984b9012a152426b84d509a615742a98775013e09640c889e709f613f427f81030126057c467819c812706cc11782e10332119c0494095801e01c404c84b909f613f427f87791102027c32d825904aa115c22d90cb00b2136c26c86110c42040c04a819d063e06cc99183b280e3157c04c800f00e2031c0af84bf1a1a10a2063c55f018e54fa0cfc467035d031e00780710196034413e81f503d2031c029855f03021b7c179947d077231f2038c0990abe01c40af85cd085101c604c86f08023055c0af815b09a6135426b84fd09fe13ec04c80710021067619080948323096c12a85bc814302844d440f58c5a438a04cc34d0322003c1f380f529921dd404c935701b21184199819f0a92135422281ed0a5a13f427f8047219606720f6c4f3012623a45438c6d104a0d4c9488a3e833f003c1f39357032203d404c83f5033e07b210fc6d10a0606320f6d4c90eea0fd400781ed09fa13fc2a1819d820644dc0ce41ed877e194c22f4191801e0f9c07a809926ae0fd42af8191033f1104223819e83673b2c2ed8ee6833f51f434381aa81eb003c1f39357080e067c07a807b250e50bc113924718364b7461b419f80121dd207ac00f07ce4d5c06c836f2196026407a84fd0a86040c89b819d04b244ec2238229249106762f28161094609b20c5c62d236e317a07ac00f07ce157c06c9357080e150c07a84bf0452089c1938c4481eb062c0ad819c81330d3407a800f07ce4d5c26b809929921dd402a80d9080e08a405b8219014e10f40cec3df0ace) (q (ReplayFast.packedGroup 6 0x27e40058c0e81cf16042bf803301ce046205ec08301f200cc00b80130232049c2e382df021202f460b85671a362364a0584d7195e04b4a0f90bf2d4502f62c0857f0179049e07c8083024e15c468041278066046400b857b0afa5a7c1f58153291e07cca06408381f200cc00b8013007e0e4c08c812f02ea344c1e88083080e10b43c783e70b8e035c91a84b9010231c40e8812718ba01348d58c82824f12e40198013024e51e46794083806603e408c85810afe020c46c80e700660464a84942d27f5020e009803301f204640ba8d1307a216042bf8cfd021200dc04185ef281633cc1c2823d015a304a0bac0330635054e00b93ee81e3170c5df40dd98aa005c2ee805900ae0154019857d1a26326c6798ccb0bc101c600b857b0afa25dc4b785c312d100ce2a28033008e01ac00b8071093e019c28480dd0d121a5c078875b224903c600b803300e2019c035849f0a121dcc06ec4b9002e177402c812d00aa014c6318c3519f2054c6274071802e1de40198c55002e177402c805700aa15f46878c632d4a2c0c67c4047802e177402c80550d121a542bd857d176202ac6058999131a26442e19456806700cc0b283d280671514019804701ba03c42c0857f02d22724653826b00e21854344876304c2004c01f8d1d189e348460c867307a212e411d8c8105364c0c3de96c310d2327c16d8c6281e3011c110819f01e205d20cfc047002e0d1c0cf40dd8d021a54019904f1752005c3bc80dc808f03c401986950d0203740238ba90dd5011e0d28167008e4df20d2c03301ba005c0d2932481bb34742b68d04806700cc07880dd02ca14a2078c0171821037601981dd2d7205d2019c23900660774078823501b903c62a282b905520cbc00b81dd05be03c456c8cb685bf005c2bd857d0bcd0ae60ee82a9065e005c15c877901e1067e0cf80dc81e3005c2bd857d0b023354690844b280e03c419b940b10be5a9427542b9802e5a7cb4e801700260e4c34a922f28490aa62a281dd0472059411080170ef205d2130c0172d3e037211cc15f02ce07740b283470bea07d400b86890d2e1a3cab18433285e0bda11ac0d907ce31b20eec1dd046a187c3068163047108d60b281dd8a8a09ac0ee945b04c2077406e940b025a1f8c11a86eb015a0574a1f8c91064509860ee80dd002e15ec2be83eb291e516a0eec1dd01ba0984135c0170ef109860b3815f281604b42bd9509017e324464b832283bb005c06e83eb2aa206960f981a482eb005c34b82c90b3903c61b88cda808f0ae4a84401d8d7614c429a8964802f0074a268047021e005ca2480470b0215fc073c109017b02b401b4071ad7208ea023c11900e2007402380172d72187c4244071a09e03e4038801307260074023801728c614ecb5c8c3f0d2e0b242bd8775001a2c1c5918b1115fe15042658af480e3011caa9801d808e03e434486810e0e04c438481f5017a50b407383e701b200740c6859500260e4c2bd857d2d4201c2073c0e701f21c1c68285711a2d039e05e8017006502f6182811901f2011c3848707002e3204306869720461834340873d00260e4c2bd8cd5189e3234b50911505522c52023c0f9008e005c383945a808f184c00bc0130726039c0ee8261209e03e407380f103ba005c110857d0afe13f4b15860f02c21c1c38188d9025a011c0e5826a808f055c0098cfd05be304c638840d0f55005e07881dd01f204bc11080e70afa15fc27e962b0d121834340961d002e0f9c05e80d9031a04b4023805502ae31ec881861102e9005e07881dd01f204bc34486810a0a005a078c0f901e2039c0098393023209840e085e32d6d09860b0878e81e3039c0098393085a03e427e80f10e0e4fec13081cb209e09ae3ba800d172625cc298877116ed09860b081dd81ce0462078c0f101ce004c1c9842d0d1215ec340870d0fce345c15c811902c2072c30d8b8081e3039c2be80f90af64f4c0f98ad70231039e0b280f903ba039c2be857f01f2077427e962b07ce185430e80f10a864e1a078c16702be0d7c07c81dd09fa098434486150c3e1a3c2be86210eb6111413585070a8651ec2f1856300ee03c4219462182ce14ec2b286890d2e15eca8480bf22390d7e130937c83bb03e427e835f03ba03e4344868104c21c3431b86970c42185430f875b131e141428382d3278a4b3a31bc0f90d121a0413081dd0e1a13f42bd8621034a02fc1af86970eb64b3a0d2c60d02ce0692310c1dd0d121a0413086370e19077607c862102be0772310c57b0afa17920eec26101f21c0c310857d0afe13f4b15860f002634146468c4f18ee33140ee891128dd188613080f90e064df2130c15f04c1186e009914b1919098607c8709057204c4383857d0afe09841f3801d09fa31ecb1587e3025a0c8e6278c7f18ed098607c870905721c1c2be857f09fa58ac3f181672a1217d463d8013007e341463b8261183103e619180f88c1f183c8a48c968647037419183d382c60f4a019c16300650c8e0b280dc8573004c1c986890d2a1a3c2bd868103e20ae4191461399660df466a46118096004c01f878322420004629460f80a2012c61445f58d121a3c02b914905b610ca2f7cd110ada33f22f2c1f327a5106632d84188bc701ac032846e8bc3168c4c845dd80d601a4aa84387830a53f2128c387155e0d4459c41e99f96) (ReplayFast.packedGroup 6 0x1e343e7849502ba3b4c00f84a71089007e778893128ca059c0b1801e892b15c47bb42f59e8207c40fc811127fe24c47b181951ef601dc03f807b18123c5c237840705ea3d9c1c291d529050bd6088807f26aa3ddc21f8448832b3dec1ea83d11ede4ffc7b141119e8207c4778803d00ee01fc03d8c091e2e013c0fc8f7b1ad604440ca8f79030e373c0df83d50796170c7b741bf83a212da0cacf4103f23dec2b58f71032a0f447b184a3037e126c0b541bf894604440bb8264832b07447a0807700fe01ec6048f17009e07c4778803d02221e343cd85671eee17bc769817702b2045e74b86b31c5904466b581f11de200f403b807f00f6302478b819503f23dec0e88f570bca373c0888e9703063de408b83d5079612547b741178bca373c78b804f0f061e542b681bf1ede110439f411183a201dc03f807b181207e40f88ef11e2e06546b58f570bca373c7bd81111ee251a43e08117257e1304769817d1ef1044608881f91ef601dc03f807b18123c5c0f881d104ca3bc401e804f09460bd47b145efa84635aa2f2cf17010a521c3d487d9270517860b28e2c8bbb091c78b82db0b3d17660ae8ed28b8b15bc7bb423184623dda24ac4411ecd0b560ec82d51e2d0b9e1e38494824b0b9c09245c3887e3d9a2d1c2d707650bae2b38f76843711147bc41f783ee07cc77881f91e8204cc05c821b1b9e3b4c0468e2d054e14bc175421b83ee086c6b584111ec6128c118421b83ee07e410d45819ba6382214cc2570c320d0c2c093eb053216762a191f28533439c12d8343041221240f780d904f9051614c8145207516061048343016e0e24968457d86a625dc2be8b6d20a21b242a78b970e9a227419b889115ee1e148af8c87170515f61a985810afa2244818859d05722bdca3a87dd155656ac5cb459d96f202542cad051172d16062a68b792bc6292a2bec35321be43343278b8b108e2aaa270c0070a45131638787130d3a138225dc4c509763b0a25ecfeb097a3aea1bcd25106f2179492742df88fa1ad416f401b86a2006c049457b86ca4de229fc1230602100e63292e9021e3142063d1b500b2031a1a5c5450e810d0634f86c12b2900be521857b005e15f4a778b2c805f15ec29f8b71005e2dbc1a5834106c6100c8d6933116d606e40e68b6910f216fc2e086b116ce128c8d344038a7e2dc42bd802f16de0d2c35e9598805f100c8378b2d012a00bc5b244038e4e53bc201457b8b0215ea2c2c3652b3d1606576905116de1a9c19d8581165a100c04a828106a62d949f387dd0d8e1b044318b6916da3d1c9978b670b7e2dac31895f308c2551c5214581a132290a2bfc6ab240d0d061a98341165915f6186905108072cb45548b6f08062d9c3188337048215ee5b8853f920e290a201cb6f15522cb42018b6d0a7e15ecb438aec8af72db45968b6f066e16cc2df8b6b0c922e3229fc53f1551100e55484030a7f09cc5b544038a7e0cdc20182f9060a4514576453f866e16fc5b590f510c603b6818878501da024a201c6ad128e100c5b882410c5a2daa201c00d16d5047e1448174805f1564186896112b6050c969802f0a4e123408f852d0a7e2dbc2018b6a8a83441c2fe45298da21abc23e812c899714c419b91970a2512061a79036887b1b248ab855108e64312219c2fd0b89108e80781472b720966105825885cb0374172441d884610740a8442d8da61af419793988097011c02584b48807257c554804716590f4e19b833b15c90f0605686e6876f16fc2e4876a83c30d4c3dc4001800207821d4c00107810dc600083a886070004181435f80021bba177c00105dd0cbe0008f42835700040d5418f8002063a191c0010bb10c6e000892c8603000440a42f7800227c2174c00126110b7e0008b908573000460e42a980025272141c001164109ae0008ac884c30004aa0425780024322124c001264d09160009246847b0004a9b40f7800203da11dc001087908e600094a883bb000492f41cb80024dea0e1c00126fd06ce00089cc834b0004931419f80024c8a0bac00110ed03ae00080ea82df00048524153800241920a8c0010c4d04b6000869a824f00045ad41198cd6572a017c02f006a100c42d40f994b6154453340f385120bca078c6a70d4a2bc2073c6472c96317a06ec00105d1000e19c800281a3193c06840db866e0eda05ec481048902be19b87f0812b0cdc04a40138c92004a041c68b01e501c632a81c2809314cc84f90f10cd60fbc33a959b0a25011e19b8248806721640a840178ca6095a00ac1d70601004e1a8907c801700f40b74001806606cc00a800b002e15ec00080470066004c34780710a5e10441418119021e02ac8b28049180a410c2af858514bd0126019800b002a04640aa904f2206007200ac00b002e037400a84b90155000600580170bba015463080531866015c0198d1300b204b40248013297a305c62d8000802b005c2ee8059025a015c0248033002600fc64d8cf31a2607641c285a301b61e0a005c03300260e4c00580af002a3032005c0e7001600cc3b88083017a0464009860d0d02159c07c841101e230543a184452d6d03e6041856701ce002c0198119021e03e4a248017006604642e384b900265adc222844128f233d2078c0170af615f429a852f179e03c45e2400b810602f4019811901ce072c00983d10ae2))))) (q (q (q (ReplayFast.packedGroup 6 0xbe46df81d70dc21b4c00a82f30fd60a2444d8c68815337b402b80591bce36fc0eb803f0152005463487ea815301646f38ded00aa36cc2618def05f2015c179829108860a2419a80591bce0e1401f83c700ae36fc0eb806900ba37740548dbd262e08b42c18d2b0f1a10348e940a980aa36cc02c8de7098637bc1538da3093e15c46f9408780aa36cc02c8de7098637bc17c80570da60bcc342870d00ca51ec02c8de700aa36cc2618def00ce12e402b8dbf080e021c6ec81d70152264c6f240a980ce527c37080571b7e01546d984a3074e368c98d87b70fda005414d82a722ca36f2046c27d0009021e25c84c31bde1c24a4f407783a2075400280d9186e01dc03fc24504f901ee2c1891680ef15cc027c3b91bd9010602791b8803f04ec16e80fc800b01ec2488f7700823dc40028ed302b238b403d8f6f00ee35ac00f849b1ec60f3420687a50ada208c7bc851d022e1594006846a80f70014769807b01d201047b8807f1d2e0014769801f24f2134403d8cb5093a0ba203fc08d000a3b4c03d81591c5a01dc6b580871ef202a4263807f1ecd02a606f81152cbe1ef2043c0051da601ec0ac8e2d011a01dc6b58445010e373a046c08d1b9e01047b884070381023603d80771ad6001476980411ee2007c0468e9724f203bc9bb84b91ece52bc3d4880513b207c2046c0771ad602140028ed300f605645498e2c80f701047b880051da63ddc2b38f7929163a5c03d822a810f0214a7880a880f7001476980411ee232d40ab83b308ca1294249823880ef01dc7bb8449000a3b4c0aa80411ee2522c13240778bb200160208f71000a04cc03d84a31ec63ddc00f85670922021c7bc83e70b8e0ebc03b800d17ea2eb41468a4880ef01047b88005026601ec7bb80771b9e007c2b38f79010e53f41d78e97001a0ec42988a7e810f01ec7bb85671ef201047b8800509463d8c03b8dcf011a12e426b84d31d2e3d9c071811525be0e141e287bd0a5e46ca03dc0411ee2127c0024077800a01047b8849f0b2201047b884451ef2127c175400580823dc4716803b01c24bec3d787b522421f1403b8f77000a3de4215856d1b9e3dbc02980d307ce11047b393551ad6021c09d854b00f62cec040812b1d2d001671680e125f61ebc89087bb0f8a01dc7bb87b5007601047b881111ede045c0928005010e02346b58dcf019e014c173816718fe0ecc23281d102620b5404083eb1ef5049600f813b0a1602ec6e7844f1ece31a495f8e9711fe0b5c092411780823dc425c84d702f901de248856702223de2020c5731ede01047698139022e38b2020c1770ae63dbc02081391c5a05ec03b817d96763a5a03bc0770b4505ee00f84b911e23a5c21f84c31ecd04e609c817d1da504e62e2810f02c635ac0bd807708ca0b5c74b80e303020c3409c92b90f9106067a9801f0a8a09a20bec1590b8905ee03b83b282ef01dc2324117822e010203bc0771da601042e281651c5a15cc7b78117a5f61ebc8908111888a4aec6e7407782be1712020c56b1ef1007e0208dcf00ee3dbc00f8f710ad6086a03bc01f0ae63dc200fc0771d2e01046e7801f1ede15b47bc817d1da6038c08887bd0225044600f84911eee04440b181110f3601046e7801f1ede15b47bc817d0946261a088c7b10082373c00f8f6f0ada3de40be81f31da5007e0208dcf003e260409781311e82167c71680411b9e05ec0c38ed31ef2110403b8e971ece131c43492e90f7a0a94153879b1ea6044477840778082373c0c18f790302007c2cf856b0ada04a47b889811edd010603b8ed3008205dc74b811702b2057471682c11ad5045e03b8ed3008205fc346404180ee3b4c08b8e9702f23de42b380410765045e03b8ed3022e0eca03bc07721423a5a03bc077030a3de40ca82eb196a12a424b80dc80ef01dc09980b91eae17740c44195885607ca088c22d0bdd01dea2f87a90f7e4afc74b87b300ee0d3c2cf83b303e632d41548165046101dea2f87a90f7e4afc74b8f57030a3de416b8f4106f63d4ca2f87a70f36159c7bb81670bdd007e03b801f1d2d01de03b81111da5007e00f82f900ee3b4c232811782ae08aa03fc441127501de03b801f05f201fc6b581951ef2045c0df41f3a5f638b20dfcdcf295e1e9c2b384651eee05943eb8e2c832b065403f8d6b00ee074422081831ede3a5c1738592832b01fc6b5803900ee01746e781bf1b9e10fc96e84631edd045e220856d1edd01ee02881d105ea41ca03bc1d1003e3d9c03b8ed300fe35ac03d81951b9e014408b8f7b03e63bc417a803905f241cc23287b528de178208bc01f05f207441e584650b3e05940c08116832b00e402892bb0f521e444ff81f880f701fc6b5803900ee3b4c7b381d11eee01ec6e792dd25761ea499b81f71ef501ee03f8d6b00ee3b4c043801f1ece01ec74b850d06ea3de40c38f5680f7007c17c807a80ff12547bb81951d2e007c17c807e892b007c17c816708c9065600f82f908ca0584115407780ee04447b3815d03290bd61e481f9878a3dc40f8c49b1ec506566b581f11ef205fc0ca41f19d2e131c0ca817b1b9e52bc3d487bf10d205647164195803e0be42cf4111803e0be4312407f8ace16a47bc407b8302167a03bc01f05f20bac3148f78803f3d0417a8f6f03f204440ca81f11de200f403b807f00f6302478b804f03a2) (ReplayFast.packedGroup 6 0x124489820500a60054033806500b201a40358953019a279c11e8549042626144de862f0a5e300ca51902d0bda11cc4d0404980b2014c02489e7009206240e9814f014a039c138864700b2014c4a980cd046215241a7963f112a20fcafa885d12f9039e02482530312074c0a787270c5a0074066865b046215241a782c701ce07cc199833702fa06fc19681d909d50296024805900ae014c20c404984a606240e9814f0c8e0234032806904fa23f42a6826511f2119c29783ef009201ec487834d0149099687388f5012a45dc48742538312074c0a7808d00b2014c066855907fe5254452414f829e27cc02c805304c9053e066814f0abe23720a7c0cd13f6265446e8559135e14c404a90eb129a148c0a0814e846301640298bff2929074e0c481d3046223720e9d3450aba00345fb805900ae014c12a82530a5a158c46a88c30cae155c22c8645011a232c0e983ed114a22ec4268419107209c4192419d80b2015c02a8fef1ffe130c0ce426b8db20d740f8426592a62172118c563019908b647a808d129908ae0878e4884370d4c4aa41f992260d4c47a41f782862ffca6140f380ae015407941f3936625dc84f91070e9a1afc33e41d5a8ca4bc428d418983121c9c0ea877483e30a4489241d98d8e192c883888f1286427c49f41d7a4e622d20eac05900a6274406687570eb6062448388dd0e4e0164029800703a6116400e8bff115a22ec45286a708ce28120e9c05900a60caa0c4d051031106fe4ab8564814b18bc02c8053103e20fc20b95f5014a09c42e641958d56151c90341898eea241c474418780b2015c4f586532471060602c80570ca64ac20bec6cf19c903ce18280f282f7432c2b2408d80ca01a411f8273011905de514854902f6221c41f887f21c206042a4853114521c8445588a702fa28740238a090cb205dc14f855d144105f6298862d115a0d0c0be41818a6218b439388ad066609a40bec299143e0fbc23385172ae204cca8c8a0882f714c4514872702f505862988a290e4e4d143bc816102f7317c199957f04d1058644386572c3e28a4298872102c205de0bb8a1e82c320fc0b041779156229c12b8245143a011c504416188ce18bc1b295711411055e3ee88752031006e13983370c5a1c7432481ff06a2055c396866d0ce2006c04980b90fea20fc427957107da42c20abc1ff0c921c74443887f0fbe20fc5ea824d2ae2181405c84612a4904fe1fa854323e61074092413b8d461a840038b1482731af4147812c826319041038150824b02dc481411780a6016485d41158c820544105848682231354a3a40fd93b609a2077caeb2c8d03a65758b2a81bf32ac57c40d3926e0cdc48a40cf84721c3a055c3ff23621c8ca7a920908460dc2054c0b70a860e9c481407780ee021c593831310b9021e51584ef15ce0cdc0558b09028602a45508af724f621fc80a8bd5010e2ca42ad94a4810f13bc0438ae6815302ac58485350151021e043964e815728ac2778ae701562ca4393892f126614c42918047152a0da429240ab89de025457340a995422bda043c54f20822c0203dc54d1072225446f851280ef01dc8288b2680ef28ac48387270ee50186aff90910dae0b7c305947d05c6401a02fc6df184e09aa027c4fd001900f636f910f039a402432a93b104220ef409f8c7d024249f201cc7210489009e29d9628802b009c6ee80151bb201646f380571b7e01546d9805d007a368c15d816102ae34ac6db80a9257e00e402f87c11b7a074c839403d80aa52cc6d9402780b2379c02b8dbf004e00f46de91650b06021c695805f1b4601dc6f2838500f607640ea80611bee0014203840d009d01ee02c8de71bca0f1402a93691b6501de02b8dbf0b2e37dc0ec807a80bf45942c1805f00ee379202fc0591bce02a401c805d070a245c3e3880b0f1a1e7402f80611b6e10440ac8df2810f00f46de822306fa001203dc0591bce01546d9859707b637da01ec03d1bca015c6df80551b6630946d18077894e128c6f9856f1bdd00f602b8dbf03a600f402a8db300b2379c02e83c500ee34ac83a878d184a10443cd8da31be6508c0ac8db680ef015403b8da302aa36dc02c8de7078a015c6df81d3007a36cc02e91ab257d01de02b8dbf00aa30946d94027853601546d9810f1b464dd43da880d0f3e1ec401d8333002a376402c8de700ae36fc014805d0b6a37dc0138dbd0566021c3c681d5000a02ac6f2807b00ae36fc0ea8005002a37641118d2b0b0201dca6887091bdd02aea4482232d31021e02c8de700ce01a461b83c5079237946f785972632067a013c29b00aa36cc0878da326ea1ed43e88057254236fa00ac0551b660054013808725d2368a054c3c5079237942518dee810f043c013801500ae01546df81d700b2379c48e86df08fa13b4251849f1bca37cc1e28087071634aa043c161010d009e013808786f63772013c0271b7a0be411093f0804f005402a8db3054e0a8c6d18ddd02c2055c0b28d2b1b6e37cc1ef8c8325be1ef42978ece802b021c00a829b00aa36cc02c8de7098637bc25c82f9004e02ac37086d322b202a46f284a3072e0ad2043c0551b6601646f384c31bde12e40338086802b01546d980591bce130c6f784b900ce0054043c087293d005602a8db300b2379c2618def0972019c0358ded0a1201646f3805500ae)) (q (ReplayFast.packedGroup 6 0x9fc2a4894101321dd425d84bc80bf0cec35386c72b2a253202bc35b03e1014e012801d00c1012600e901b09d500960c08023003a00a40298049004a227404a89910aaa26aa012c029003a008c0c0804905021a9c18680a50049012602480b51255014e011830d014a00a445686a705022354012c6c729a900560118029003a1d1403380690ee60c2c290834f00ca0cdc00a88ad00be238200ac02900ae01540d7801500ee012447986c10911005602980150052016402a889d0fba21d444880251332025484389b280cb008c290834f003a00a403480670616015c02a8061035e0d6c47a891512a2193c24186a7086622443c280a50ade4a32030d01b1169017e35382810d824f9a024c5310a6a24848078918804b1b0417e9283202e3b5412e8ea2804701fc014805f00c2008c36086c912a2266404a82b91365008e012805f00c200a40338023012a153429889f712a20b1c49f8631021e44bc4a2402380520a2402f87450ee60194035805700aa0bcc17c802500c20124011406b8536019c02a806b0a1212e408781bd03b9012602f8029014e23844d995af00922662053c33700a6005402b80550ffe0e04053856f1d86090c79640a78d3e223c96285f30dd215ac16340238886008a032c06505120b644ee404980be019c024949f0052153c05780a7273e26ca053c053002a015427a90a11d85019601280290e8a017c3b9829b00aa3ac494b822a804b00a43a2805f051201841a7821b224a1b7c1aa835303f2009445a8951128243ac0fb894280c30074a76402592aa110c2988023a73e250a00ec0e700c2029c06980db003a00a43a2806500b20094011805300d21dd41fa80f304fa081432d900b019a05fc0a940f3868e02dc873924d0459039e03080a701a6036c320801c81b7036c02440d3814e01840698915029a2484298852f126e404c48c40d38092034c07385e300521d143bb917681cf0184296857e803b00740a689550a6a24fa069c0290e8a1dd4024806500d611bc053806901a603cc32d827d21ce039c00240f387ea0164029816f08be25544a680a509d6152435386470c5a59e2069c3f500520124230805900ae194c0b785b912aa253405285bf0869029e030813300520124032805900ae014c0358353014e03cc08b92890c12226486680d308de0fd432985bd08be1afcae14117926e14c445681431241034e4f2853101a503ce030852d2021036e98685e281a726ac0a188d4814f029c0308029026602bc16785490a5a1144033806500d201ac8d8801d207e1d2a053c0610a5a114403fc00713e5018603f8141028601842a48133005241440538943015e26d2053c549014e255407a894c814f0d4c06d80a70abe267203fc0610a9204cc014874500ce019402b806900d601fc2cd88cb02f623548838891106a43044748517068a1ad41f791fb117501fe2a481330052053445a8353015e23a403f8609113258fc46e407fa512569c4564061805201fc030834f06a6075a030c07f026600a43a2806700ca0164034806b00c2232c0a688b501e6034c1b590090b5e235405781c511d22244818863f25121adc45640f3809214f42f140d380b201547e78eaf1f92131c82188c280c301fc099802900ce0194034806b0a16166c030815f064215347e740618052016439b854d014e19d491988c312ae0184474407f826600a402c80552a0e050c0a0834f00fe110c4a184e9014e250203fd507028604cc03f8545005203cc1a789b5066e0d8c47e841f0cd619dc8ec407faa0e0d3c03f8609113200a406990cd1356045cb1f89ae822f015c2a790cb1311034e2a6860911321fdc41d967c80ff541c1a780290092019402b805300aa01a403580d301e61c7c08b8f2f1d8a37c41218f7300fe11ba08bc54d005103ce06d834f0e6e15341b187f9121d034e0148057251224842288347136a0cdc16783191e4626940ea81b51df9029e3649200805301240698029030e0194035846f014e065450340a781a627ec2d0804908c218b4053913713aa1a94b1e85c110ca218c40787850b0e47f41c9852d0249029e034806b014d00a606996270051034e135802900920194029806900d611bc08b84070cae1d6c2b180cd114a09f405b88dd116a09cc1a88d5f25ba3712052c0d3014a0cd44aa40e7929a09cc47a40cd80ae014c102826e814b0cec069405f8da603ca014c029019a2fdc024806500d201ac02f888108de45dc4f289f3133a003405489cf0bd617040ce405f9102017c48388c280bf012405284b900ce017ca4f804f120e2372052c4b90092019c29880a5293e013c8858557135d029602a80a50ade3b0a052c5310e4e029426384c31ffa2fdc02c805700d201ac2ab801d13563ffc053c0a90bd5029602c856f1fd5017e02c8055072100a605289bd0696281c29880cd1a32012423080230052029c35c80e7134211f40ad814f09e6017a0adc05900aa1524825414f8a6201644138985074e056a073c049014a26f41a58a07019a029c29880591fda015476384610a96130c41380a91309029e29880591fda0154763846113aa47f44448787014e255c4d0854b09fd029e033806b1406029c4d085092989029e034806b0be2016402b94ad014e27aa066c04900ca01ac2a1846e814b46c4033806900ca01ac2ac94a28093074c0c4814f011a) (q (ReplayFast.packedGroup 6 0x15ac7df849f1f75017613a9610807701fc01d8fbb230e084c02e89ed05ae3b647d18445025237741bb8f5300e6017c7d58fc3007e0574a2f87a90082036202ec21b010a3b647c0803b230e3eec2b78fbf042601fca7e8e4702d21114213805d06fe3d4c1dc8fc303ca31fa042c03b1f7615bc7df807f02f251c428e856508ca21c4943403ba91600ec2b48183010a3e0466b8169296211341bf835f1ea5021601d81830ad2522c66b8223063500eea458ed91bba072c7d880851c8e00ec07080dd05ae3e8c1bb8f53022e3ee41e392bb0f521ecc07f829b03d60b6c7e180411e490376042948b0256335c4bd8fa3030a519c06e8223893a05b20e5c07f19ae2cc435782230da61abc095807f19ae072c49a842484470f7438486f505b60ba41c68dc282bb091c06c40f786fe0012042c07f19ae0e1c7d182a912f501fe25c84d709c63ec4115807f010a35e47dd83c900a2461c2b78fbf08ca111407b8ddd080e108497b8fab0f3a202c2d640f79f02391c01d8fbb07723f0cad481e5105d021603f8f810456391c26b8fbb09c63ec41e484b9230e15bc7df842702ba3b64070837f1ea60ee4ad484aa80ff0214094822b1c8e135c7dd84e31f620f2402891870ade035c7df807f02ba3f0c76c80e101ee00140f1879281ef04a406b807f1f86391c11180f71e0102166bc84d7230e04a41158e470076135c7dd84e31f620f2416b84451f460b6c6ee8f25010a521c1bb87a91ea6010402f8fc28457135c7dd8cd70456048c18d84a90459058e0b1822d8ade3efa115c4d71f76137c66b856f1f7e25ec25480dd1f45086e0c2842484270f242b582bc83eb11147e081c10ad63eea06cc2db1e4901ce0fa83e101b201ca105d2eb25ed081e36e81f9852a04b208cc887112a046487840c58caa073480480ed04de0ef4062806683ef1374369949e83e7123401b41f18d460d4c17e899683bf195c12b40ef8c560eb2074c0ef01d107661f883f30ef5075e3bf943c81370fbc04d41d58a9a119c01241d387ea0bda0e2ca3f14fe2864a6f8a2c837f41440df81c5120e549c2ae8a32838b241caf08a350e4e103c14f40878d4e1a7c2708086837f241c51f41b586760276298809c835f1c9c07e41a39546282c0d18a9d035e578c54f41af800e2a240da81af154e15340df81a3153a282c353896d0abe1b1c08384ea837f068c54e8a0b0a5a41c454f85310369068e0d78aa70a9e414455286c9154643c444887852666068a0dad0511549041623e8104835f241c50541a3800e2a22082c6af01ba04120cfc4610b39056e214815a833b15240838672832b019c0cf41938a9a03420c6c65b05410626103951c82a3082c2008150830f54bcb1c92b081ef077c63f40eb81d603dc0b4409b8c5e191c8e7854d08ce026a045d32f0e0a022a04dc09b104a0bb441d882107ae13e428b957d21e620b20c0c4572c4a2e7a0bfca15145251d451d417d85121af4a7e94cf065d05ee36f82ee82ef2f245e6854b176905be35086c106a60cd414082fd11f64f040b787fd10e6068c1c08b530baa09da076c1232a89011e316804701da218c2b8957081db0cdc076416f85020d4c19a9593135905862a791272546441a0adc64f2c910346140833501a104e60e68082802b005409c4115802a0452055c015015500f600a803c82a7005414c414f802a108a0a6c01504b1045e00a823481e700542ed40e7802a154a06dc015099d035600a84308057005401540d3802a0c9a066c01505a502d600a82c2814f005461640a5802a25c204cc0150595023600a8966810300540c6407f802a246a035c015192501a600a838880cf005463e4065802a321a030c0151391017e00a8c6a80b300546174057802a30aa02ac0151841012600a885a806f005401b4033802a0202014c6a7232a12e4298833b0e5e21fc870805302662924353853106761cbc43f8bd5110a20c480c8a4b21c2213430380550bfe17dc443883f053611cc38b8727005201243ad928514620a043ea8a472012443c99781cd07760844382803280ab195cb0f834f06524f7c5184053a822145c1f7802e809300a43ad855d0a6201240108887107e18b402980572ae2195c01480490aba1d6c029846700aa095c0174055802a14c4010887f21c2015202bc0150a62008443f90e1141e0156a0881330835014e2ae85310092008443f90e1110a1a9c38d826900a6282c5078281053e11cc42687d5141a0fb42ff8a130b3a118421f8a2708a9014e024855d04d214c4010887f17aa51d4298802110fe4384443883f0fbe18b44578a3304e601b4ab8829f109a50442df84691462181c0478053226e55ca029c5bf0c9217042e984eb286254bc0dc824a809328b40bb816080531b6432b8881221649a443887652b1e00342a4834f24a209a4014804902ee28b2024c0491432282c507862d0a621a9c23989fd0c0e132a024c649009228fc139853122aa0be4262404990d61fd43fb86090fbe20ec44583e514b6546c8d184b5000a293496e934b01aa11b41f4402994ce28d450882971445009632382b68047153c3a28ae30a810076315963c802b414400a80290e8a1dd44f9808d11d2243c1b1865b01990056011801d004a005480d8914802b1a9c00a86d3030200940248029003a1d1402c805500a6015c221805f069e3004892819309da) (ReplayFast.packedGroup 6 0xec27e8221174e00141b991db01c203ec2df94f717823d1c5e387d508ea075a07dc6d322b103ce079837f0cc5023611e8bcd2666221c41f80030c0217e40fe833b034202340d08bcd1692000c0ff80f31581023e11e8bcd266622143f28887107e2d2400181ff158218042fc81fd05020cec35382af0342023c079c5bf265e0b142818bc6811f08f4046c4550cc609c484a846716f9002e11e8bcd2666221c41f8b49000607fc56086010bf207f4005801f978e5584534400b847a2d2414080030bf21a9c19d800b23b604cc5e69333110a1f940ff8ac1040218044dd801f05f20aac15681a101f643dca7d845508c20234ab281e8811b0e6437d816b015a03ca00fc6d3117258d2005c23d179a4ccc44287e5110e20fc42a88511692000c0ff8ac10402080c30085f903fa0a0419d86a7136e26ec165834f221e1b4c5e3801f174e1f54365847108ee11d4357877b0f9a002c1cc84b1095a03ec1c982af055a328c17d81a680171abcb1a870b05f216fc00582aa803f2d2400181ff1582589453440038006221c11e93331799000e5a48281047a0cec35382cb011a06845e6862d2666000c442887f0fca2f54157947501c22b045348457178e3d3c047801e811b2d24140823d06761a9c17b83290fe61824445872d22be1cbc31a8bc10a5a2df43f2808c85ef2d241a7835114d22b045e68457178e215432282052c4a53845d381b917ba16fc2e0858d17810bd62af811a85d70744b13424980d603f20f9c733066a0dba02cc6d300b105c61248170802b1c8c0f9801481bf414406f40f7a0a203da06ed05101b9071682881c48277414409d40e9a0a203a207ed05101f90b9e828844a85c341441704269a0a209a20ccd051033103e682880f885c741441f1422fa0a208ba16fd0512bf90b7682895e885b741443b342d9a0a2546a16ad05123190b4e828917a859f41448ba42cba0a245e2163d05111cd0b0e82888e28583414448442bda0a22f9a15dd05112190ade8288abe856b414454b42b3a0a22862154d05116c10a9e8288ae8854b41445e742a3a0a2299a150d05117490a668288b22852f4144543428fa0a228fa146d05114f109de8288ad484df41445fd426da0a229fa135d05116c5099e8288bf284cb41445d9425da0a22f7a12cd05115a1094e8288b9a848f41445fc4243a0a22d7211ed05117a508e68288bca846b41445954231a0a228b2116d051161508ae8288b1c844741445c9421ba0a22ab2109d051149908468288b7a841b414457c41f7a0a22cda0fad051177d07c68288a7083df414456241eba0a22e120f3d051162907968288b4e83c7078c89541c78e4608140e381ab04cd076eaf088b882fb052c0be41d1860a2d4208ac38f091a04520e5c2932a9905260a4903a8393021407f418f8bf62ce20c3c1ef262d01668ac916300b104fe32b813e830b1184315811080834aec02087a88307050c05a41018afa2e6204fc09f0201034e29b80d2816b14ec1418295052602d206cc6c701b105f6033828280f718bc03d416fac4a1392005c00b0b4d05a60b785cf03e103fe1a983550345033e1c98461274a4eac333402584e20092043c6d3019d00f68288a8302d22a140be8087053a296401e854901fd00f60b48a8520a22a0c0be862d0e5621fc80a8887107e0a7452c8647220e5934b1f8a77142e0d3c01e40ff8ea2121415c83ff00ee568c07f417d8a6214d45328a4b0bd2403c9c98549026602bc51e4169800e41443bc9345150618b403b86570aae2994298887124d2285c0218a3c82c70d1c01d415d868600ea0acd051150505560c385e6825f06fc0d140e780ca29b203ec6cf0b7501e62ef807d00f2195426c80e7076a072401b412b8346079c2754129833a298208bc2b902f90456202803681db53bc0a94085810a03b4804820d04220a54639407b87de14bc233956700f50436882836a820355a452040ff8676037207ccbdb17ca2e6a07bc0f9150d03763b7803a81b317041c140d78d9211cc8f5887f0e6217cc2fb91ce81ab159480040d387f2035428391ae813714bc04d40c5866e593a02fc0b700bd02161b180c480ff1a4408a40738d861322031c3590661017e2a180d280a30f640c7404d8a0a141c019403f8da245c201dc03b1d5a00fca598e46807f014403f8fbb0946127c7d58fbf0ae23ee401f83c504d900fe03f8fbb025e017c24f8fbf0ae23ee406b83e7006607442518fab007e014401d8ead009a1e4403187a90ff602142038072810b01fc7dd849f1f7e15c47dc805f03ea05546ee92bb1db101fe0b1805f80fe125c254805f000a0dfc7c08cd704720eca02fc07f093e461c7dd805100763ab402f80851db200ec756807f093e3eec2538fab079e013464187c10f86518440c84f90dc20bfc7c0810f021a43f2042c15900ff3efc0ed805109463eac7df85711f7235e420884451bba4bdc3ce880b00e716b4136405f898609b2028c05f1f8100ee028803b1f82335c2b685670ad63ee47df8fbb07ce04ac58f86af091e07dc17480731f0101460288fbb007615ac7e0405180fe136c7d8805109a2137425c803b1f82335c2b38fbf093e126c24e8e471f5616c409689d9102620443d887c70f06040448b81d126c60a6c2c193171e0101fe26d8fb100763f041e28fab0936159c7df40738256020407b405f8ace)))) (q (q (ReplayFast.packedGroup 6 0x91c45c803b06c609640688347053107ee1368223035e069cb4181fb0abe3f4a111c26d0446069c27e847d034e15840919514844707b412181af034e091c45c83531fa6157c13641fb83da090c0d3835306a2091cab6825883db09b410a81a6835f06bc0fd82df048d06be13695e3034f06bc0d3828b0471069e0d382650aa207b20d3c1ed052e08e41418243035e04cc1328353063a09fc1408299068e069c0d781330506090c1a98265052e08e418e82810532148c94195df11262244439874f21824f841f78223207e09720c4c34703110a5e0d7828b828609b2141c26d028206ba13ec39f00aa019c82b41af835e07b60fd8246835f09b40d789db047106be3a2909904860994364854f035e1d3444988310e9e22e40f6822304fa0d8c66e824484fb09942a7825901a20a641448347207e069c12ec25d04ca148c96386a1224e0eac2df91b505cd095e10490b8835f1d141a981ae842f0a2436983a9060a11c422382f283f7241c13641df8e8a002c05c41cd852205d20b1c00b02c506be0d79285048506fe005928c83630834297822c8023004454041af848e0d5412c419d800e07ea06fc0df066a039205cc00d052d004e2e0828c801b003416c819d107e09b415986492bea084c0d881af10aa1f7c390865707ea077c09f828f002612d40dc80b92a220a3403a85bf0cce118422c8283075612fc09b40758c721ab4a5385b30b32085c1918269074201d40a641b1801a0b640ce883f0fbe09b4159864903e218ac4dc8663051a16fca9781b900260a3cafa81df042506be00682d9033a20fc13682b30c9205640d793bd03e106be0069683033a1f7c13682b3035e16fc0cc952f0ca206e40099269051d06be0068159033a20fc159826d2a2618bc1098657001a0acc1368257207e0a3caba8230833b1fd400682b304da29f40ce828e835b0414b41419d800e0226a3a8230801b549c2ae800c810720bc25582fb05590036438968314fa0a3c13680390426119ca93854906ca18bc16182c7026e00342ab82a3045e11cc1f791a3205a20e487086af103e2104209857507260f3c044828d01160734a7e8083096502268d18839107e1c7431785790c8a2fb404481e32be9052689b81f0828b21c40e687db011504ae005854d01e60254448904882331d140ce88470e8a027c0488a3505422842048c00b01e6024207ac653045502764458899205d01ae41e888b013900de09980b4803f04cc29691d88017002c03581190676007c01b809905c500de19d811900d603d400582b1003e04ac03b8aef15f61a7c360854d203a42da00fc11901320ac4005806b06760bdc07a833b00ee1a7c8cc887f202a01ac08c8333006e007c360959d194a2a3201bc0f5067601dc34f919910fe405408c8333037e40e41a784f1145d002e08c8333035e05141048849035a0a2c0a480370362095c30c90e523f2002c320827d073e4f8a0d7c153023103d60d7811902a606bc035811906760ccc165813302820b14104848105ee0bfc2a680f513ee2bd217fc33b00d606bc08c82cb0282288a17bc53505c50b2e80d8118858b06bc158833b145d035633980d4856329f408c42838aba116a0dfc119066643520d7c2b1023104ae04c811880d70464199806a82330ccc08c812b0313043c29d86bd08fe275c9cf828902160ae4141850882570cdc08c812b000e2d12095c1af0232019400383370312150c0728b4d0a9a27dc352909f06aa4f6c883812a83130cdc0d781190312001c03288b9169a14c43528d1927b60c0459f41af83120cdc08c800716bd067e318827329ce128427541178e46042c08b4189920e067c2054171816e06242a1810f02e201520d3c3052485067e003811986760cdc0d783d30c5a046407283ef0a66067c0d1864904e61e243328a0510ca218c337866b034e1a9434f88532182207431d80770a324b5498e83931006163c2df84eb0b4a508c3d18916833f0cdc19d81af0232039429983ef07a606fc0748647239e2b74b128a1c823304641628aea823304643a28337067606bc45c8531048a150c68c4119866e068c1e9862d067606bc298854d023220fc1fa819f2ae10b1619b833b120e2872157c00702a50aae2a880d685430cdc32781d7111e21fc335872e84b718f48cd42218fba224419c92c1222240ba0fbc54d0a9e0a820f4c557095e14aa0ebc1ff06ae193c88b41cf89ea00f40e7406b8a7601aa0d7c1af15bd069e35386a515c105ae2e0833f215a18ca07dc34701b903ce86087850139039659980fb1462060c59780e505ea00ba072c0e516721b240fb800715b61a9c323862d0aa203ca07dc1f701ca2ce459a86c10d3e05ac07d8b2e82d707dc59a869f01ca2ce451895e3005e5724296829c81f71534298896c81e732ac9ec40e5920e28c2047c1db0e1502368f183a300c1000e0018b0d05d608f400f8b49066e000c0b18b0c803f000c04c8b0c8017095c12d90e68007002c11e829b0006054c19d80f9003e1abc1a19099034a19cc2b280e51f79007e00181270017000c1a1823d06760372001c23d0d4e2d2400181fd0bf218040ff8ac1179a4ccc4438885107e20c40058bd105fa53cc00f400b847a2f3499988850fca221c41f88511692000c0ff8ac10402080c30085f905020cec35389b713760b2c005808f011a0aac17c80f31172) (ReplayFast.packedGroup 6 0xa3c4489031112620c405c801302b20a041b082b3099a4cba022c01302b202e414680110332001c11886a302c10106019804100220a4444988310172004c0ac86c103322d4c118896b067a03ba020c725008202944e040418066224c41881370026056480c8230806702e400981590d8201041478033220e1d24146864f041e0aca020c0330172004cb298158806704dc2a780b8802b1524a5280f6802700cc39180b9001a004c008864700fe04dc24284fd11721abc04340138022011417c8041061a005403480b906a600cc39186d30c8e071403f8137090a13f4009808f04c227a417485bf052a0b4484181c70caa0a32009c04505f201a4020830d038a00cc0ed80b906a61ab437f81f11faa4cbc0094045802202e4323807f026e01148b9407f80d208c405c804100661b2401b897480d31b4c08f8032802b010418680330e461b4c006806904620c1414482ef022e493c179848b20d6072c0308015022a0dac131825f015a028a034c041061a0a6c134803b008b003445c4041851e1b4c0e680338022010409380b906a600cc10982a30dc2026a019c033056605743208041017201fc14787250412417c146804500d207c203fc3f505b20acc320800d01720c341b58089051a194c86582d3117201fc068800519ba08c40cd905e811302e402290cd03e22244818903f011100ce0208847051a00cc2df85c1029100ce12286930c82074c1478041108e0a3411f815d02a202e443c92a70372063408e816d03e20e940d4803282db02e48668895107e191c38c82c70586036400e95b704ea0f1c10081bb0f2a1e0a0aec0b9069e0d4c939828e824f049c1474151817219040a8835306aa0a3c0e982b282a3003445c80b905a6190430386470082437c448903102a2211c12281d30d260a3c1948231060a0d1c33c837882a302e432382d3001a437c44a883f117217dc02082b3102e544a020c2a3017204dc0a8815d0c0e17dc2ff83ef22ae215c10988950fbe004400682a3026e11cc05c86c901ee47ac43082c30aca22e468f824505660b641aa95132ae2411412683d5008105760a88137054602e45a5801082a308bc0a8828f03a2054a0a8c2a3026e11cc05c86c9001a03dc1a9874d112605440e8823082a302e409b86c90e320a0447680a903e103be07781f0828b0ccc29d824882771a7c09d414188c60e54209413b8d4e01da09ac6570e421904092813102a209f206cc62b01b1040e31781d481db002c86740e786ca0512069c2f7036102be34f813a8123002c64a40858e4204fa031c0d323b9008e34282e48023018c00885d1015e018c0088023034e0214592854d01ce224484f878516aa088a042c1a70046018c00880910a4602bc2988123042a1a7cb1384b901da2d7c19c82812456221443f87e517aa454c0d782fd0342021415685fd167654e47518be1284a46ec2c640ed834e008c29885230d3e1b042a6902101ce22443c281b481cf008c0d385310a9a08542789107039217f206bc00b01b902be031847d05360244b1380110972048c201817a8123018c17a801180c6008c28580910a92004439081ad299102460d380230a62018c23e81fb00d61824057834f01222a041ae81b306ca05fa057c1a7004603cc4488023034e53245408095220e593451d8a75041e2852031c023034e02bc52b80d715024f6c35386a500c5035e0578a5701ae28ec0d380230a62152c239872103be0a7c03580f314921824414884310ea02a453686a516aa132c43f90e10a2a039c07686770126091450a40ed804604d409981a708e629240548a6d0c6215dc2a188d711b610dc4e28a2904fe0a140878305059207640b681a1017e201c77685ad042d039e0d38a49015229b43528a57004614c42a588d711b6148c0e786c50205035e0578a57034e008c298854b14fa035c54040af920e008c2858177034e14c40578bb5012a024459f83550282139a057c023034e02bc062c00b053d02be011850b02ee069c29880af0d4a031406bc00b01ad03165ca80a917c102be01181a70a6259dc5ca800b0152150c39796af10fe4384a0880af01da2d7a057c1a7004659dc005872f110a22e4239871703da0d8c22b8fd10bfa0c3c3ea406381ce28a2011c0230a72008c0d386df001602bc5a28a6300c62f341b3895d0ac20b6a057c1a70016049cb41815c80c7090c43f81d72c4a2aea011c2391742069c0058243110a21fc3a78831202a05e458390190a461abc0578b45034a11c453e8bcd02ee1b24011959d00c62aea057c239018a04cc0578907048d05e611c81a700160314099824310fe2f545d081790a465a0c12b8b452a8602bc4388aba84af069c0058243110a20c434f961518e905e611c830502f2484c5a241798472069c00580c50266090c43f8bd52a862aec05782472ab205e405040af834e2f340bb80ae818b08e406282478472298a062c907034e002c5e68177048621fc80a8bd5018a298c12b8b448487069c8af918b177602a45bb42398472276c52b423993b65784ad88a81034e002c15f8a3b113a28a421d8a75192a039a111caf501522c420d7c8b9034e002c01d809515a651d40d741fb8016069a0f6c1a7001600ec5698043035f0d1c59241ad835a22020d3c26d120e22e40f68243035e0cd414c81a7097214fa0d7c1fb06ce07ec0f68243035e)) (q (ReplayFast.packedGroup 6 0x21c40d1864904e657d400280e5043204fa00ac52d00260034520853b146a04640954013803e22e400f8013001a002c3908015118a23240089683008e28441b28659048a08bc5228c5f110e21fc40f883f002e006c52f816b14c2039c09c401b88ce003431688c9118a1c5c7a389b114c20fb43228f4f067e105cafa82030b96078a00bc7210cb2091452282050db2006c1498295002e297c02b89b0802f1c8436c801b2a4e19641b2800d02d629842bd808b002e008a00dc00d0e720c0c52f932f02d6298200ac01f0db2005400d80370a92003429887210016157401484710cde11cc3978a0f10fe0914870805302660f0401e83fd00ce04b43579682807b00340148473002a1574390801f003600dc5078245005e18d42988549001619bc397887f21c2014c2888887103e22f44608a2108f619ec03587e900220c7cb41846714a61b844138141010500a600a855d003e006c01b8549001a14c4390800b00225a0c62f888510fe43848ce851307da00a41228a09141e0a043538721048a003438b87d51426150c357813480530034abd8029005d00de00685310079006e00f80150eb60d1c0d9810b28ce4e64b414015803e1b64a938015006e06cc00d8471068e0034005806b0c1214c4390865728ee0d3c40d887f21c24674506864102e1006e006800b068e0d447d08759003500de0068531006e00f61a8899f1156229c01e4037aa4e2824006853100160054140806b0c1248ac43f90e12462221c40f86a72a4e228c44f80f310c61b64a3b834f065207f43008607010a01245064015aa4e003429886d9001651dc1a78037007e227c4518a090d4e0a043ee922b23b2218c443887f0a1e207c5ea8329002207f43008085002a283201fc6570036003201bc6d90cae549c0068289006e006e00d8010806f152c39081dd141d007e00f800d001600ec1a38871006e22ac4538a09007b0044023800c806f004c00f8871001a002c01d8347006e57041a7803d0e2e1a9c140803f141e11cc0089689110a21fc3ea90e117aa030418a916903fa0214506403f801a14c44cf403d801a288c50894e30c5a004201bc881003f004c006801f006e00fc534853101aa004c00f803f145e29a401e8041050200340058531245621fc5ea809314364384443883f103e1a9c47588ef0e2e48c41228847149e29ec31a83ef228e0114b388049802a0042022c3111e9e0042020c00d001600dc01d85490022003c10f403f801a002c1a9809514461a9c140822127ce1b1c094403d806e003400f80131a3208bc29880b70df2000c51183a706a6088452f8091025100de006800b0076057c0b38165006e314463c803d183500de006800b007605940b3801302be00dc33985651dca3644731803d81c24c04a114037801a002c00f852d0026150c01f8a2f149e00f491586350a5222140218831006e286a01fc00d06a602545118a450d4e08848688128807b1a14006800b0076007c2a181650a5a28bc527922b0c6a22140218831143600dc01f88a928c60c24168818d014d00de0068a2f0d4e2a14a86801129e6211c53d401f82c6003200cc00b06a60d02009c30d001a002c00c86a705020044316933310fe2f54a3a801f0026027c50d91db068200da009c723048a00340058011003e22e401d820500321c8c18683ff0cb60c7c0d58323000a53ec01e801320124de41dd810d089e018406480488027003431686a700b6004c12d965b149d00f60069333110e20fc31686a70b7e197c9978013003a596c5394013850200343538a7b113a0d4c0098a54803f1b642c286d900320034008933310fe2f54a3a88850fca1054443883f103e18b414086a70016228c00f91db065204cc3008607002a403c50640158c5a14d423395f504b6104c00a8416803f0d3cacf4019802200640068535000e02ac50f4019801a002c62f8887107e1f7c31680192ae2012c2308467241222da00cc00d0016317c43f8bd5003e0064338869f062e00de01b803c803f0034005834f06a6007c39182b9068e00ec0858040803300340058c5f10fe2f5400c8133062e19dcaca8007003d01062169682803f28245678a2e8033003400c829d000e2824517836503d10066006800b00320ae41a38a0f0076045c17580a12d0500668208a20802b0f4402e4013a082007c821400d8172004c0ac86c1002a00340ae909a801b004c00c85bf001a49740cc4019803208c4019c0070021006605c88931062004c21c8158802b003405c864f0c960acc423828c801b02e400686470021003609b8033042602e400981590d82003400c8133002a1d2444890c1004e468c1514033803204cc09b80b900260564360800d006607c400a8749112620c445f80108067101c00c8133026e02e400981590d8200340318015074e0a8c3a48565112613d43a7843d21f2038c08987bd0eee1f1c2d68fe2803304dc0098159001a00cc44a889311221f7c41f90c10082011415180f7281e4f8423c852d0c0e17dc2ff860307de0fcc10980190d4207c42808010803302e438c801302b21b0414782a308e620c43a782c7058621bc14382850efa1dfc00c87a90f82202403485a10dba01fc2df932f012e0acc17081b90176093a03fc6e5022613da034c0b900260564146816100260662022c137008a01a421d823080d304dc0198041008a) (q (ReplayFast.packedGroup 6 0xd8c006401b84f209ec0264019800e03a200ac0150032004c1294019801a0074009801500320c3400d8251155e007c07c899f0045007e00681830031006e006801f0026005400c818316fa03e4239801b10fe438442685f70c06115c5c786cb086e008e0e88afa803f00bc00682f50031006e0098015001648ac8af801f15f500660068013002a2e64005801906a2006c017815701f62bea00dc0150026006400d95e316f9006e009800b01ba00541a88531133e006a00cc013002a0064557401f80ca2e1a00cc013002a589400c8b7d0286007c2968526803f004c00a8b99005e002c06e81bf110a20c480c801b868e2bea00cc013002a2e64b12802f09ea1a7c4bf8983001614c42a580f308ae210c43a8b8f00e615d200ac00901ca0d4c019801b01ca008c110801f002a00640178027012a2bba013c6ad090a1c8c4f484fd0a76023405a401f8046006401780e5004e0ae400d800b013a1824b2788910f0a457c00f881a804f006c072822115e2002c04e915f0c12594443f40158036039401182210052009c579801501222bc200ac02701ca006401786df0036008c1108077250622443c286b901be01dc360801b027600549f382e304fe0982013c2890d7a006c0728023044200640178745004e0c0408781012c4e4a0c66e8c51005a22443c292e918ca048416b946d2486486c199852d251900b609181bc8053006401780290abe0032014c019020e00ba013c3012c4e347a011c0270a92006401780e500361d142a6800d020e008c86688910fba578c577834701ad009e2a48019005e046c0064023abc62dd200cc54f00460744011801b01ca0884013867101e200a417b801915dd00a6072872307fe02d418f813302b62a2a013c01b01ca088436480230da64f6c577817504fe03f49f340238036039411086c90e9a224c418802300ee04ec89393db0b7e2bbc01381470296031c57985c90021008e3a2801b01ca1b243a688931062043c080869f18ea0be41a383be803f14c45b9401b80121d1400888b9003e086c1398005266a4d5c00d820d01ca037c06880170a9e1934007802e803f1d1445c801b047e003483d836301ca037c1a98017040a032c1a48ddf044e082c6be401da132039200dc01b09721d140e89627053614fc006401b831208440e8809901ca0a2401783470a9a16541a99283112620c4032924303d60be43508c748033002c1554017917200ea00ac13b0e5d002610490d7001900062a18023003a005413880010666054c00c862b001216fc17882a7046a0d4c38a838310ca19ac40785868013005400e801b002e002413c827b009a007a004c0150036005c3578543016e1904943802d0052002404091f3085e0fec67783f7032900b600a8543016e190406d95208053005c00e801b003f1abc45c870a803b000400a82190109005600a801b00020ccc00c862b002e02a42a180b70c82007410280710caa08dc0db9317034202fc01a802d006211742db80790b7e007c1c9839b0b16203c43280290e4233bc4668234805314a40e1401f8a86049200ec015003600041998017003202a42a18641003a02fc10e812503421abc1c9839b056a09cc0028009003e00a42df950f00fa185c2948050805318ac2c593ab2a25007e98b949109f500763578543016e147c61d85d701620e7c311814d00aa081a00ac01b002e1abc2a180b7002a147c61d85d701620e7c311814d00aa07e200ac543002a0492004c009117100561c980010152068419980190c56150c05b8641073608ac00a86450b16203c432801d0cc1006e36980168003005c3698153002e006400d86af003e00a4138862b015202dc000806f030e05d401b40018c8200e423f92030bd2053c000403982a6005c35780190c56006c00f8271005200de45c803b0e1603a42df800b0c8e1c54153822d10c24054419402984e218ac28384fd0a0a22e4066803b028a03a40f9800b01fe58fc15382b501b222540ff80f5032e08aa00fc543016e017c08481728037150c02780bd0d9a1c8435780b701d6053404240198152079c0a98ae100322c1404a800d120e2c5a00cc01708fe480cadc817c802f02a40a9801715c2079c03b8019162e5a0c4938923008e21c45474017815201dc057854302a6173c315801f002e006c0d08589101e219401480772d0600ec07480ff133500a60a980b70c824934b41827100761c54074401f8c5601dc2e780a9015e150c0a99683003e472c011c3930249007e199862b0b9e212c407901510ca221439682a72a260b7443881e10469006e03b80a9015e150c05b8641002e006c00ec4612a41006e03b85cf0c5606842c4880f10ca0b341ce801d0cce190c324827102aa5634a978a90802f173c05b82332b02240413880ce802b08ac2e081e68027241c006c011002629f445c800d001600ec1a18013801a18b40198013001628743538017148222e432389a3007628cc00a800f003628f41db836c8037003400588a90b7e11542308254802f004c00b812f01ca00e40d14017802600340198a1d2666221c41f864904e657d4072862d07ea195cab8806d07aa16fc00b96830d9a1c8443f90e10fbe22bc459808503fa01d451b89b90ba6067c27595d5069e54bc519959f037228d412585310b56504200bc721001a00cc0098a1d2666221c41f800b0076) (ReplayFast.packedGroup 5 0x440068907000e000c0048001046a22c40029099003100161fa854301520abc8f982bd030a09aa000c9071172000c00489db000e003c00283f50a8602a400082af23e61184236800b003a0aec16082b703de1534315816905da09dc2df80588017002c31581f503260792005c27308c2004c08882a927360792002c0150c5e276c004800f120e22e40018467000a0adc2a6807b01360bb41c986e10d8216fc500800b0205001600a84670c5e09ccab8800510c24cd480a93572c7e1ee47e58d070a9215340fb8105054900264ed800320f608140048019002a18bc23384572c4a0d8c16781f7004a0d22004c0cb120e0022009c00501b60162005c27305aa22c49b981ee801322e400d4003920e276c00580090006191c00b80130cd61a9c003834300022b7c069888e8027241c005801713b60024001862d2d1221fc80a801f001e427424c80ed06861b242a48013020e13942048ab0803f276c48380090006002cb44887f202a007c1a9845720f605bc824401f80165a2443f90150c5a427407686c90301004e55c824109d5003e84c80fe8013002c31680130a621cc4443883f001e007432482732bea0022007d07b001618b42988731110e20fc102800f0c8e5584095400f920e22e40058017047e18b4298873110fe40548708887103e004c4ed80cb003600540c78be925aa2d04601800f0abe37bc2b58df4803b42640d1401b847e006a009c0070025006e05b82250489004e483800b002e004c091800f0abe4bfa009c00b0c5a14c404a8907002e004c00d8043156e0314004c0090029006e005862d0e62221c3ef893900962a62009c62d0a621cc443f90e101960d8c22b95e704e208a411380130bfe19144268bae802718b43988887107e57d40c5801508c2114c4f340098012001c000800b0036068c009806c803700343168531000e000402180950042002c44388510d4e150c05481250026241c1c98587158d004e2a18641016e101c2988c5f110e18b438d8013001a0fd4a90890711720f0c68a8d190322110411d8445035604c4191802b03fa4004002813d0cba5a0477140138026005a00cc0130032006c4df801d13b6003200ec01508ce18bc11e88a1234609bc41c86af0da620fc00688b92ae21c2c45885bf08ae2fb4133401b80260054317846704d600340038235022258944584019803613f4009801b001e006406e401b802a119c009801b04de1ddc5c48007046a067417e8f948037004c45c80130036006400b401b80260054233826b0c5e0d1c11a81111162006c18483070a0a013406680b3018608140e0865b2a6a063200dc01b0b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34399 : (runProg 6 (evenMask 217) (s34399,get4 s34399 0) p34399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h78 h86 h91 h96 h103 h106 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7850 u64 64),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),Z4727,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5962,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),Z7047,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3874,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R (R Z5053 u15 15) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6362,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2932 121),Z7219,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),Z4233,(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨(R (R Z1418 u12 12) u27 27),Z5387,(R (R Z1418 u12 12) u27 27),(R (R Z1418 u12 12) u27 27)⟩,⟨Z2276,Z6666,Z2276,Z2276⟩,⟨Z3094,(R Z7530 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z748,Z4510,Z748,Z748⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5694 u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6859,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,(R Z7696 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1113 86),(R Z4943 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨(R u117 Z2749 117),Z7108,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4054 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1296,Z5230,Z1296,Z1296⟩,⟨(R u106 Z2176 106),Z6450,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),Z7246,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4284,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1476,(R Z5412 u120 120),Z1476,Z1476⟩,⟨Z2336,(R Z6710 u64 64),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7591,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4620,Z864,Z864⟩,⟨Z1744,(R Z5792 u120 120),Z1744,Z1744⟩,⟨Z2613,Z6899,Z2613,Z2613⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3758,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1131,(R Z4978 u15 15),Z1131,Z1131⟩,⟨(R u103 Z2010 103),Z6138,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7131,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4087 u15 15),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1334,Z5291,Z1334,Z1334⟩,⟨Z2196,Z6518,Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R Z7282 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4388,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1533,Z5558,Z1533,Z1533⟩,⟨(R u106 Z2391 106),Z6752,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3208,(R Z7642 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z948 91),Z4674,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,Z5827,Z1815,Z1815⟩,⟨Z2667,Z6971,Z2667,Z2667⟩,⟨Z3427,(R Z7767 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1167,(R Z5031 u15 15),Z1167,Z1167⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z7169 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4112 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),Z5334,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2230,Z6606,Z2230,Z2230⟩,⟨Z3052,(R Z7387 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z695 78),Z4480,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1594,Z5584,Z1594,Z1594⟩,⟨Z2446,Z6821,Z2446,Z2446⟩,⟨Z3257,Z7665,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z987 4),Z4701,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5859 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z7010,Z2701,Z2701⟩,⟨Z3550,(R Z7814 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4921 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z7066,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3878,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5194,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),Z6386,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z7226 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4245,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1430 91),Z5394,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2293 u112 112),Z6674,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3098,Z7555,Z3098,Z3098⟩⟩,⟨⟨(R Z752 u80 80),Z4592,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5698 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z6873 u64 64),Z2582,Z2582⟩,⟨Z3339,Z7708,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1117 86),(R (R Z4948 u15 15) u120 120),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨Z2753,Z7114,Z2753,Z2753⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z4058 u15 15),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1305,Z5249,Z1305,Z1305⟩,⟨(R u106 Z2181 106),Z6469,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),Z7253,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4293,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5416,Z1495,Z1495⟩,⟨Z2346,Z6720,Z2346,Z2346⟩,⟨Z3175,Z7619,Z3175,Z3175⟩⟩,⟨⟨Z888,Z4630,Z888,Z888⟩,⟨Z1761,Z5806,Z1761,Z1761⟩,⟨Z2645,Z6905,Z2645,Z2645⟩,⟨Z3385,Z7746,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1151,(R (R Z4998 u15 15) u120 120),Z1151,Z1151⟩,⟨(R u103 Z2014 103),Z6154,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2810 53),(R Z7144 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4091 u15 15),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1338,(R Z5303 u120 120),Z1338,Z1338⟩,⟨Z2210,Z6534,Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R Z7291 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4404,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 Z1544 86),Z5565,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨(R Z3232 u64 64),Z7646,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z956,Z4683,Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5832 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,Z6978,Z2671,Z2671⟩,⟨Z3445,Z7778,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R Z5035 u15 15),Z1178,Z1178⟩,⟨(R u48 Z2047 48),Z6262,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2885 u64 64),Z7177,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1386 91),Z5338,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2237,Z6622,Z2237,Z2237⟩,⟨(R Z3075 u64 64),Z7495,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4492,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1599,Z5675,Z1599,Z1599⟩,⟨(R u48 Z2459 48),Z6827,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3261,Z7674,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1002 68),Z4706,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5863 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u120 120),Z7023,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3570,(R Z7822 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1065 117),(R Z4929 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,Z6010,Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z7085,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5203,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2164 106),Z6402,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),Z7232,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1461,(R Z5404 u120 120),Z1461,Z1461⟩,⟨Z2313,Z6690,Z2313,Z2313⟩,⟨Z3102,Z7567,Z3102,Z3102⟩⟩,⟨⟨(R Z756 u80 80),Z4604,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1706,(R Z5702 u120 120),Z1706,Z1706⟩,⟨Z2599,(R Z6882 u64 64),Z2599,Z2599⟩,⟨Z3353,Z7720,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1122 86),(R Z4967 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1973,Z6090,Z1973,Z1973⟩,⟨(R u53 Z2758 53),Z7119,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4066 u15 15),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1314,Z5277,Z1314,Z1314⟩,⟨(R u106 Z2185 106),(R Z6489 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2976 121),(R Z7264 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4302,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨(R u48 Z2351 48),Z6736,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3182 u64 64),(R Z7629 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4638,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,(R Z5811 u120 120),Z1789,Z1789⟩,⟨Z2658,Z6913,Z2658,Z2658⟩,⟨Z3413,(R Z7753 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,(R Z5021 u15 15),Z1156,Z1156⟩,⟨(R u103 Z2022 103),(R Z6168 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2843 117),(R Z7151 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4101 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1369 91),(R Z5308 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z7335,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z639,Z4412,Z639,Z639⟩,⟨(R u32 Z1555 32),Z5576,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z6795,Z2413,Z2413⟩,⟨Z3237,Z7650,Z3237,Z3237⟩⟩,⟨⟨Z970,Z4690,Z970,Z970⟩,⟨(R u4 Z1834 4),Z5836,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z6984,Z2678,Z2678⟩,⟨Z3493,(R Z7793 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R Z5045 u15 15),Z1182,Z1182⟩,⟨Z2083,Z6278,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z7204,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4120 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),Z5357,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2241,Z6634,Z2241,Z2241⟩,⟨Z3086,(R Z7511 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z703 78),(R Z4498 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z5679,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u48 (R u16 Z2469 16) 48),Z6835,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7681 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4714 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),Z5867,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2718 u120 120),Z7031,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3591,(R Z7836 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1104 86),(R Z4935 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1949,(R Z6026 u64 64),Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z7093,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),Z5207,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z6426,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2944 121),Z7238,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4268,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1471,(R Z5408 u120 120),Z1471,Z1471⟩,⟨Z2320,(R Z6700 u64 64),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7582,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4612,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5706,Z1735,Z1735⟩,⟨Z2607,Z6889,Z2607,Z2607⟩,⟨Z3372,Z7728,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1126 86),(R Z4974 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2004 103),Z6114,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2785 117),Z7126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R Z4074 u15 15),Z281,Z281⟩,⟨Z1325,Z5287,Z1325,Z1325⟩,⟨Z2189,Z6498,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7271 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4309,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1507,Z5531,Z1507,Z1507⟩,⟨(R u106 Z2380 106),Z6744,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,Z7637,Z3200,Z3200⟩⟩,⟨⟨Z917,Z4646,Z917,Z917⟩,⟨(R u103 Z1802 103),Z5816,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2662,Z6947,Z2662,Z2662⟩,⟨Z3420,(R Z7758 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z5026 u15 15),Z1163,Z1163⟩,⟨(R u103 Z2026 103),Z6210,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2847 117),Z7159,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4106 u15 15) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1374 91),Z5312,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2223,Z6570,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7361 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4420,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u91 Z1590 91),Z5580,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u103 Z2442 103),Z6812,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3246,Z7660,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z980 4),(R Z4694 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z5855,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,(R Z6991 u64 64),Z2684,Z2684⟩,⟨Z3501,(R Z7802 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1209 86),(R Z5049 u15 15),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2100 57),(R Z6292 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z7209,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,Z4208,Z436,Z436⟩,⟨Z1394,Z5361,Z1394,Z1394⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6650 u64 64),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3090,Z7523,Z3090,Z3090⟩⟩,⟨⟨Z744,Z4505,Z744,Z744⟩,⟨(R u32 Z1617 32),Z5684,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7686 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4719 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R Z5871 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z7039,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,(R Z7842 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7851 u64 64),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),Z4728,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),(R Z7052 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R u57 Z1245 57),(R Z5054 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6370,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2933 121),Z7220,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4238 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1423 91),Z5389,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2278,(R Z6669 u64 64),Z2278,Z2278⟩,⟨Z3095,Z7540,Z3095,Z3095⟩⟩,⟨⟨Z749,Z4511,Z749,Z749⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨Z2560,(R Z6862 u64 64),Z2560,Z2560⟩,⟨Z3327,Z7699,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1114 86),(R Z4944 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u117 Z2750 117),Z7109,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,(R Z4055 u15 15),Z225,Z225⟩,⟨Z1299,(R Z5231 u120 120),Z1299,Z1299⟩,⟨(R u106 Z2177 106),Z6454,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),(R Z7247 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4289,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1479,(R Z5413 u120 120),Z1479,Z1479⟩,⟨Z2342,(R Z6712 u64 64),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7593,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z879,Z4626,Z879,Z879⟩,⟨(R u106 Z1746 106),Z5793,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,⟨Z3380,(R Z7740 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3759,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z4993 u15 15),Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z6142,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2806,Z7133,Z2806,Z2806⟩⟩,⟨⟨(R u103 Z317 103),(R Z4088 u15 15),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1335,Z5300,Z1335,Z1335⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z7286 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4392,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5561,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6753,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3209,Z7643,Z3209,Z3209⟩⟩,⟨⟨Z950,Z4676,Z950,Z950⟩,⟨Z1818,(R Z5828 u120 120),Z1818,Z1818⟩,⟨Z2668,Z6972,Z2668,Z2668⟩,⟨Z3430,(R Z7768 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3827,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1172,(R (R Z5032 u15 15) u120 120),Z1172,Z1172⟩,⟨(R u48 Z2041 48),(R Z6230 u64 64),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2881 u64 64),(R Z7171 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4113 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1379 91),Z5335,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2233,Z6610,Z2233,Z2233⟩,⟨Z3072,(R Z7394 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z696 78),Z4482,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1596 91),Z5586,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u103 Z2447 103),Z6823,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5860,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,Z7012,Z2706,Z2706⟩,⟨Z3563,(R Z7816 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4923 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1935,Z5998,Z1935,Z1935⟩,⟨(R u117 Z2737 117),(R Z7067 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3879,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1268 121),Z5196,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7227,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4246,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1446 u96 96),Z5395,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2295,Z6678,Z2295,Z2295⟩,⟨Z3099,(R Z7556 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z753 u80 80),Z4598,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1692 65),Z5699,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,(R Z6877 u64 64),Z2583,Z2583⟩,⟨Z3341,Z7710,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1118 86),(R Z4949 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u53 Z2754 53),Z7116,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R (R Z254 u8 8) u14 14) u22 22),(R Z4059 u15 15),(R (R (R Z254 u8 8) u14 14) u22 22),(R (R (R Z254 u8 8) u14 14) u22 22)⟩,⟨Z1310,Z5255,Z1310,Z1310⟩,⟨(R u106 Z2182 106),Z6470,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2973 121),Z7255,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4296,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2347,(R Z6730 u64 64),Z2347,Z2347⟩,⟨(R Z3179 u64 64),Z7621,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4632,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1765,(R Z5807 u120 120),Z1765,Z1765⟩,⟨Z2647,Z6906,Z2647,Z2647⟩,⟨Z3386,(R Z7747 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1152,(R Z4999 u15 15),Z1152,Z1152⟩,⟨(R u103 Z2016 103),Z6158,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2817 53),Z7146,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4092 u15 15),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1339,Z5305,Z1339,Z1339⟩,⟨Z2212,Z6538,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7292 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4406 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1545 78),Z5572,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2402 48),Z6762,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3233 u64 64),Z7647,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),Z4684,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),(R Z5833 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z6979,Z2672,Z2672⟩,⟨Z3446,(R Z7786 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R Z5042 u15 15),Z1179,Z1179⟩,⟨(R (R Z2053 u8 8) u39 39),Z6266,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z2914 57),Z7180,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4117 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1387 91),Z5339,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,(R Z6626 u64 64),Z2238,Z2238⟩,⟨(R Z3078 u64 64),Z7501,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4493,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1603 u96 96),(R Z5676 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6828 u64 64),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3263,Z7675,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z1004 68),Z4708,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5864 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2715 u120 120),Z7025,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3585,(R Z7826 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1067 117),(R Z4932 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z6014,Z1945,Z1945⟩,⟨(R u117 Z2741 117),Z7087,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5204 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2166 106),Z6406,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2941 121),Z7234,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4252,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1464,Z5405,Z1464,Z1464⟩,⟨Z2316,Z6694,Z2316,Z2316⟩,⟨Z3103,Z7568,Z3103,Z3103⟩⟩,⟨⟨Z757,(R Z4606 u120 120),Z757,Z757⟩,⟨Z1712,(R Z5703 u120 120),Z1712,Z1712⟩,⟨Z2600,(R Z6883 u64 64),Z2600,Z2600⟩,⟨Z3355,Z7721,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1123 86),(R Z4970 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1974,Z6094,Z1974,Z1974⟩,⟨(R u53 Z2759 53),Z7120,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4067 u15 15),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1316,(R Z5281 u120 120),Z1316,Z1316⟩,⟨(R u106 Z2186 106),(R Z6490 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2977 121),Z7266,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,Z4303,Z599,Z599⟩,⟨Z1500,(R Z5528 u120 120),Z1500,Z1500⟩,⟨Z2356,Z6740,Z2356,Z2356⟩,⟨Z3183,(R Z7631 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u86 Z903 86),Z4640,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1790 u39 39),(R Z5812 u120 120),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2659,(R Z6916 u64 64),Z2659,Z2659⟩,⟨Z3415,Z7754,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R Z5023 u15 15),Z1158,Z1158⟩,⟨(R u103 Z2023 103),Z6170,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7152,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4103 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1370 91),(R Z5309 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2220,Z6562,Z2220,Z2220⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7342 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z651,Z4414,Z651,Z651⟩,⟨(R u32 Z1557 32),(R Z5577 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2438 103),Z6798,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3243,(R Z7651 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z973 4),Z4691,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5837,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,Z6986,Z2679,Z2679⟩,⟨Z3495,(R Z7795 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1191 32),(R Z5046 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z6282,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7205,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4192,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),Z5358,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3087,Z7516,Z3087,Z3087⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4500 u120 120),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u32 Z1611 32),Z5681,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6837,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7682,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4716 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),Z5868,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2721 53),(R Z7033 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,Z7838,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1105 86),(R Z4936 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1950,(R Z6028 u64 64),Z1950,Z1950⟩,⟨(R u117 Z2745 117),Z7096,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3910,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,Z5223,Z1288,Z1288⟩,⟨(R u106 Z2173 106),Z6434,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2945 121),Z7240,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4278,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1472,Z5409,Z1472,Z1472⟩,⟨Z2321,Z6702,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7584,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),Z5707,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2608,Z6890,Z2608,Z2608⟩,⟨Z3373,(R Z7729 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1127 86),(R (R Z4975 u15 15) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2005 103),Z6122,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7127 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R (R Z303 u8 8) u15 15) u39 39),(R Z4076 u15 15),(R (R (R Z303 u8 8) u15 15) u39 39),(R (R (R Z303 u8 8) u15 15) u39 39)⟩,⟨Z1326,(R Z5288 u120 120),Z1326,Z1326⟩,⟨Z2191,Z6502,Z2191,Z2191⟩,⟨(R u121 Z2981 121),(R Z7277 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4310,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),Z5551,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6746,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3205,Z7639,Z3205,Z3205⟩⟩,⟨⟨(R Z938 u27 27),Z4647,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u103 Z1803 103),(R Z5824 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2663,Z6948,Z2663,Z2663⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3803,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1164,(R Z5027 u15 15),Z1164,Z1164⟩,⟨(R u103 Z2027 103),Z6214,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7161,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4107 u15 15) u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u91 Z1375 91),Z5328,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R Z6598 u64 64),Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z7373,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4477,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1591 91),(R Z5581 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,Z6818,Z2443,Z2443⟩,⟨Z3247,Z7661,Z3247,Z3247⟩⟩,⟨⟨(R u4 Z982 4),(R Z4696 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5856,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,Z6995,Z2690,Z2690⟩,⟨Z3505,Z7806,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3866,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1211 86),(R Z5050 u15 15),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u57 Z2102 57),Z6350,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z7211,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4218,Z440,Z440⟩,⟨(R u32 Z1405 32),Z5362,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3091,Z7525,Z3091,Z3091⟩⟩,⟨⟨Z745,Z4506,Z745,Z745⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5685,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6852,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R Z7687 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z1018,(R Z4720 u120 120),Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z5872,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z7042,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R Z7845 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7852 u64 64),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4730,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1917 117),Z5974,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z7058,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1253 57),(R Z5055 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z7221,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z469,Z4242,Z469,Z469⟩,⟨(R u91 Z1424 91),Z5391,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2282 106),(R Z6670 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3096,(R Z7545 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z750,Z4512,Z750,Z750⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6868 u64 64),Z2576,Z2576⟩,⟨Z3331,(R Z7704 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1115 86),(R Z4946 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z7110,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R Z4056 u15 15),Z228,Z228⟩,⟨Z1300,Z5233,Z1300,Z1300⟩,⟨(R u106 Z2178 106),Z6456,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),Z7249,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z541,Z4290,Z541,Z541⟩,⟨Z1485,(R Z5414 u120 120),Z1485,Z1485⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7596 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4628,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1750,Z5794,Z1750,Z1750⟩,⟨Z2634,Z6903,Z2634,Z2634⟩,⟨Z3382,Z7742,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1143,(R Z4994 u15 15),Z1143,Z1143⟩,⟨(R u103 Z2012 103),Z6146,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2807 53),Z7135,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z321,(R Z4089 u15 15),Z321,Z321⟩,⟨Z1336,Z5301,Z1336,Z1336⟩,⟨Z2204,(R Z6530 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3002 57),Z7287,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4400,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1536 78),(R Z5562 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6756,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3211,Z7644,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z952 91),(R Z4678 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),Z5830,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,Z6973,Z2669,Z2669⟩,⟨Z3441,Z7772,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R Z5033 u15 15),Z1176,Z1176⟩,⟨Z2042,(R Z6232 u64 64),Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z7172 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4114 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1381 91),(R Z5336 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2235,Z6614,Z2235,Z2235⟩,⟨(R Z3073 u64 64),(R Z7396 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4484,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u91 Z1597 91),Z5672,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2450 u112 112),Z6825,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3259,Z7671,Z3259,Z3259⟩⟩,⟨⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5861,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,(R Z7015 u64 64),Z2707,Z2707⟩,⟨Z3566,(R Z7817 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R Z4925 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z7083,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z5200,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z6398 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z7228,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4247,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1447,Z5396,Z1447,Z1447⟩,⟨Z2299,Z6682,Z2299,Z2299⟩,⟨Z3100,Z7562,Z3100,Z3100⟩⟩,⟨⟨(R Z754 u80 80),Z4600,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6878,Z2585,Z2585⟩,⟨Z3351,Z7712,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1119 86),(R Z4950 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R u53 Z2755 53),(R Z7117 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4060 u15 15),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1311,Z5256,Z1311,Z1311⟩,⟨(R u106 Z2183 106),Z6478,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2974 121),(R Z7256 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4298 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5523,Z1497,Z1497⟩,⟨Z2348,Z6731,Z2348,Z2348⟩,⟨(R Z3180 u64 64),(R Z7626 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4634 u120 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1787 u39 39),Z5809,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2648,Z6909,Z2648,Z2648⟩,⟨Z3390,Z7750,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1153,(R Z5000 u15 15),Z1153,Z1153⟩,⟨(R u103 Z2018 103),Z6162,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2819 53),Z7147,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z328,(R Z4098 u15 15),Z328,Z328⟩,⟨Z1340,Z5306,Z1340,Z1340⟩,⟨Z2213,Z6545,Z2213,Z2213⟩,⟨(R u121 Z3026 121),Z7332,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4408 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5573 u120 120),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u48 Z2404 48),Z6767,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3234 u64 64),Z7648,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4686,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R Z5834 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z6980,Z2673,Z2673⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3835,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R Z5043 u15 15) u120 120),Z1180,Z1180⟩,⟨(R u103 Z2060 103),Z6270,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2916 57),(R Z7187 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4118 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1388 91),Z5354,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2239,(R Z6628 u64 64),Z2239,Z2239⟩,⟨Z3083,Z7502,Z3083,Z3083⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4494,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u32 Z1607 32),Z5677,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6831,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3291,Z7676,Z3291,Z3291⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4710 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5865 u120 120),Z1871,Z1871⟩,⟨Z2716,(R Z7026 u64 64),Z2716,Z2716⟩,⟨Z3586,(R Z7829 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R Z4933 u15 15) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1946,Z6018,Z1946,Z1946⟩,⟨(R u117 Z2742 117),Z7089,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5205,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2167 106),Z6418,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),Z7236,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4260,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1469,Z5406,Z1469,Z1469⟩,⟨Z2318,(R Z6697 u64 64),Z2318,Z2318⟩,⟨Z3104,Z7576,Z3104,Z3104⟩⟩,⟨⟨(R u1 Z814 1),(R Z4608 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5704 u120 120),Z1724,Z1724⟩,⟨Z2601,Z6884,Z2601,Z2601⟩,⟨Z3357,(R Z7722 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1124 86),(R Z4971 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1975,(R Z6098 u64 64),Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z7122,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4068 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1317,Z5283,Z1317,Z1317⟩,⟨(R u106 Z2187 106),(R Z6492 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7268,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z618,Z4306,Z618,Z618⟩,⟨(R u32 Z1501 32),Z5529,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u48 Z2362 48),Z6741,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3197,Z7633,Z3197,Z3197⟩⟩,⟨⟨(R u86 Z908 86),Z4644,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1794,(R Z5813 u120 120),Z1794,Z1794⟩,⟨Z2660,Z6920,Z2660,Z2660⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z5024 u15 15),Z1160,Z1160⟩,⟨(R u103 Z2024 103),Z6202,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2845 117),Z7156,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4104 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1372 91),Z5310,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2221,(R Z6566 u64 64),Z2221,Z2221⟩,⟨(R u121 Z3036 121),(R Z7352 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4416,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1562 32),Z5578,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2440,Z6800,Z2440,Z2440⟩,⟨Z3244,Z7654,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5853 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,Z6988,Z2680,Z2680⟩,⟨Z3498,(R Z7796 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1200 32),(R (R Z5047 u15 15) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2097 57),Z6286,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2921 57),Z7206,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4200,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),(R Z5359 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u48 Z2248 48),Z6642,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3088,Z7518,Z3088,Z3088⟩⟩,⟨⟨Z742,Z4502,Z742,Z742⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5682,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6838 u64 64),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7683,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4717 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5869 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2722 53),(R Z7035 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,(R Z7839 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1107 86),(R Z4938 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R u117 Z2747 117),Z7101,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3954,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1290,Z5226,Z1290,Z1290⟩,⟨(R u106 Z2174 106),Z6442,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,Z7242,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z529 91),Z4280,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1473,Z5410,Z1473,Z1473⟩,⟨Z2325,(R Z6706 u64 64),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7586,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),Z5790,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2610,Z6891,Z2610,Z2610⟩,⟨Z3375,Z7730,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3741,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1128 86),(R Z4976 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2007 103),Z6126,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2787 117),Z7128,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z304 u8 8) u39 39),(R Z4085 u15 15),(R (R Z304 u8 8) u39 39),(R (R Z304 u8 8) u39 39)⟩,⟨Z1328,Z5289,Z1328,Z1328⟩,⟨Z2193,Z6510,Z2193,Z2193⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7279,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4374,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u86 Z1531 86),Z5554,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u78 Z2383 78),(R Z6747 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3206,Z7640,Z3206,Z3206⟩⟩,⟨⟨Z940,Z4648,Z940,Z940⟩,⟨Z1805,Z5825,Z1805,Z1805⟩,⟨Z2665,(R Z6958 u64 64),Z2665,Z2665⟩,⟨Z3424,Z7763,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1165,(R Z5028 u15 15),Z1165,Z1165⟩,⟨(R u103 Z2028 103),Z6218,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2866,(R Z7162 u64 64),Z2866,Z2866⟩⟩,⟨⟨Z387,(R (R Z4108 u15 15) u120 120),Z387,Z387⟩,⟨(R u91 Z1376 91),Z5331,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,(R Z6600 u64 64),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7384,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4478,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1592 91),(R Z5582 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u103 Z2444 103),Z6819,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3254,Z7663,Z3254,Z3254⟩⟩,⟨⟨(R u4 Z984 4),Z4698,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5857 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2694,(R Z7000 u64 64),Z2694,Z2694⟩,⟨Z3536,(R Z7807 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3868,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5051 u15 15) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6354,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z7213,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z4224,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u32 Z1407 32),Z5382,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2271 106),Z6658,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3092,Z7527,Z3092,Z3092⟩⟩,⟨⟨Z746,Z4508,Z746,Z746⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5686,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,Z7691,Z3321,Z3321⟩⟩,⟨⟨Z1023,Z4722,Z1023,Z1023⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5954,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2727 53),Z7043,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3614,(R Z7847 u64 64),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4732,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z7060,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3877,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1254 57),(R Z5056 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z6382,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z7223,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4243,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1429 91),(R Z5393 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2284 106),(R Z6672 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3097,Z7553,Z3097,Z3097⟩⟩,⟨⟨Z751,Z4590,Z751,Z751⟩,⟨(R u1 Z1672 1),Z5697,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6872,Z2581,Z2581⟩,⟨Z3337,Z7706,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1116 86),(R Z4947 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1965,Z6070,Z1965,Z1965⟩,⟨(R u117 Z2752 117),Z7112,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z249 u8 8) u14 14) u22 22),(R Z4057 u15 15),(R (R (R Z249 u8 8) u14 14) u22 22),(R (R (R Z249 u8 8) u14 14) u22 22)⟩,⟨Z1302,Z5234,Z1302,Z1302⟩,⟨(R u106 Z2180 106),Z6462,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),Z7251,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4291,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5415,Z1487,Z1487⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3158,Z7606,Z3158,Z3158⟩⟩,⟨⟨(R Z887 u22 22),Z4629,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1755 106),Z5795,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2635,Z6904,Z2635,Z2635⟩,⟨Z3384,Z7744,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R Z4997 u15 15),Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6150,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2808 53),(R Z7136 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4090 u15 15),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1337,Z5302,Z1337,Z1337⟩,⟨Z2207,(R Z6532 u64 64),Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z7289 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4402,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5563,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u78 Z2394 78),Z6758,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3231,Z7645,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z954 91),Z4682,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),Z5831,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2670,Z6974,Z2670,Z2670⟩,⟨Z3443,(R Z7775 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R Z5034 u15 15),Z1177,Z1177⟩,⟨(R u48 Z2044 48),Z6254,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2884 u64 64),Z7174,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4115 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z5337,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2236,Z6618,Z2236,Z2236⟩,⟨(R Z3074 u64 64),(R Z7397 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4490,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1598 91),Z5674,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 (R u16 Z2458 16) 48),Z6826,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3260,(R Z7672 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u68 Z999 68),Z4705,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5862,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u120 120),(R Z7021 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3568,Z7821,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),(R Z4928 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z6006,Z1939,Z1939⟩,⟨(R u117 Z2739 117),Z7084,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3881,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1271 121),Z5202,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2163 106),(R Z6400 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),Z7230,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4248,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1459,Z5403,Z1459,Z1459⟩,⟨Z2310,(R Z6686 u64 64),Z2310,Z2310⟩,⟨Z3101,(R Z7566 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z755 u80 80),Z4602,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1703 65),Z5701,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R Z6880 u64 64),Z2598,Z2598⟩,⟨Z3352,Z7719,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1120 86),(R Z4951 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨(R u53 Z2756 53),Z7118,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4065 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1313,Z5257,Z1313,Z1313⟩,⟨(R u106 Z2184 106),Z6486,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7261,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4301,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,Z5524,Z1498,Z1498⟩,⟨(R u48 Z2350 48),Z6734,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3181 u64 64),Z7627,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4636 u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1788 u39 39),Z5810,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2649,Z6911,Z2649,Z2649⟩,⟨Z3412,Z7752,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,(R Z5001 u15 15),Z1155,Z1155⟩,⟨(R u103 Z2021 103),(R Z6166 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),Z7150,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4100 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1368 91),(R Z5307 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2215,Z6546,Z2215,Z2215⟩,⟨(R u121 Z3027 121),Z7333,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z637,Z4410,Z637,Z637⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨(R u48 Z2407 48),Z6773,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3235 u64 64),Z7649,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z966,Z4688,Z966,Z966⟩,⟨(R u4 Z1833 4),Z5835,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,(R Z6981 u64 64),Z2677,Z2677⟩,⟨Z3489,Z7791,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3837,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R Z5044 u15 15),Z1181,Z1181⟩,⟨(R (R Z2082 u112 112) u120 120),Z6274,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2917 57),Z7203,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4119 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),Z5355,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2240,Z6630,Z2240,Z2240⟩,⟨Z3084,Z7510,Z3084,Z3084⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4496,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u32 Z1608 32),Z5678,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 (R u16 Z2467 16) 48),Z6833,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7677 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4712 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5866,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u120 120),(R Z7030 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3589,(R Z7832 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1103 86),(R Z4934 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1948,Z6022,Z1948,Z1948⟩,⟨(R u117 Z2743 117),Z7091,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z5206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2169 106),Z6422,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2943 121),(R Z7237 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z4266,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨Z1470,Z5407,Z1470,Z1470⟩,⟨Z2319,(R Z6698 u64 64),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z5705,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,Z6887,Z2602,Z2602⟩,⟨Z3359,Z7727,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1125 86),(R Z4973 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1976,(R Z6100 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2784 117),Z7124,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4073 u15 15),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1322,Z5284,Z1322,Z1322⟩,⟨(R u106 Z2188 106),Z6494,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2979 121),Z7270,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨(R u32 Z1504 32),Z5530,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 Z2379 106),Z6742,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3198,Z7635,Z3198,Z3198⟩⟩,⟨⟨Z914,Z4645,Z914,Z914⟩,⟨(R u103 Z1797 103),Z5815,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2661,(R Z6931 u64 64),Z2661,Z2661⟩,⟨Z3418,Z7757,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R (R Z5025 u15 15) u120 120),Z1161,Z1161⟩,⟨(R u103 Z2025 103),Z6206,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7157 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4105 u15 15) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1373 91),Z5311,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2222,(R Z6568 u64 64),Z2222,Z2222⟩,⟨(R u121 Z3037 121),Z7358,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4418,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1568,Z5579,Z1568,Z1568⟩,⟨(R u103 Z2441 103),Z6802,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3245,(R Z7659 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u4 Z978 4),(R Z4693 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5854,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z6990,Z2683,Z2683⟩,⟨Z3500,Z7801,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5048 u15 15),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u57 Z2099 57),(R Z6290 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2922 57),Z7207,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4206,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),Z5360,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2250,Z6646,Z2250,Z2250⟩,⟨Z3089,Z7520,Z3089,Z3089⟩⟩,⟨⟨Z743,Z4504,Z743,Z743⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5683 u120 120),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6842,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7684 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4718 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5870 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),(R Z7036 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3595,(R Z7841 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1110 86),(R Z4940 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z7107,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4053 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1293,Z5227,Z1293,Z1293⟩,⟨(R u106 Z2175 106),(R Z6446 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),Z7244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4282,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1474,Z5411,Z1474,Z1474⟩,⟨Z2334,(R Z6708 u64 64),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,Z4618,Z859,Z859⟩,⟨(R u106 Z1743 106),Z5791,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2611,Z6897,Z2611,Z2611⟩,⟨Z3376,(R Z7732 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R Z4977 u15 15),Z1129,Z1129⟩,⟨(R u103 Z2008 103),Z6130,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7129,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R (R (R Z306 u8 8) u15 15) u39 39),(R Z4086 u15 15),(R (R (R Z306 u8 8) u15 15) u39 39),(R (R (R Z306 u8 8) u15 15) u39 39)⟩,⟨Z1329,Z5290,Z1329,Z1329⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,⟨Z2999,Z7281,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z627 78),Z4376,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1532 78),(R Z5555 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2384 78),Z6750,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3207,Z7641,Z3207,Z3207⟩⟩,⟨⟨(R Z941 u27 27),Z4673,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z1808 103),Z5826,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R Z6970 u64 64),Z2666,Z2666⟩,⟨Z3425,(R Z7765 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3823,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1166,(R Z5030 u15 15),Z1166,Z1166⟩,⟨(R u103 Z2029 103),Z6222,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2878,(R Z7166 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4110 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),Z5332,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2228,Z6602,Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7386,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4479,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1593,(R Z5583 u120 120),Z1593,Z1593⟩,⟨(R u103 Z2445 103),Z6820,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3256,Z7664,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z986 4),Z4700,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5858 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,(R Z7008 u64 64),Z2700,Z2700⟩,⟨Z3540,Z7813,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3873,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R (R Z5052 u15 15) u120 120),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6358,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2930 121),Z7216,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4230,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1412 32),(R Z5386 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u106 Z2272 106),Z6662,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3093,Z7529,Z3093,Z3093⟩⟩,⟨⟨Z747,Z4509,Z747,Z747⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5693,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6857,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z7695,Z3323,Z3323⟩⟩,⟨⟨(R u53 Z1038 53),Z4726,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5958,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2728 53),Z7045,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3615,(R Z7848 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34399 ok34399)
