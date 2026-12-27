import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s19214 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135009369605242938) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 101161714024504) (lf 11879653541) (lf 11879653541)) (lf 8707800064226900869260) (lf 141303419363537)) (node (node (lf 1812045835) (lf 8265060173910305767468) (lf 1812045835) (lf 1812045835)) (node (lf 11879702701) (lf 1153011674090078222) (lf 11879702701) (lf 11879702701)) (lf 48934106488855) (lf 1153058409375531192)) (node (node (lf 12147957909) (lf 8043744285419708792884) (lf 12147957909) (lf 12147957909)) (node (lf 12416622761) (lf 1153035863883120662) (lf 12416622761) (lf 12416622761)) (lf 8523571287) (lf 3211543)) (node (node (lf 1812127759) (lf 9372081008709192351820) (lf 1812127759) (lf 1812127759)) (node (lf 12027664485213765386246) (lf 1153022671488221232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16712016073) (lf 3309929))) (node (node (node (lf 1335435) (lf 1080981567239487574) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 7231799293808627335180) (lf 11745452171) (lf 11745452171)) (lf 130855441318030) (lf 9445818463007429755056)) (node (node (lf 9887797121270329483268) (lf 9298194935630231552044) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170899) (lf 1153042460416114702) (lf 12148170899) (lf 12148170899)) (lf 12691792317210438467608) (lf 140754468946140)) (node (node (lf 3825475609) (lf 9372062981116543303732) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 738678303845810208) (lf 68723570860085) (lf 68723570860085)) (lf 141302345474265) (lf 3457327)) (node (node (lf 1843361) (lf 8855446081551400173658) (lf 1843361) (lf 1843361)) (node (lf 5973286983) (lf 140750642249788) (lf 5973286983) (lf 5973286983)) (lf 2056429) (lf 3449251))) (node (node (node (lf 581639) (lf 1080987064797626464) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 140746884087820) (lf 792728653582860428) (lf 792728653582860428)) (lf 132506252353737) (lf 1728691)) (node (node (lf 3288473613) (lf 9371783754641110941742) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918100) (lf 792714902304587796) (lf 101167217918100) (lf 101167217918100)) (lf 1794139) (lf 141303956250849)) (node (node (lf 12550627475) (lf 9371927876426256826426) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 855771894291857440) (lf 17114325167) (lf 17114325167)) (lf 15906414757) (lf 3244349)) (node (node (lf 11611185315) (lf 9298240000213807661152) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 1153042464845299792) (lf 15638077641) (lf 15638077641)) (lf 16980517101) (lf 810742494416699397))) (node (node (node (lf 79791760605869320014184452) (lf 9297942734051098345516) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 7010438366023221690382) (lf 97318524477583) (lf 97318524477583)) (lf 14564352149) (lf 16577781975)) (node (node (lf 1543675923) (lf 9150593962542034059310) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 6789122477532624715798) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14832853197) (lf 3293449)) (node (node (lf 87971266199692) (lf 9298122895628379537484) (lf 87971266199692) (lf 87971266199692)) (node (lf 140749837828256) (lf 1153049058693939232) (lf 140749837828256) (lf 140749837828256)) (lf 1908841) (lf 3260753)) (node (node (lf 15503515811) (lf 82470016352278) (lf 15503515811) (lf 15503515811)) (lf 44535388921869) (lf 1974511) (lf 1144009971319816199)))) (node (node (node (node (lf 286727) (lf 1008918473160097797) (lf 286727) (lf 286727)) (node (lf 15637815465) (lf 114355853721660) (lf 15637815465) (lf 15637815465)) (lf 14027415751) (lf 132507057856689)) (node (node (lf 11476770955) (lf 9371864818334892130348) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 1153022669206519822) (lf 16174686383) (lf 16174686383)) (lf 135804250415255) (lf 1007675)) (node (node (lf 10256777027746147745798) (lf 8486484157588052852788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 7010483408616565243930) (lf 16711622809) (lf 16711622809)) (lf 1843297) (lf 3178789)) (node (node (lf 221199) (lf 9298140915524447191126) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 1153025970023153712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9150666052579047833768) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 1144031962157006934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 7231844329804901122060) (lf 33538124898341) (lf 33538124898341)) (lf 62127843418129) (lf 958515)) (node (node (lf 11611021453) (lf 9372080991117006307372) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 6051252713483388846100) (lf 12550824099) (lf 12550824099)) (lf 14564384969) (lf 1153061709118619886)) (node (node (lf 10805780631) (lf 8265060181606887161914) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 6789194540624220913696) (lf 1564735) (lf 1564735)) (lf 123709622460577) (lf 3178809)) (node (node (lf 11208532131) (lf 9150621008329054142554) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 990910671452045372) (lf 7047028805) (lf 7047028805)) (lf 1958091) (lf 3375485))) (node (node (node (lf 1630343) (lf 1135030260326170720) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 1153035863212032012) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6107586579) (lf 8389566517)) (node (node (lf 5436219409) (lf 9298077843139431333934) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 140747420958740) (lf 12819308711) (lf 12819308711)) (lf 1126020867820241050) (lf 9482770506747171700960)) (node (node (lf 14698373275) (lf 9298167921729048674362) (lf 14698373275) (lf 14698373275)) (node (lf 12819243169) (lf 1044923081459990560) (lf 12819243169) (lf 12819243169)) (lf 15570862244) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 9372081019704308629600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6107537483) (lf 1941709) (lf 1008900880973791237))) (node (node (node (lf 1646727) (lf 8264952087519248678956) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 7010456380421731205134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14832836757) (lf 66527500640313)) (node (node (lf 10403094675) (lf 9372026949020989390894) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1153009475603660822) (lf 1515577) (lf 1515577)) (lf 16980386013) (lf 3244301)) (node (node (lf 120956615032972) (lf 9150566957436944203852) (lf 120956615032972) (lf 120956615032972)) (node (lf 945866985711370435) (lf 7010555471708161441828) (lf 945866985711370435) (lf 945866985711370435)) (lf 66528037642313) (lf 3227993)) (node (node (lf 2751782949) (lf 140754333941786) (lf 2751782949) (lf 2751782949)) (lf 51132727140365) (lf 2089199) (lf 981883683739484212)))) (node (node (node (node (lf 548875) (lf 1117004866700378188) (lf 548875) (lf 548875)) (node (lf 3959791659) (lf 17180680252) (lf 3959791659) (lf 3959791659)) (lf 16040730767) (lf 141303419314353)) (node (node (lf 13624270987) (lf 8265123224305089069100) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1153025967741452302) (lf 16174686377) (lf 16174686377)) (lf 972895731106496662) (lf 2056379)) (node (node (lf 1253401) (lf 9371927873127721943092) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1153022670011826202) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510288977) (lf 3326245)) (node (node (lf 516119) (lf 9298167937122211463254) (lf 516119) (lf 516119)) (node (lf 14430036163) (lf 1153035865627951152) (lf 14430036163) (lf 14430036163)) (lf 909411) (lf 3441009))) (node (node (node (lf 565253) (lf 1035947769988956250) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 7010501415318493364236) (lf 33538124849165) (lf 33538124849165)) (lf 16174948557) (lf 811059)) (node (node (lf 3154255887) (lf 9371756733043346669614) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 7674566191972782178324) (lf 33538930286629) (lf 33538930286629)) (lf 136903762043081) (lf 1148555360443678910)) (node (node (lf 12416393365) (lf 8855401027962940342330) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 7969786161343779700768) (lf 8523341871) (lf 8523341871)) (lf 1153045214430691488) (lf 3309881)) (node (node (lf 801734203301724323) (lf 9298239996915272777818) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13490512069) (lf 1153040264614051902) (lf 13490512069) (lf 13490512069)) (lf 1126030764565676202) (lf 3473789))) (node (node (node (lf 204805) (lf 1135039056419192944) (lf 204805) (lf 204805)) (node (lf 26941189316623) (lf 5534689832924518449166) (lf 26941189316623) (lf 26941189316623)) (lf 1728659) (lf 8523800679)) (node (node (lf 14026940559) (lf 9150548926545760272430) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 1153049057888632852) (lf 12819259543) (lf 12819259543)) (lf 1810525) (lf 3293443)) (node (node (lf 14832378011) (lf 9298276008120105762874) (lf 14832378011) (lf 14832378011)) (node (lf 17248493745) (lf 1153025968949411872) (lf 17248493745) (lf 17248493745)) (lf 108203214782563847118798918) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 9372081032898448162936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13758980235) (lf 15906480301) (lf 1144008872278605868))) (node (node (node (lf 1646725) (lf 9371756731943835041836) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 720654009731645454) (lf 1450033) (lf 1450033)) (lf 120960776290452) (lf 141303956299993)) (node (node (lf 12013756563) (lf 8043618184630142189620) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262892584) (lf 990874387568099350) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 2072797) (lf 3162383)) (node (node (lf 4228128795) (lf 8855446073854818779212) (lf 4228128795) (lf 4228128795)) (node (lf 1459208065340948484) (lf 855774093315112996) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 108807751488355205487591464) (lf 3490139)) (node (node (lf 3288670245) (lf 1130507970812559392) (lf 3288670245) (lf 3288670245)) (lf 114912724082829) (lf 62129454063665) (lf 1116991672560844852)))) (node (node (node (node (lf 1138821) (lf 981902375437156438) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 639588116927201292) (lf 12550774955) (lf 12550774955)) (lf 114362766901390) (lf 9445818464107210014896)) (node (node (lf 42334217707533) (lf 8486511174787770613804) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959857203) (lf 8117504219226196017166) (lf 3959857203) (lf 3959857203)) (lf 1108003719927611542) (lf 14020088513050675216444)) (node (node (lf 5972893719) (lf 9298167918430513791028) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078618) (lf 1153042461221421082) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 53332555800609) (lf 3309863)) (node (node (lf 1319065) (lf 9372026971011221946454) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 140749836877880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811051) (lf 3252619))) (node (node (node (lf 1613957) (lf 1135026961925505114) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 7010555458514021908492) (lf 97318390292621) (lf 97318390292621)) (lf 16175079633) (lf 2023635)) (node (node (lf 1140973581) (lf 8264979110216524578862) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 7010501419716539875348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101272217) (lf 17249067249)) (node (node (lf 14564139161) (lf 8486484160886587736122) (lf 14564139161) (lf 14564139161)) (node (lf 1564847) (lf 7010591498306157215776) (lf 1564847) (lf 1564847)) (lf 843875) (lf 3440955)) (node (node (lf 10773096719422698307588) (lf 9372081016405773746266) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399365) (lf 1153042464039993412) (lf 14027399365) (lf 14027399365)) (lf 7584194605) (lf 3408255))) (node (node (node (lf 598033) (lf 1144052852877934716) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 5903633721598635327502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14698569923) (lf 16712130775)) (node (node (lf 11879587985) (lf 8855419035764380090414) (lf 11879587985) (lf 11879587985)) (node (lf 16577454231) (lf 1153006177068728342) (lf 16577454231) (lf 16577454231)) (lf 68725987057741) (lf 3178761)) (node (node (lf 10805747853) (lf 8265105227498765598796) (lf 10805747853) (lf 10805747853)) (node (lf 140750240546992) (lf 8117504229121800667168) (lf 140750240546992) (lf 140750240546992)) (lf 135805189808295) (lf 3293511)) (node (node (lf 11342766243) (lf 1130491476929937422) (lf 11342766243) (lf 11342766243)) (lf 14698504387) (lf 8523735143) (lf 1008901982968873006))) (node (node (node (lf 1646745) (lf 9150422824656682041388) (lf 1646745) (lf 1646745)) (node (lf 62125695672361) (lf 8117288046444081840142) (lf 62125695672361) (lf 62125695672361)) (lf 1761367) (lf 1153058410315186392)) (node (node (lf 1243022086067363844) (lf 8043699249423435006004) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416622745) (lf 7674728322658879438870) (lf 12416622745) (lf 12416622745)) (lf 794715) (lf 3277077)) (node (node (lf 270359) (lf 9371981929517390020684) (lf 270359) (lf 270359)) (node (lf 13758963909) (lf 1153018272770555942) (lf 13758963909) (lf 13758963909)) (lf 132506789404873) (lf 3359079)) (node (node (lf 11342766245) (lf 140754334023716) (lf 11342766245) (lf 11342766245)) (lf 130306155323533) (lf 13577312605488242360368) (lf 981886979388424197))))) (node (node (node (node (node (lf 548869) (lf 1144016568389681157) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 104460248924220) (lf 12416524453) (lf 12416524453)) (lf 8707854109071898132620) (lf 141303419363505)) (node (node (lf 1812062219) (lf 8855355984270085161004) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849709) (lf 1153012773601722382) (lf 132503030849709) (lf 132503030849709)) (lf 5839052823) (lf 1024123)) (node (node (lf 1253525) (lf 9150548929844295155764) (lf 1253525) (lf 1253525)) (node (lf 12416622745) (lf 1153040261929697302) (lf 12416622745) (lf 12416622745)) (lf 745559) (lf 3178785)) (node (node (lf 4228079639) (lf 8265123247394833252438) (lf 4228079639) (lf 4228079639)) (node (lf 12027736542807803314182) (lf 855780690384879664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712016041) (lf 3342697))) (node (node (node (lf 1335443) (lf 1135024762768031830) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 7674521151578461880332) (lf 12550758563) (lf 12550758563)) (lf 1712209) (lf 974965)) (node (node (lf 11610988683) (lf 9371981911925203976236) (lf 11610988683) (lf 11610988683)) (node (lf 1532083) (lf 1153049057485979662) (lf 1532083) (lf 1532083)) (lf 103972048137830297584074776) (lf 139105000063196)) (node (node (lf 5972959257) (lf 9372080995515052818484) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 1153011675298037792) (lf 68723570860077) (lf 68723570860077)) (lf 141302345474257) (lf 3244337)) (node (node (lf 15100813457) (lf 9150593986731289870426) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 140750776483900) (lf 7047028807) (lf 7047028807)) (lf 1941707) (lf 3473785))) (node (node (node (lf 1171591) (lf 1117015861816655968) (lf 1171591) (lf 1171591)) (node (lf 1062946280693907620) (lf 8117423153333391573004) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 132506252353681) (lf 137455463973042)) (node (node (lf 5435957261) (lf 7896125293534955274286) (lf 5435957261) (lf 5435957261)) (node (lf 99517749035156) (lf 1153018271562596372) (lf 99517749035156) (lf 99517749035156)) (lf 6107586635) (lf 17249018097)) (node (node (lf 14698111123) (lf 8486511182484352008250) (lf 14698111123) (lf 14698111123)) (node (lf 12819308721) (lf 936836688792485920) (lf 12819308721) (lf 12819308721)) (lf 15839592644) (lf 3350935)) (node (node (lf 12148056227) (lf 9372026976508780085344) (lf 12148056227) (lf 12148056227)) (node (lf 15638143177) (lf 1153042465382170712) (lf 15638143177) (lf 15638143177)) (lf 16175177933) (lf 810742494416699399))) (node (node (node (lf 1187975) (lf 9371729710346070769708) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 8117243010447808053262) (lf 105015240155279) (lf 105015240155279)) (lf 14832787653) (lf 2023655)) (node (node (lf 1812111379) (lf 9298167915131978907694) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 720658407778156566) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1810651) (lf 3326217)) (node (node (lf 990879889287708812) (lf 9371909871923351961676) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4765294659) (lf 1153012775078117412) (lf 4765294659) (lf 4765294659)) (lf 66528037642343) (lf 3342673)) (node (node (lf 15503581351) (lf 1130491477735243802) (lf 15503581351) (lf 15503581351)) (lf 42336231399437) (lf 16175194287) (lf 963869285229969460)))) (node (node (node (node (lf 548871) (lf 1008918475643289676) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 118753900298300) (lf 15637881001) (lf 15637881001)) (lf 14027415695) (lf 141303419347121)) (node (node (lf 13624254603) (lf 8043744281021662281772) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 855761998687207438) (lf 11879686313) (lf 11879686313)) (lf 118211661586583) (lf 2072827)) (node (node (lf 14429659287) (lf 8855419039062914973748) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1153009475872096282) (lf 1531963) (lf 1531963)) (lf 6510321753) (lf 3195173)) (node (node (lf 516123) (lf 9371927891819419615318) (lf 516123) (lf 516123)) (node (lf 14430052551) (lf 7674728336952530599984) (lf 14430052551) (lf 14430052551)) (lf 909421) (lf 3285391))) (node (node (node (lf 106501) (lf 1008926169741606917) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 7674566187574735667212) (lf 33538393350181) (lf 33538393350181)) (lf 12396644407632368042000) (lf 974947)) (node (node (lf 13758505101) (lf 8043591159733843034158) (lf 13758505101) (lf 13758505101)) (node (lf 12550824083) (lf 6493974571253223391252) (lf 12550824083) (lf 12550824083)) (lf 16711885015) (lf 9445881521099734106302)) (node (node (lf 12416393367) (lf 9371864826031473524794) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 792721499374354464) (lf 4228341807) (lf 4228341807)) (lf 141302345375905) (lf 3211577)) (node (node (lf 11476967587) (lf 9298194960918998990938) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 140751984590908) (lf 5973352521) (lf 5973352521)) (lf 1958059) (lf 3391869))) (node (node (node (lf 204807) (lf 1135030260460388448) (lf 204807) (lf 204807)) (node (lf 1433647) (lf 1153040261258608652) (lf 1433647) (lf 1433647)) (lf 1761491) (lf 8523817079)) (node (node (lf 9731956877) (lf 9371864819434403758126) (lf 9731956877) (lf 9731956877)) (node (lf 12819308695) (lf 1153025968144105492) (lf 12819308695) (lf 12819308695)) (lf 1126020867820175514) (lf 3162371)) (node (node (lf 981886983751221386) (lf 9371954898024021098554) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248542897) (lf 140748226265120) (lf 17248542897) (lf 17248542897)) (lf 15839297700) (lf 3227973)) (node (node (lf 1368103) (lf 9372081023002843512934) (lf 1368103) (lf 1368103)) (lf 1679563) (lf 1941677) (lf 1116987274514333740))) (node (node (node (lf 1187973) (lf 8486313016404165951532) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1153006176531857422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564237461) (lf 13872496543863466164312)) (node (node (lf 10403111059) (lf 9298276001523035996206) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 1153011674626949142) (lf 66524279119913) (lf 66524279119913)) (lf 1843421) (lf 3260685)) (node (node (lf 120957017686156) (lf 9298140910026889052236) (lf 120957017686156) (lf 120957017686156)) (node (lf 1613893) (lf 1153018272636338212) (lf 1613893) (lf 1613893)) (lf 66528037642281) (lf 3277145)) (node (node (lf 3288670247) (lf 792721501991600160) (lf 3288670247) (lf 3288670247)) (lf 51132458639373) (lf 17114718383) (lf 1008905279020367877)))) (node (node (node (node (lf 286739) (lf 1135019265209892940) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 17181925436) (lf 3959808043) (lf 3959808043)) (lf 13624729743) (lf 132506789224625)) (node (node (lf 11476885643) (lf 9150566939844758159404) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 1153029266276384782) (lf 16174686353) (lf 16174686353)) (lf 1108004270019068054) (lf 2072701)) (node (node (lf 1677910037) (lf 8486511179185817124916) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 855768595756974106) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510288929) (lf 3162407)) (node (node (lf 516111) (lf 9371954913417183887446) (lf 516111) (lf 516111)) (node (lf 15503777987) (lf 1153040263674527792) (lf 15503777987) (lf 15503777987)) (lf 909387) (lf 3457393))) (node (node (node (lf 1155205) (lf 1080983766262743130) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1153011673955860492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027432081) (lf 679987)) (node (node (lf 9961448974183116652550) (lf 7527109347266800336942) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 8560009907512451268628) (lf 33538930286613) (lf 33538930286613)) (lf 136903762043033) (lf 17249067261)) (node (node (lf 14563877013) (lf 9150548933142830039098) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 8560081971703559094304) (lf 1564859) (lf 1564859)) (lf 1153045214430625952) (lf 3326265)) (node (node (lf 1351717) (lf 9372026973210245202010) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1153042463637340222) (lf 14027399367) (lf 14027399367)) (lf 1941613) (lf 3539325))) (node (node (node (lf 335877) (lf 1144046255673950320) (lf 335877) (lf 335877)) (node (lf 34637904994319) (lf 5903624714399380570126) (lf 34637904994319) (lf 34637904994319)) (lf 14698602707) (lf 8523800663)) (node (node (lf 10805715085) (lf 9298122879135705120814) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 5903651740395191353366) (lf 12013854871) (lf 12013854871)) (lf 53332555817037) (lf 3416479)) (node (node (lf 10403094669) (lf 9372062984415078187066) (lf 10403094669) (lf 10403094669)) (node (lf 17248493729) (lf 7674728328156437577760) (lf 17248493729) (lf 17248493729)) (lf 108203214782563847118798886) (lf 3162439)) (node (node (lf 10847144904496058220550) (lf 16845135932) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1663171) (lf 7584211047) (lf 1144008871808172039))) (node (node (node (lf 1253521) (lf 7896044227642150830124) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 7010483402019495477262) (lf 62125695688749) (lf 62125695688749)) (lf 118761350267028) (lf 141303956185305)) (node (node (lf 1220629) (lf 8264979113515059462196) (lf 1220629) (lf 1220629)) (node (lf 1405189058262794264) (lf 140747555176470) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 16980353229) (lf 3178773)) (node (node (lf 270363) (lf 9150593979034708475980) (lf 270363) (lf 270363)) (node (lf 13758931139) (lf 140748494700580) (lf 13758931139) (lf 13758931139)) (lf 16175145191) (lf 3539291)) (node (node (lf 3825541157) (lf 140754333990944) (lf 3825541157) (lf 3825541157)) (lf 121509793849485) (lf 13577312605488510992464) (lf 1135006071070359604)))) (node (node (node (node (lf 1138823) (lf 981902375571374166) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 1152999579327774732) (lf 11611234443) (lf 11611234443)) (lf 1071971074081079438) (lf 8892402629997261095088)) (node (node (lf 9887652990688889487364) (lf 9150593961442522431532) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482931) (lf 1153035863346249742) (lf 1482931) (lf 1482931)) (lf 1777753) (lf 14020088513050138345532)) (node (node (lf 2214797333) (lf 9371954894725486215220) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998013082) (lf 6125057710773940551712) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 53332555735073) (lf 3326247)) (node (node (lf 15100813465) (lf 9298276023513268551766) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1153025970560024632) (lf 1646665) (lf 1646665)) (lf 614443) (lf 3375481))) (node (node (node (lf 122887) (lf 1144034161046044762) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 1153018271025725452) (lf 95119232770189) (lf 95119232770189)) (lf 15101206673) (lf 2023603)) (node (node (lf 2214731791) (lf 8855274920576303972398) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1153011674492731412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16711885001) (lf 17249067233)) (node (node (lf 7969822190145161576596) (lf 8855419042361449857082) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 7674674284960909033504) (lf 2089151) (lf 2089151)) (lf 811075) (lf 3473723)) (node (node (lf 10773132748219717271556) (lf 9150621011627589025888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270277) (lf 1153040265150922822) (lf 14564270277) (lf 14564270277)) (lf 8389501005) (lf 3441023))) (node (node (node (lf 335897) (lf 6641611587432091074604) (lf 335897) (lf 335897)) (node (lf 91277957943850287122137102) (lf 6493929531958414721038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14698569875) (lf 2040055)) (node (node (lf 14027071633) (lf 9150566940944269787182) (lf 14027071633) (lf 14027071633)) (node (lf 16577257623) (lf 6051252714582900473878) (lf 16577257623) (lf 16577257623)) (lf 1567305453124927564) (lf 3211529)) (node (node (lf 14832378005) (lf 8486466156383682871372) (lf 14832378005) (lf 14832378005)) (node (lf 140750240546976) (lf 1153035864554209312) (lf 140750240546976) (lf 140750240546976)) (lf 1108016365787996358) (lf 3342663)) (node (node (lf 11745435815) (lf 78071969841166) (lf 11745435815) (lf 11745435815)) (lf 14698504331) (lf 8523735087) (lf 1135002772535476270))) (node (node (node (lf 1646761) (lf 9371783753541599313964) (lf 1646761) (lf 1646761)) (node (lf 62125695672337) (lf 1153009475066789902) (lf 62125695672337) (lf 62125695672337)) (lf 48934106587207) (lf 1153058410315186360)) (node (node (lf 12147925139) (lf 8265060178308352278580) (lf 12147925139) (lf 12147925139)) (node (lf 1515689) (lf 8117450180428713984022) (lf 1515689) (lf 1515689)) (lf 8523620439) (lf 3293461)) (node (node (lf 4228128783) (lf 9298239989218691383372) (lf 4228128783) (lf 4228128783)) (node (lf 1646789) (lf 1153022670817132582) (lf 1646789) (lf 1646789)) (lf 16712081641) (lf 3424615)) (node (node (lf 11879653543) (lf 91266109374502) (lf 11879653543) (lf 11879653543)) (lf 130306960629901) (lf 13577312604388730732592) (lf 981886982274367546))))) (node (node (node (node (node (lf 90119) (lf 1144016568860000314) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 107758783856700) (lf 15637749925) (lf 15637749925)) (lf 8707854107422429315212) (lf 132507191877809)) (node (node (lf 9597722763) (lf 9150503889449974857772) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 792711603769704462) (lf 11879702697) (lf 11879702697)) (lf 119311441748119) (lf 1040507)) (node (node (lf 12147957909) (lf 9371909858729212428340) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 1153042460952985622) (lf 16711622837) (lf 16711622837)) (lf 1040475) (lf 3211553)) (node (node (lf 221207) (lf 8855419057754612645974) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 882802288551755824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136905372803273) (lf 3391851))) (node (node (node (lf 1597587) (lf 1135024762902249558) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 8117243009348296425484) (lf 12550758539) (lf 12550758539)) (lf 62127843418185) (lf 958563)) (node (node (lf 13758472331) (lf 9298276000423524368428) (lf 13758472331) (lf 13758472331)) (node (lf 1466531) (lf 5903633724897170210836) (lf 1466531) (lf 1466531)) (lf 12691900407449987383320) (lf 2089087)) (node (node (lf 5973155865) (lf 7896125300132025040954) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 6494001599448057430048) (lf 68723570810925) (lf 68723570810925)) (lf 141302345474209) (lf 3309873)) (node (node (lf 2617548835) (lf 9298167939321234718810) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 972891874627551292) (lf 5436416069) (lf 5436416069)) (lf 1941675) (lf 3187075))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 1153025967607234572) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8855446076609772716176) (lf 8389599349)) (node (node (lf 3288604689) (lf 8043699246124900122670) (lf 3288604689) (lf 3288604689)) (node (lf 101167217803412) (lf 7010591491709087449108) (lf 101167217803412) (lf 101167217803412)) (lf 104576584816600607743361050) (lf 17249018081)) (node (node (lf 12550627467) (lf 8855446063959214129210) (lf 12550627467) (lf 12550627467)) (node (lf 12819308705) (lf 972865486348320800) (lf 12819308705) (lf 12819308705)) (lf 15839592612) (lf 3547567)) (node (node (lf 11611218085) (lf 9298276029010826690656) (lf 11611218085) (lf 11611218085)) (node (lf 8560262142083443769540) (lf 1153049062720471132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175177901) (lf 963864887183458348))) (node (node (node (lf 1253511) (lf 7527082324569524437036) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 1153003977508569102) (lf 131403519221903) (lf 131403519221903)) (lf 14161584277) (lf 2023639)) (node (node (lf 1812127763) (lf 9371954891426951331886) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 7010483406417541988374) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 14832853197) (lf 3178765)) (node (node (lf 120957017735316) (lf 8265123241897275113548) (lf 120957017735316) (lf 120957017735316)) (node (lf 13356277955) (lf 6789194542823244169252) (lf 13356277955) (lf 13356277955)) (lf 62129454243881) (lf 3178841)) (node (node (lf 8486285992611741450374) (lf 84669039607834) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 51132727140421) (lf 1958119) (lf 963869285364187188)))) (node (node (node (node (lf 155659) (lf 1008918475777507404) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 120952923586620) (lf 1400875) (lf 1400875)) (lf 16040730823) (lf 132507057660081)) (node (node (lf 10403045515) (lf 9150548925446248644652) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 140747018305550) (lf 11879686289) (lf 11879686289)) (lf 135804116066455) (lf 2089211)) (node (node (lf 14429642899) (lf 9150566944242804670516) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1153011674895384602) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321745) (lf 3260709)) (node (node (lf 4228046863) (lf 8855446079352376918102) (lf 4228046863) (lf 4228046863)) (node (lf 15503794375) (lf 1153029268558086192) (lf 15503794375) (lf 15503794375)) (lf 893003) (lf 3375473))) (node (node (node (lf 172037) (lf 1008926172224684122) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 8117288045344570212364) (lf 26941055082509) (lf 26941055082509)) (lf 12396716473473078722576) (lf 974899)) (node (node (lf 13758734477) (lf 8264952088618760306734) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 6789122476433113088020) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 1153061709118619838)) (node (node (lf 14563877015) (lf 8043744288718243676218) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 7010555469509138186272) (lf 69823216705583) (lf 69823216705583)) (lf 1153045214430691536) (lf 3227961)) (node (node (lf 12013838499) (lf 9371981937213971415130) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 140752253059132) (lf 7047094345) (lf 7047094345)) (lf 2056363) (lf 3416479))) (node (node (node (lf 335879) (lf 1144037459580928096) (lf 335879) (lf 335879)) (node (lf 26941189349415) (lf 1153042460281896972) (lf 26941189349415) (lf 26941189349415)) (lf 1794259) (lf 8121147495)) (node (node (lf 10805715087) (lf 8043744282121173909550) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 1153029266679037972) (lf 12416508055) (lf 12416508055)) (lf 9224362949183415074970) (lf 3195139)) (node (node (lf 10805797013) (lf 9371981919621785370682) (lf 10805797013) (lf 10805797013)) (node (lf 17248542881) (lf 7969849211738563002400) (lf 17248542881) (lf 17248542881)) (lf 1892455) (lf 3260741)) (node (node (lf 56628003282983) (lf 9372063014101892137072) (lf 56628003282983) (lf 56628003282983)) (lf 13758980291) (lf 16980484301) (lf 1135001673023848492))) (node (node (node (lf 1253509) (lf 9150395803058917769260) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 6493974567954688507918) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832672917) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 9372062977818008420398) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 1153018271696814102) (lf 66524279119897) (lf 66524279119897)) (lf 15101305037) (lf 3293453)) (node (node (lf 2214813719) (lf 9371927886321861476428) (lf 2214813719) (lf 2214813719)) (node (lf 11953832472922519257092) (lf 828752495416639524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13282160193960348811304) (lf 3359067)) (node (node (lf 3825541159) (lf 1130500274231050272) (lf 3825541159) (lf 3825541159)) (lf 100344827939109294114947140) (lf 1958063) (lf 1008905281503756340)))) (node (node (node (node (lf 548883) (lf 1144026464464650316) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 6051171644292049518604) (lf 11745468587) (lf 11745468587)) (lf 16040648847) (lf 141303419117745)) (node (node (lf 13624369291) (lf 9298140892434703007788) (lf 13624369291) (lf 13624369291)) (node (lf 8855234388183685070992) (lf 1153030365788028942) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9076770979996205891734) (lf 14020088513050675347548)) (node (node (lf 2214797335) (lf 8855446060660679245876) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 140747823611930) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510223393) (lf 3211559)) (node (node (lf 1318945) (lf 9150621006130030886998) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1153042462697816112) (lf 127008023044291) (lf 127008023044291)) (lf 909355) (lf 3482023))) (node (node (node (lf 1220741) (lf 1117012563281772634) (lf 1220741) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 1153012773467504652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 15101206729) (lf 111830139851395718072385586)) (node (node (lf 783705509597364358) (lf 7896044228741662457902) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 1153009475469443092) (lf 31339638464533) (lf 31339638464533)) (lf 15101272265) (lf 17249067257)) (node (node (lf 12416458905) (lf 9371909862027747311674) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1153018272367902752) (lf 12819325103) (lf 12819325103)) (lf 1153045214162190496) (lf 3359035)) (node (node (lf 29140078370853) (lf 9298276025712291807322) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270279) (lf 1153049060707205182) (lf 14564270279) (lf 14564270279)) (lf 8389533805) (lf 3359103))) (node (node (node (lf 204817) (lf 1135043454465704056) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 1153002877996924942) (lf 34637770711055) (lf 34637770711055)) (lf 14430134467) (lf 7986798679)) (node (node (lf 11879456909) (lf 9371909855430677545006) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 693636810013884438) (lf 12819161239) (lf 12819161239)) (lf 68725987057755) (lf 3514795)) (node (node (lf 14832328853) (lf 9372080998813587701818) (lf 14832328853) (lf 14832328853)) (node (lf 17248428193) (lf 8117450185926272122912) (lf 17248428193) (lf 17248428193)) (lf 108203214782563297027211302) (lf 3211591)) (node (node (lf 10847144907794660253702) (lf 76972458213388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1794251) (lf 8523751535) (lf 918829990421299246))) (node (node (node (lf 1646737) (lf 8043618180232095678508) (lf 1646737) (lf 1646737)) (node (lf 62125695688745) (lf 7674566188674247294990) (lf 62125695688745) (lf 62125695688745)) (lf 120960373522580) (lf 141303956054201)) (node (node (lf 1243006692703223812) (lf 9371783757939645825076) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289616048152) (lf 8117423158830949711894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510305367) (lf 3195157)) (node (node (lf 2214780943) (lf 9298167931624653324364) (lf 2214780943) (lf 2214780943)) (node (lf 13758931139) (lf 1153025969217847332) (lf 13758931139) (lf 13758931139)) (lf 16712016103) (lf 3342685)) (node (node (lf 3825606697) (lf 792723701014855716) (lf 3825606697) (lf 3825606697)) (lf 114912724033677) (lf 13577312605488510992432) (lf 1144013270325116980)))) (node (node (node (node (lf 1335431) (lf 1008923973201428566) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 1153002877862707212) (lf 11745452195) (lf 11745452195)) (lf 130855844003982) (lf 9445818464107209818288)) (node (node (lf 9887797105876965343236) (lf 9298167914032467279916) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 8117540248023215046670) (lf 12550840499) (lf 12550840499)) (lf 66526963769431) (lf 114852565098911132447113276)) (node (node (lf 3825410069) (lf 9371981916323250487348) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 6493992592248802672672) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332287299617) (lf 3457325)) (node (node (lf 1319057) (lf 9372062999808240975958) (lf 1319057) (lf 1319057)) (node (lf 4899528773) (lf 990896377800671292) (lf 4899528773) (lf 4899528773)) (lf 109412288176133264657432618) (lf 3408249))) (node (node (node (lf 188423) (lf 1144034161180262490) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1153022669072302092) (lf 97318390243469) (lf 97318390243469)) (lf 16174948497) (lf 2056403)) (node (node (lf 5435957263) (lf 9150422825756193669166) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 1153012774004375572) (lf 101716973625493) (lf 101716973625493)) (lf 16711884953) (lf 17249050865)) (node (node (lf 1269787) (lf 9150566947541339553850) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 8560118000500578123808) (lf 17114325167) (lf 17114325167)) (lf 811043) (lf 3506491)) (node (node (lf 10773132750418941878276) (lf 9371981940512506298464) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 15638012101) (lf 1153042464174211142) (lf 15638012101) (lf 15638012101)) (lf 8389500973) (lf 3473791))) (node (node (node (lf 598041) (lf 8264925065921484406828) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 6789077437138304417806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14832836819) (lf 17114783959)) (node (node (lf 14027202705) (lf 9298140893534214635566) (lf 14027202705) (lf 14027202705)) (node (lf 855785096216887446) (lf 6125039690877872898070) (lf 855785096216887446) (lf 855785096216887446)) (lf 15101305051) (lf 3227913)) (node (node (lf 14832377997) (lf 8855401037858544992332) (lf 14832377997) (lf 14832377997)) (node (lf 140750240481440) (lf 1153040262600785952) (lf 140750240481440) (lf 140750240481440)) (lf 1108016365787996326) (lf 3457357)) (node (node (lf 15503532199) (lf 140754333843470) (lf 15503532199) (lf 15503532199)) (lf 1679437) (lf 16175194343) (lf 1144009971319816197))) (node (node (node (lf 7379454317793767374980) (lf 7896125292435443646508) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 6493992582353198022670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5973401671) (lf 1153058410315055288)) (node (node (lf 1220755) (lf 9298077846437966217268) (lf 1220755) (lf 1220755)) (node (lf 1515673) (lf 1153030366324899862) (lf 1515673) (lf 1515673)) (lf 794711) (lf 3326229)) (node (node (lf 270351) (lf 9372026965513663807564) (lf 270351) (lf 270351)) (node (lf 1679557) (lf 140748628918310) (lf 1679557) (lf 1679557)) (lf 16175145161) (lf 3457383)) (node (node (lf 12416524455) (lf 96763667513392) (lf 12416524455) (lf 12416524455)) (lf 8707854109071898132676) (lf 141303419363561) (lf 981886979388424199))))) (node (node (node (node (node (lf 155655) (lf 963882479369502796) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 108858295500860) (lf 12416589993) (lf 12416589993)) (lf 8707854109071898083468) (lf 141303419347177)) (node (node (lf 10403029131) (lf 9298077842039919706156) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 1153018271159943182) (lf 11879702673) (lf 11879702673)) (lf 119311441649815) (lf 1007707)) (node (node (lf 1482901) (lf 8265123228703135580212) (lf 1482901) (lf 1482901)) (node (lf 16711622825) (lf 720660606801412122) (lf 16711622825) (lf 16711622825)) (lf 1040471) (lf 3244321)) (node (node (lf 4228079631) (lf 9150566962934502342742) (lf 4228079631) (lf 4228079631)) (node (lf 12027736550504451858438) (lf 140749300006960) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 136905372803241) (lf 3441003))) (node (node (node (lf 1597603) (lf 1144031962022789206) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 6493974566855176880140) (lf 1417261) (lf 1417261)) (lf 62128917192781) (lf 958547)) (node (node (lf 112711552835723) (lf 9372062976718496792620) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466515) (lf 1153003977911222292) (lf 1466515) (lf 1466515)) (lf 15101272279) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 8043699252721969889338) (lf 10268893333) (lf 10268893333)) (node (lf 1423171021246464044) (lf 1153012774809681952) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 141302345441489) (lf 3424565)) (node (node (lf 2886000675) (lf 9371954915616207143002) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 140751447654460) (lf 5973286981) (lf 5973286981)) (lf 2056431) (lf 3219847))) (node (node (node (lf 1368199) (lf 1135030259721961477) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1153029266142167052) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728595) (lf 8121131061)) (node (node (lf 5436088337) (lf 8265060175009817395246) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 855765297222090772) (lf 12416606359) (lf 12416606359)) (lf 1126020867820241098) (lf 17248952545)) (node (node (lf 14698111115) (lf 9150593969139103825978) (lf 14698111115) (lf 14698111115)) (node (lf 17248542905) (lf 990879885126238240) (lf 17248542905) (lf 17248542905)) (lf 129757942939812) (lf 3178821)) (node (node (lf 12148121765) (lf 9372063005305799114848) (lf 12148121765) (lf 12148121765)) (lf 1663051) (lf 2072813) (lf 981879285692973100))) (node (node (node (lf 1384583) (lf 8043591158634331406380) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 5903651735997144842254) (lf 105015105872015) (lf 105015105872015)) (lf 14832836805) (lf 2039929)) (node (node (lf 10134659219) (lf 9371981913024715604014) (lf 10134659219) (lf 10134659219)) (node (lf 1107989973884518550) (lf 8117288050842128351254) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15101305037) (lf 3195149)) (node (node (lf 120957017735308) (lf 8855419052257054507084) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161600707) (lf 792723698397610020) (lf 14161600707) (lf 14161600707)) (lf 66527500754985) (lf 3211609)) (node (node (lf 1384489) (lf 1130507970409906202) (lf 1384489) (lf 1384489)) (lf 44535388872717) (lf 16040911023) (lf 981883680853491717)))) (node (node (node (node (lf 286731) (lf 1080976069681348684) (lf 286731) (lf 286731)) (node (lf 3154485291) (lf 127550328954940) (lf 3154485291) (lf 3154485291)) (lf 14027382927) (lf 141303419314385)) (node (node (lf 11476787339) (lf 9371909854331165917228) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 8117423154432903200782) (lf 16174686381) (lf 16174686381)) (lf 1108004270019068102) (lf 2056411)) (node (node (lf 963853893275631750) (lf 9298140896832749518900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665754) (lf 1153018271965249562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321697) (lf 3309861)) (node (node (lf 188431) (lf 9150593984532266614870) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 1153030368069730352) (lf 127008023060679) (lf 127008023060679)) (lf 892971) (lf 3408241))) (node (node (node (lf 303109) (lf 1008926172358901850) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 1153009474932572172) (lf 33538393350157) (lf 33538393350157)) (lf 15101206733) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 9297969756748374245422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661834773) (lf 720657308266528788) (lf 33538661834773) (lf 33538661834773)) (lf 136904298930391) (lf 1153061709118554302)) (node (node (lf 10805780629) (lf 8265105217603160948794) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 7231916398394055458848) (lf 8523341883) (lf 8523341883)) (lf 1013430876934635680) (lf 3277113)) (node (node (lf 11476983971) (lf 9150666044325327929434) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 140753058463804) (lf 7047159881) (lf 7047159881)) (lf 1663147) (lf 3441021))) (node (node (node (lf 598023) (lf 1144037459715145824) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 1153049057351761932) (lf 34637904994343) (lf 34637904994343)) (lf 1728707) (lf 8121147479)) (node (node (lf 11879456911) (lf 8265105211006091182126) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 1153035863748902932) (lf 16577405079) (lf 16577405079)) (lf 1126020317460381850) (lf 3260675)) (node (node (lf 10805797005) (lf 9372026955618059157562) (lf 10805797005) (lf 10805797005)) (node (lf 12416589985) (lf 8117423164328507850784) (lf 12416589985) (lf 12416589985)) (lf 57731273252903) (lf 3293509)) (node (node (lf 10846892702916925472774) (lf 9372081028500401651824) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14698520779) (lf 16980484269) (lf 1144008871808172037))) (node (node (node (lf 1384581) (lf 9297969755648862617644) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 6789122473134578204686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 120960776290500) (lf 13872496543863466033208)) (node (node (lf 14161207443) (lf 9372080992216517935150) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 855766396733718550) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1810637) (lf 3326221)) (node (node (lf 2214813711) (lf 8486511192379956658252) (lf 2214813711) (lf 2214813711)) (node (lf 1459205866317692932) (lf 7010591500505180471332) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 13282196222757367775272) (lf 3440987)) (node (node (lf 7046766631) (lf 87967574491168) (lf 7046766631) (lf 7046766631)) (lf 100344827939109294114947084) (lf 1974385) (lf 1008905279020367879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026464598868044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 6493893502061884063756) (lf 11611234467) (lf 11611234467)) (lf 130855844004038) (lf 9445818464107210014928)) (node (node (lf 1155085) (lf 9371927868729675431980) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7969930266636251168782) (lf 1466419) (lf 1466419)) (lf 1108004270018969750) (lf 14020088513050675347516)) (node (node (lf 3825410071) (lf 9150593965840568942644) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078634) (lf 1153025968546758682) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332555800657) (lf 3227943)) (node (node (lf 1297089471455625232) (lf 9298239994716249522262) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503909063) (lf 855785088431390776) (lf 15503909063) (lf 15503909063)) (lf 811083) (lf 3424627))) (node (node (node (lf 1351813) (lf 1135026961791287386) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 792710504258076684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16174948553) (lf 2056439)) (node (node (lf 1187857) (lf 8043618181331607306286) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 6493992585651732906004) (lf 33538661720085) (lf 33538661720085)) (lf 16711950553) (lf 141304358904033)) (node (node (lf 14563942553) (lf 8265123232001670463546) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 828750296393383968) (lf 17114325179) (lf 17114325179)) (lf 9445746396616225063072) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 9372063002007264231514) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 1153035866970128452) (lf 15638012103) (lf 15638012103)) (lf 7584194637) (lf 3383707))) (node (node (node (lf 335889) (lf 1144052852743716988) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 5682272792713718054926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14430134419) (lf 17114800375)) (node (node (lf 14026940557) (lf 8265123225404600696878) (lf 14026940557) (lf 14026940557)) (node (lf 16577454247) (lf 7010456384819777716246) (lf 16577454247) (lf 16577454247)) (lf 68725718605901) (lf 3383707)) (node (node (lf 14832328845) (lf 8043744298613848326220) (lf 14832328845) (lf 14832328845)) (node (lf 104465954111648) (lf 1153030366995988512) (lf 104465954111648) (lf 104465954111648)) (lf 128108608413863) (lf 3260743)) (node (node (lf 10847144907794593103878) (lf 1130488178395004942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1663115) (lf 7584210991) (lf 963865986695086126))) (node (node (node (lf 1384601) (lf 8264979109117012951084) (lf 1384601) (lf 1384601)) (node (lf 62125695688721) (lf 7969714093854136991758) (lf 62125695688721) (lf 62125695688721)) (lf 120960776175764) (lf 136904835801273)) (node (node (lf 10182836929063844724740) (lf 7896125296833490157620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515701) (lf 1153025968278323222) (lf 1515701) (lf 1515701)) (lf 8523620443) (lf 3227925)) (node (node (lf 4228128791) (lf 9371954907919625748556) (lf 4228128791) (lf 4228128791)) (node (lf 1614019) (lf 1153035864822644772) (lf 1614019) (lf 1614019)) (lf 15638257865) (lf 3318163)) (node (node (lf 7046897705) (lf 90166597746724) (lf 7046897705) (lf 7046897705)) (lf 121510062301325) (lf 13577312605488510795824) (lf 963872583764852794)))) (node (node (node (node (lf 1204363) (lf 1008923973335646294) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 5903633720499123699724) (lf 12550791339) (lf 12550791339)) (lf 130855843971214) (lf 9445818464106941382832)) (node (node (lf 9887797121270128132100) (lf 9371954890327439704108) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170915) (lf 1153040261392826382) (lf 12148170915) (lf 12148170915)) (lf 66526963769417) (lf 1153060609606910172)) (node (node (lf 5972893717) (lf 9372026952319524274228) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 6789140497428692369440) (lf 33539064504365) (lf 33539064504365)) (lf 123709890961617) (lf 3522861)) (node (node (lf 15100813457) (lf 9372081014206750490710) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 140750239547452) (lf 5436416071) (lf 5436416071)) (lf 1958125) (lf 3424633))) (node (node (node (lf 319495) (lf 1080987063388209157) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 855760899175579660) (lf 130304007577741) (lf 130304007577741)) (lf 132506252353741) (lf 2056371)) (node (node (lf 2214731789) (lf 9297996778346138517550) (lf 2214731789) (lf 2214731789)) (node (lf 101167217918116) (lf 6789194534027151147028) (lf 101167217918116) (lf 101167217918116)) (lf 9150593986187843141784) (lf 17249050849)) (node (node (lf 6107389979) (lf 9298140900131284402234) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 1153022670414479392) (lf 17114325179) (lf 17114325179)) (lf 15637979301) (lf 3522875)) (node (node (lf 11342749859) (lf 9150666047623862812768) (lf 11342749859) (lf 11342749859)) (node (lf 14564335817) (lf 1153040265822011472) (lf 14564335817) (lf 14564335817)) (lf 1974509) (lf 3539327))) (node (node (node (lf 598057) (lf 9150368781461153497132) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 675618013457858574) (lf 97318524510351) (lf 97318524510351)) (lf 14564352197) (lf 2089207)) (node (node (lf 1204243) (lf 9371927869829187059758) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 6493974572352735019030) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15101305051) (lf 3260681)) (node (node (lf 14832279693) (lf 9150548943038434689100) (lf 14832279693) (lf 14832279693)) (node (lf 1153025970560958624) (lf 1153042461624074272) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 1108016365720617126) (lf 3244369)) (node (node (lf 11745419427) (lf 81370504724500) (lf 11745419427) (lf 11745419427)) (lf 51132727140427) (lf 17114734831) (lf 1144009971790233646))) (node (node (node (lf 1006739467) (lf 8043699245025388494892) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 738668408241160206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 5973401623) (lf 1121531562716496056)) (node (node (lf 12147925139) (lf 9371864822732938641460) (lf 12147925139) (lf 12147925139)) (node (lf 2039993) (lf 8117504223624242528278) (lf 2039993) (lf 2039993)) (lf 1040481) (lf 3162391)) (node (node (lf 516129) (lf 9372062994310682837068) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 828759092486406192) (lf 1630279) (lf 1630279)) (lf 16175145129) (lf 3211625)) (node (node (lf 15637749927) (lf 140754334122032) (lf 15637749927) (lf 15637749927)) (lf 8117504253868195217548) (lf 132507192074417) (lf 1008908577555300357))))))
set_option maxRecDepth 524288 in
private def p19214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e661738c6c8f2b1a245f947938d1e325a3c5c68917c91e262e28c9484af175c12b47878ba230aa3c1c353180d1de61a28c0886231a2418845518a7215420dcc02f037106ee01781ba836f00bc0db437180620dc21b6c03106d90dbe018836e813f00ac04f409b8056026a04ec02b0139028601580a0821300f408440f7805a03da059c03b0165074601f81d083a700fc0e941cf807e073a0ebc03f03ad03e601680f8837b00bc0de41d5807e075207ac02d01e90e0e0208382870b01041c2438180820e021c4c04107110e1e02083868aa714e42a947618f6e1de200bc78b002d1d363c5874c8e1b1e2c38646eb8f161baa3abc78b0ec11d2e3c587568e8b1e643a547178f321c5a37bc7990ded1c7e3a2871e8f031e543c447778f2a1e4a3bac7a10f3d1c9e3d087268e871d0c3ba47518e861d423b1c7430f051d6e3a187628e931d0c3ad47258eee1e0238cc7770e491c4e3bb87188e1f1ddc38746cd8f4e1b32371c7a70e911b2e3d286ca8dc31e94389459d8f0e1672030c6e300c11b6e37080608db31b6c03046cf8db2018200bc6cf002d1b4636880168d9b1b3400b430d8d120c3218ac68906290c3e344830e86271a2418946958d061a5234ec6830d391a6e341869a97ab1a0c5ea44c58d0e13122efc68d0bbd31462188c9898371a346284c19808a30625e3c6911835079602381e4873301241cc46ad8d1a1ab2355c68d0d551abe34686ae8d531a3435446b18d1a1ac2350c68d178d132e34784ca89931a3c26444cf8d1e133a263c68f098d133634784cc8d171a2c350410f808a043a05ac043016902be01980ae839300dc0e4431b8d220c6a18ec69106392fa63418be88d471a2c351469f8d161a7a64fc683193d2f363478bcc994f08bc1158a328d971b2c00b4091816a023c04885b0994b0e641b3864288af0894111864308aa115c0144ca382d6059404380ae994313fc28289a4993f1a1c34289b8892301242484c9d8cb212ac33e4c9b889611ca64cc5e10796107264bc44d0c850b9e022804705cd1efe25d86788e7f1cfc3a287be8daf1a0c36b4c2584260cb42ed86a78d061a9a34bc6830d2d1c763ca871c8d331a0c34c4be584262f9239ac5e108721872353c697184a1a9a36bc6d70e69325614782488f7f1efc61f4305806a00dc1824c93875631f663e80609923018463e80a08bbf177c3554c8f8bc210e430b4c8d889a138c23a4c8b85fe196c33d4c898956123a36ec7990dba01823b4c7990ed21292643c12b00f91bfe3d286fe8dbf1b7c0304c858ece1bd63d386f49907135c4bb4c81864221da63fc871064221ea63ec6e70db531ee3b48799101b1c1c0cb479789ae13544064443888601f231ac7a10f2e18d2378c7a50de11b9e3d386e698f304dc06c807c98ef036c03e46df8dbe03d43c586f8983f018460f876a98eb1da43cc875e98e7034403e4c71827201f2637c293052201f2636c2e705be03ac095810e98d70aac15483cc98d3037403e4c678e8a1cfa3bec7950ef91ed61cb855a8d4f1ed439a862d8d0a1a9c316830c98cb2fec3d44c638bea09c41354bf58d662fd2630c37d0809317e1be840698bb0f2c1fe4c39877a01f25e6c3cf089a13842664bcb8d222f2c18e8bcd05520aac61c4c5b983e01825e5c6910b5e088c1128bca98b31c1c396c7990e59315e10285888e631ddc3984c55894e1242629c4a70a611e263c4859c98a3177c3544c438b8a0f5462147ab8bc609aa369c6d30f551b5e36b87a90d2d313e1be83fc989b10bc2974c4b8c8211c2624c5d1015a09123b6c7b70ed9311e1cb8bc897eb1a445fa431986661a441518318988b0ba41388356889f113c2288028892f197434885e9066e1ac2248c4970c721242621c5e10b6131061eb83d3005130fe34286510bb21a9a2aac5390aa930f62f283970cc2157a3b8c4a70a5d1b5636a8770987712e403e4c3987b60f6401443cd87a20f34014475d8f2a1d7261bc5f50f5b1eac3d6878e986b2f443c64c338baa30c634286a6985b30943da477b854630b22d3c7a10ef5095e107827304ad0c5e2d585a7062d1e163c2859c985f108c2fb4c2d8b56169c1998316985702b41234c298a8a2f642a54c278eda30963db87a88e431e543904c238e421e543de4c218cb60bfc33f4c1f8f161b7a60ec2a70c8603bc170405380ae014c040809a98370a7418b4c198cca043a60bc29b05c12f263318bc8982b18ec320848e826300d4098807c982704e41e18c0e982317941e585b0963707ac0f88b1a981f011c0fe807c981b07d41774001801e00040f981b6981701241db807c98130d1c1a18b34980f0d1c1a88b2c980b0d141a7835317111c2e3d3870a8ea71e943a94c038d162fd2184c307061201f2600c3c100f92ffe22684dd17db1a3c5f64bfd8bda10825fdc7b70e692fe6332864297ef113434783cf09992fd627886a097e704fc18a4305860a0b125f8c37500512fbe347845317db0f542634bd78d1e2f5a5f5c37d0a952fa632485bd064a1a5a5f3c7b90e6f1eb439b4be585320c325f1c68b09e2171c3514be185ee0b025efc21f17bb0a8c5edc691062d2f661de858897af0f5422984ce8f0b1eb43c24bd58c8a16ec34b4bd38d0e04fc1884bd18f6e1ed25e7c10705812f36266864106392f2e266845908b600a25e4c5e703c6157a5e3c65f0d61) (ReplayFast.packedGroup 6 0x43a6d6c2d105b2190a6d5c705032d36a6073810e9b4f08146054da588c234826d1c44d099136861df8529097d34c60208d308033006400d807c9a8f0e7c21540159a8e03e2006c015001a0fac69f809c9b3f0fac04e4d9d8bca15726cdc11b1a35022e044808b0b6135ee0fc8d7a8dbf00b436f44e989d21a2a6ccc12d1a09365e2258498882300cc069807c8817102c20885b09b2b1b8c3aa4d3988320f2c20b8d391afb17b46be4d938c8a1a5a647c5bf191d105620984150b61099612f82650b611bb604f86ed1a29364636d873105dd363e01f83a30a9e1b6c38981d29b1b038c642c11f01ea32142504d8b83ca008405a4d8983d206940dd474b889612ac23940038e96316c0018380980303746004d878566047407b4d85856e34526c1c6f901e936060658d7d810a02d2692c0370066091a60fcc5b0cd21cbc17a4733817e020404d47258dba1b6437486f51a491c6605c8c5a8ab31c9436d448b8772035c1fa844484fb1c6413e4143828e050c01443678baa192c618404d807a0134532404f983e1282026c9dd007e2a0c0208a95091615642ab8367009a2a7c16981dd1a5635f2026c03f15060b345448041152a122c2ab8aa30a9a012c027804d0cd215bc3b1873305e535fe1588a8c89170d9c01f8a8300822a5402289dd05b60b4c2458041152a1e8401f8a8313ba329403d83b71afb15246bd84a58b96150a1b3c03f1506010454a89dd06ce0b4c2454367807e2a0c0208a9513ba12946bf812b025a0d9c5448a9f0aae19a455144a5855a001c0258d7f020a129452a8d7d0ecd35fe01f8a8313ba0b5416d82cd183a043a252c04b009e04a40968a7b153e144c252448b891612343214d7d8dea03da1b3c07907320d9c68fc2db1a3d35ee0d481c899b30a8c33182e085530aa466c4d798a9608142a14d778b920dd42a54d758ba2091a30ac35b0c2a0d5a6b9c0cd19650cfe19f86a09ae30a3c30c46218896190a30fc6210b3e187a6b7c129021d309e61384c499631a54658866a9adb1544335837f0936123a6b5c37f0846105a3b0c7610f5135a63d887770be5203636e880c9acf1eec3ba866a857f071c15f4d65986216541864d638d1a197c14d86429ac308441864d5f8cc6190a6aec1c70b96090a5d2cba50f75356e22584be9ab30a8407d82c09aaf11342718cdc9aab041c1624d538c920c8434b4d5186fa11d26a7c2b5036d03b607780ed0c8535362f3826a9a4704b4691440781c203da1ffc4070b460ffa1f9c3fb07e616c26a5c2a904460c726a4c0f705de351e39886fa9a8b0e741b180f51a6e0db26a1c1c11a83172c2a24005800a027263dc0bf005600f407086de883f017c02d805718f6128220cc419083d34fe1b687510ddd34f603b84be89c301cc25f43cf879e138269dc63908e134e62cf85a9080534de3a886fc9a6b04dc25f4d338cee162261bc5b5186d34c61d186dc9a5f198c2f381e30ab934b62d185af04850b961f883f90b610b76172863b05b934ae22f86429987032c6614d29844e0722693c0e101e9349607b800d0135348e243810e9a430b3c16386429a3f0b4c32146ed8e1e1bb268ecd0b01e9346e07180f48e13074c37087089a3306940e9423b815e172c2d8823b0a891cee03f80b28c5b1a2468c87810e761ef43164d198c5618c468bcc3117cf2f9c1864c37986e1a5261cc0391871330e04280ae89db0f2c2768cc2974b1dd43364b45974a14545a247a187621e8268ac1a5036d344e277847097f31a441518bf89a2317940f0855e9a1f03dc37a87009a1b06045394d0b8dd61be2684c2a31951341e2dd869a9a0b03ac0874bd384262f4a5edc2a306662f6a3dac5e50cc21ed222bc45717b5247e67b891e9a070bdc67f4d0186421e2a67fc29b058133f617b835a99d3196c6744cfb85fe0d6a67cc64d0c6933de17b829b179d33d619582130f2933ce10a824499e3197c3544cef827e0c4a18bc33f0546197c18b4ce985fe19f2357c5e90d5d331e2f28cc68d5b19242de8ce88caf1ad432b86ac866b1ad43d2421f866a087a676c33519d70a041ae4ce9864a1a72673c10708e53396112831a843f087c5e34ce3815a174410a828104893386317878099bf191463646ab8b5e091218bc3170d553376083847099b7112c2384cd984462f6a66bc44d17d91ac62f486b099ab01cc2224cd38dea1b62668c1c7199f172c2a54ccd84220a6418946a3805231040a384cc8b9b08645ed44f38b9a13cc3514ccb844608942274cc98cc20e5c22584a7091d331e1cb8416998b15d45f24ca9866a32a2661c5d1015a100a660c44d08dd30b66168696997f06b40e44bcb82922f2a5f8c299064232f214fc107053e2fc423a4cbd8d2e31941874cbb889611ba65cc0eb183132de1b6875100c11e6e3b0879a996b13bc1fe4cb3811a02d2658c6d30f3932be10c831c8e331c6436d4cad96c22d743348b3e995713b429b4ca9843e2f6a64cc3d5089a138c2634c4f885e0f2c2e484e7189d325e2e48c4e992b0a1c142807c89c31384648c44d098d0cf619e85eb0d5d0c5614c831498db1364615c5bb0d292f962e48be4981329ec0bb8a64980f19743544bf3851a0a2c03e4be586fa150a3dbc453098d127624e866a8f4f084c18a47a58cae1aa220cc5a908311e861b283988d5317a4354479f80563242048c0430121)) (q (ReplayFast.packedGroup 6 0x390e1478c48929b0a3c7214943929a13e44a14e9588de056c2394d0b9a16349a749c0eb1d2302340a54e8f820611da4a6ce910d763a3c4a64e919d1e33c44a64db3878236ca747c50517fe24e2746c56117c932d62df83cb06fa10c465a4e8b871610623c3c44b0956124a2cdc3cb08620ff218ec5d104321e1c056837d03820c7420243ef8b360fba1f6c3a707560fb2744c0f308e93a1e07086de9abb08541418d5c9d0b0f243c040278b92009a71ac3391c6906c615281b09a670f0c6994e8186023a02741c28106c139ae1408e6a8ee715cc5f2476f83ce07422ccc76f0ee618d4633859906253a0610282c491530c7c4544593818a164a2e3c5c71c2d39fe0e08d2c9cfb1aec6034e638cc2398a73dc3af009d39e621385b70bed39de2ea85f29ceb17441be83cb080921fe26a84d910fd133e1ea84ce9b47138c6d14c3b88ea11c41bd8c3a9ce713bc0b24e658d8e06847324e718d12176c10987809cdf1a2410885b90f0113a635f84e89cdb0eec23a4c5389d6314a732c4391cc939ae10a82429cd3141c4c44cdd89d63372733c2150bc60a0c1354cdd8896129c66e4e6589be14ca731c397093139860d0835c9c1f171439a45dd8af219842ee838f0ab5100e33585f30936383a1e8c0a507a2100a709c1491c2538de2e98e369cbf162c6164235841e09cc11a4e5d864222b22afc6b9180d0e561ca855e9cb716d434a4e5980e60a521b4c39106d1394672883669caf0c946164e558ac615423c5c32b0f1538463318e109ca70cb41b34d17866230c235ec32f1ac11a7e14c864b065a176c1098d168b83170435e869e951705f45454e518f721cdc6b04e4f85fa06641af4e4d97de05445eb44e589ca2fba725c5ab048939262df85429c8f077c16f48cf8c8237f41ec84ce8d47141c467445988b21a8a722c14707b6133a721c5c5048939062688bee9c7f0a041ab4e3d865a387a71dc149063138e632f86b09c6f158c7018c450be935de1908d769c6b08541408d4c9c67038c6a44e3182ca05ac043814a9c5f16f4716c32b18c938ae06c81fb052938a619d8db49c4f197c19d85de97a70cac5e94dfd854a37f2712c0d119650b0e01b80350585388e28389829c431784218861a9c3f176c6184e1d83f2079270dc5d50b6a30b26bbcd770f15317e546817d16953146546818f15e502ae62f80ab18a1317e2e1843118bd38661e5840085f30a0c10a8c4882030a6c08082f90581385e01c80370a95385633182de99f315cc697475f8a7233e237bc6f70ebd128e1d784a29c27137c6d14e118bca156a707c4230a5d10762f6841c9c1b0eb4215425b807e00ec12d4e0b8c7619fa704c0470092157a6f9c5d31be5381e0d482e29c0b06a40f245538ba6158c32685528b2710a405f85f70b260fba701c5630c9a19b2700c5c90a8d37ee29c8dfa9bff114c3214027804e0dd46f64dfd854e00a2188c4c50b360c426fdc6550c6937e60e582e90f3537de2d185af048d1a8601b8033048117ae0a580e902d50d062f583410d4102ae05580a5016937d61f085f695cf02ac1ff4ae181aa02ba552ca71031e2b8a537ca79031e2b9a204c1790811297652e8ae1031e29ba52ec17902fa2972529caa5031e294a52dc17d14b537ce2b185f49be3175c2fa439580920e5401441fd83fa07926f7c12d021d35360f18d4c8f3719342e985630aa61e6c3364ded8a9635e40e44deb851e171430e4de983c6198c69782df0ac20ba43364c638ac217d222dc45902861324265845b07b600a20d8c1e10361116622c83d9098d2e965d283668bcf179c69781e30ac2318a0e3c7a90b2a071a5eec21917b913b621784ec8e3f1c7c3d94c2d985a30c2221c441088531966a98c651a01358614c831f1ac137861048de088af1a4422b46ed83d21bb26c7c1ef1b1d000e02080029a9304746a44ca58092329263dc11518f5367608e8d9c98ef011463b4d8583d236126d4c11b01e9353e0f98d4e9a67082c6994da1826e36826bec1271b5134560f48d149a23198c688473b81721cea635c0cb1af9013601d804c863b0f346358141063935de63387b30d31071e5fd830c81f7071c3c38d770436085c01482a101f60b0a2c5c58b0b1e345a15fc29b05ee0afa6f3c57b0d86322a638c20718e1379610081c89bc70eac06486ce9bc331bc2c4446588ca190a69fc1a50371015e02f80571a7e02826efc0e3023e03d2005c0310e8a1b74005836c9bbb033c6594ddb8b5616bc2104d9d856a03e2600c0d71b3902561048c008127025404985b094bf037410486130529103606d8444881305f452f423b81ae0fd429f8541081a1024045823a9bb317841e585c30b610fb62dd83c909ae0fb263bc12918ed375e1328dd5819e0242270c7ad0bed09b603a84e084d309b42d582689ba7175c12c4dd18aea34ba2e6c2a3066617326e7c1c10361372e15183331b95373617b8c169b970bfc1704dc98b6a354a693c1131a4d177e35c85de8947316c3b584a28eb7030c3ad4dc78b7e15126cec3f5015d0e666ce83989b8b0fa46e1c07f1b852fae2e48bea9b8702e404e4dc1834a073a6dfc3b500f91d6e040809d0dde1d6c2154dbd8ce203b2124c2b50375090612085a50491357e1538d5e9b770d8c1c04db9894a07226dbc0c307ce02726dac65d0d6136ce105807c9b63138c2654daf81da) (q (ReplayFast.packedGroup 6 0x11d4226882c8f8f13443fd473f8f8e137439f449d8a9612743e384dd10421404419449d8a9620c420e880f006e00e44208bfd093920c62a5803500721d2c4108501106220ca44dc2131135188e19186229a4b2f4468b4d018c96345a3f8c6450c921fc2407c54b101d26be1968d0087c70f8c3c0480f935e203a686c5d50be9333e01b8039199d32361ce8819807a36fa39fc6a50e7e141c40c482d905a323440e482d89f6140441644dd806a00e422684dd08e9127632580350072191466f87af0eea19ac24e849b08e611342258c8d89ee20625efc4271ad126be01b8bea89cf139c4d7406d80da00d401c807117bd2ff62b0854897bf11dc6ad84748a9700dc01c85bf0a95173e036806b00de01c42e74b37830a296258fcb1f056e2cda41dc64108e920d631c8474906300e401a8c8c904f2c246868ae48ff706840b547e98cca0a6c6ff45cf99322ff403e83410672173c39f850509f221343e3c4eb006a00e425384768e7f141428188268b9f0d0441d8507103220d42e78d090ff5173e19785cf05861fa43e38c4710621cfc6b04835868220ec62388310bb2194401c88371a4a20d43228bdf0ff63a6c62a87c719a21fa2692c03500721d2a62ac32f05320c8472f42c385360b0a2e7c2150b9e34925fec341008a010c0248ea317fa0f5441e850309f220a462a884e84df011c02185af0b5209ba751c049008601145fe83d51d46365e3328d969d47141c282881a8e3300ac01d87189d3716f474d4ea183f60d2416e4e9d88c2190a743c7650941395e06281969c870e7c62d4dab8746316a131c263016903e607c86f51b5533960678ce49b9b082c61c4c75875610ac63a84a09b7f044c7434da782523412440c88710fe22026cac3bf097d35961168d638102030404d4d5d881e123a672c2631965320e07081130211003e007809a98e717d43d686b2915331cc4aa88a9124531362738159189931fe275853698e731fc192832311e931865e389c8984b07fc0f24bf98b76136434d4bf589a626e25f6c01505dd2f9e14c8d61042205c41894be1856a35225e3cbc709aa320a5e3c9a709b225b215cc29906420ae25cec33906bd2d3e1df8c7294872d7c28a8bc0939b112c5fc4679895619e2439c5bb0c8a158c6b48c2a8b0f161c43a8bed17de18e443985071d2e21ea2c3c5050a0621ec73e88728b0b16142c3807c928719144a146a787aa1a9a4e3c5e9079610824e2c3b5077e105a4dfc4f509f625024ddc0371b4d03de07b8013037526be21783fe9347199415286428f27196c3c9498f809236fa4b9c4f909fe26da4a3c4e317dd107620e8c99135d245e0958d04883b14144e6833b08390cde19b844891c30c8c108832d1137176c31148458b7a395a421c4d718551c161ef8780883b1a9432f841c8daf36541c246b1816a32cc67246a78bd21082224c6bb0d5d107635889cc86eb0f2c20e40998132268c1ba84e317d90dd604c844d13450be636b83128133026428289c681330cec04c40fb867638e2013c4490b7a226c2dd89730b660dd44df89c7004e251c07d89170c920be472180ad11c216bc1968d7709a2318207dc845108603ea224c449004e3a744a34449938e1c144e384490bb226ec2ed88e106ea33e44df444986ea26fc4e38027128e188c109821111c2226c22487a917a230fc4c74449804e251c108889b042623846a9844886eb271c1ba89c51135188e35386230c522f9a4e2c027128e27143dc86d31b9237324e2c027128e0c8c10885d50b6a1c14311cc310c461a9a1bac9c70b6a009c4a38cf7122e372419086490f5230945e8837511c1263e71a89ba8e0b009c19789468d6716d434b46ad85323592224cd5d122d0dd671a89bb065e30fa14ec6b3180505262da8c64804f0c64013814913450266358865d131d009e04c89730a0a271c5fa89c5066e21144218141028a0aa401483cd004e0a7427780971d42173444d8b9d064a245c5e385a506ea1012013c2a90b9a211442184d1089e0dcc23a8107004d0a765fa89c5066e3a842e6889b08920c9448b829d09de290c0a98be088932e740ab8a3e813314144e38bf5138a0cdc75085cd07ba135c0a280991d4a053c0ab8cc3169e05f454740998a0a271c19b8bf5138a135c1548843108a05040a28ea10b9a226c04c8b9d064a3a8c48b40998b9a226c04c8505138e0cdc5fa89c509ae0aa44218845028a0f2409e8ea102a205542278d6316822b1c08d81970e0a1bd407c80f50d5a11246134d638b9a226c1928d629d4b0cdc1548bf5138a3a842e6889b108a210c51f8325089e358e6b189169d47041c014844f06ee11d2750cea1067f17a419f4ea1938e342419888e09d3f0ddc6f64dff8d1e37fa2c5c33904d6325408582fd05b9071e2c58e5f038e1a5a74ec3211b9b33dc48b4d7186763732384c1a50e12345224ec64f093935b63268d6c8f6f17146b844df89be1eda74dc32f064630b2738ce710f79345e2ed8d169a230e4420b4c598242065c62c82ee998f1ed449c4cab9cc60e5c6638d11021a31024c7c4f90a06263a21fc43f1955343e07081131a1d1cbe386872e9d3309dc21485f69ba7083c1398dd29d2f1aec3544cb18c36168c20b49438c9a16d42b18cb08ec316d42a987610d2919f608b8d908ae3033405a44b7896e19f22acc5590ae124e64a18c991271) (ReplayFast.packedGroup 6 0x14044b28c2b0f522f445fd8d1711ae214c654893690a7194c190832f0d59214628289829093138c278844b09d62122426c5731c91212642484fb0a022692424c98909ee2642420ce6d08e120de10b8dce9067038c5f048318b6e1ddc6fa878085770c8415d482d88a60782187c633061d208e32f8e9690430eac40ec1251b2120561e4884309ae309a400c1f91c09022e04580ae872f0f0422241e18f6a30f40ff81e1072e198c2f28e091002123c731810d025a1f340138420902709cc6f846878d0e3a123edc7db17b51ffe3f583210ffd08d62dc82349023135c683480f81aa0a522bdc57b191d12de36282ff0cb612da11ac02b005e08d2405c0c103d631f46b148079b0a0adc38686f9080d009e0138b4e8b0b009c2c24805804e263a2c5c0270b1520060138caa863b009c18e47f7804e30ea1cac02707291fd60138dfc88b3009c22c47f3804e233a22dc02708b5110e01384428fe3009c63b47ed804e31c23f1c0271bc11f7e0138bca8287009c0a14095804e02523edc0271995115e0138456853f009c14f47d9804e32523ebc02719451f560138bf28fa3009c63747cd804e31021e6c0270799113e013844e8f97009c60747c7804e304a3e2c027181500a6013802880fb009c03e449d87d612723c7c3e714491e36117822b14291e16520822d16e51d8601383bf18d11d2e604818d02f62ba22c9c5b70b2517e602085f88573192415c470983d21c2239fc6450ec1101e08984068e7b038c6c346ed873a36ea131c0cf04c51b560f48dc08d9f1aec19e44558cbe35c21b4c45506d11aa63248d768d43192c5d24693804e0f0c1048c788cf3155c65245f9818e390a186c30d16a2064c53d430d82fe05f454842bb8da61cdc14c8d530b1e0c32053c5cb06fa2fac0d981c105763a24013837d08a2113c1e680a70809173e02180490831106e2cf85a30835171e07081131a8916ce5168b5907ce2d522c6c123024219ba2a5ca2107d22be22a3c22f1ac50c26013830889cf009c6d944e18cca188226eca3d149e19a452544c3823a0ad417743e383e2093c6e043cf86c60e741b74305805602e436742c38896196464442c18c9619444d4424784621bb2038c6590cf101be0a880eb1b4e35cc0468d0917de052a035c73d18ce1b543d984c50b1a1a6a01cc027008a321a01bc02709de041c1608d590c820a7a013c2c3004d00d62cf85ab048d00ce3248e5a804f0f3c2a585c7004e03ec42b885300d620146e4802701f6152c42985cf0fbe00cc3e882730bae1ec43bb85b2806700cc13886a08067009c07d806b100a0f3c2a588530b96009c2e388570b6a0c84037884d006e171c01388570c9200d401987c70d3900de3d887770b8e009c42b85b50b9e1f7c2eb8037007217d42b0854680df171c01388570b6a173c3ef85d7006600e46a987b10eee17dc2118427102a0f2c3c6406b804e152c07d88530b8e215c2da83cf0c92173c3ef85d700de01ac42683050fa201c440a8c6d084e1382182c5c7004e215c2da85cf0fbe175c5f487b10eee17dc2fa84270ac20c1440a406f804e173c3ef827104e61a843e8406b804e03ec019803900d6139c40a406b81f61734013854b10a6171c42b85b50d06173c3ef85d7079e01ac019803900de0a543e88325041e2fa44fe8b85146e0f8c3d844018b6a38b21e7c3cf004e0cec3fa43cf804e1fd41e786bb0fda36d427e87e2879f0f3c01386a90fe90f3e013865f0fe90abe5b587d71475009e2e382c3004e1fcc3a5873f0a9621441e785db0d4a1a142e7806b006a00dc03787cb10aa192c32384010f9a0a5410785b913ea2dac55b86c916ce1a4c15787910f1e137431a8785098620da200c0270f9621543a5854b10a20f3c2ed8033006e00e43e283670f7a172c3bb85470ac217d42fc85b70846204c6fb84008f8b009c3e247cb80d6152c2e7806f0f961d2c39f8035006e2adc5b382b305fe2d923a5c0270a9621443a583ce8e7f009c2a58851079e1cfc3a5c2710e951cfe39f802700661f5451d86a10f9a1f5e1188b868fab01ac2a585cf00de1f2a39fc54b0b9e01ac037873f0f97333c14a47c5865a1734400478d8ba2100239fc0270a9621441e7873f0e9709cc3a5473f804e0f3c39f88550c961a4c692878c8d27009c2a5869310a11d2e35087cc8e7f009c362873f109116ce01b80391c2e15242d98c628e7f009c01a80390e9613ec4114693806e00e42a48e170ac216cc686449d87d22e2a1e7c5cf004e171c3ed4305806e00e47004219864201b2038c033006e08646ba406d865a226a013c5cf006a00e439f802700e21ea45e8806d0faa202c27d88070e963404408406d89de01b2038c039006a009c24e806d09a2396c32280710e961cfc41683cf103a13ec4034071806e2fac408402780da134439f849d0b6a17bc34986a500d600cc01b803900e20f742228027084e0c143648b7714921f143d88cdf18da1a6c3f8823119a21f2a3e2c49d004e109c01c80370baa16d43ec4305804e12742ea806d09a213ec21385b50b9e00d401c874b0fae0c143f186491cb61ec43d4877717f617dc4d782730fee17343e247d98eee2ff42f940278e7e1a9401a80390fb2009c3a5880e903b1cfc407c50710391f6639f85cf0fb201b4268849d0c96191472d87fb9a4a1ea2036c73f00da00d401c873f0e96)))) (q (q (ReplayFast.packedGroup 6 0xd7230ec5bf0c392fce32d8dca92932fcc4a4832519012fce48c88f3064621a24a4c89d063e252217cc64905320be2567ce2d12712a760fb8d3095332a6454e4a438c6e18fc170459b8b36373452149f18c1a0a3c4f84a999532147453c46559932195243fc87f159e22023d3c32d0f4d264e2e886ab1892101410d821713252fb6226847091d30bfc36448c9919223a2279c4f30d91292e0928a4a97c314fc1204bcb85fa0bec03e439f873e36425e0c2110d0d238e4718bc09787085c0144bc196be144c5e14bbf8d1e310a4f8c0d70115238e285850f16b9232619789f087a3238c46284d511910a7e2e183d1053d2e162de821105f12b662f0842095830f0c1df861e94df0eec56046a986561aa252bc5e11961290e2e18e2093e30cc445d48e9929e0cac4744375879609941ba49e3948614342878b5a93b32e14537418d831229ca0c3c191032629920c0c181031a060c0c38a64831b29ac0c68ad883032a4457b8181162d26a64d789a902f2295a4ebc9d713c606244ec49d782e605f44eb47f39c8a1fca4f3c9e713c6062c4f84b6596de2d92552c64518590c76277831c8813102455249af827a26ba409c5b91025130e0f984c2976f0bec7504ba583d23462360c1e91a7d15ee360857a87a7160c5bf436987a60da25cbc4a718990a7e320829e90e7192462a46618ba621ca1cac66107292e2e5c4818b161d27a64f9817313d1279e0b9817f13cd2e160bc817d14c52aae594811d15552cee32286b2943f287c1168ada94530eb42b7473b986630d468645b38e7616ca2cfc59f0b4a09aa416cd7b197e0b7a39dca291059154639d8b3a899715442654b7f838a35025bdcb7b160305cc5804b7b9616061457440af894a152405780211b712dde0a9816e96df05f40bc8a64813b02fc04e4b6b89d614ca5b2cae9031e29ea5b1c0c101862e4252dc1f303da2d8a0cfc19f02f2296a580c17915b12b061df83fe94530fa41f28a28956f2adc5604ad1835616c255fc0bb017e286a471c4d909a62372463c8e311ae135c46349a59536292403f89a4956f2d9455f82b1156d2b3e2698894958f2b0c56885f1159d05be563816f14d605d456c416f82de05b453249a596022b3c4d28a489693174c49c4b2b96562d225b2cac1056e0acc5b24b6780f634f25acc2090f0d003600683eb1a892cae59585f116851aae2d186aa963f167c7254ac196ce2dfc15a8ac0955f23f447c84d511f52ab61598a2a95532c7c5548aad05622aba5aac1f314552d4e2da8d69169f19243594b3d8786315a002c3eb00092856596819115bd19f601e867c904f360450a88269567060c5834ab1894a35ea52bc17d14ad27d606383ad1019209e41389f514ce0634569400b95662ac2002c00b000a2cde01886dd0dd20fac6cf8011196d0016374800495672aac2f88ab28e772ca42f88b3c802b0acc00a43058e760c12590c04703f601f258fcb1f05660ad4590474b8e962a445a8817515ed292e0fb8a4a82970084011814a94fb031c53e4af9874a0dba3c3c0430f0d006600c80ae8e771bc439d4a1593ea28540bd817714ad2b1e5858a7b03022ba2553c043019601f253ec0bb153529b653e8ab485eb0ee417a419f94da063c56f419b8336067c03e4a85878612fa527c5b50c8a31ca17ac0d7149d005608e801505e929fe02483b100f920661d1881894fb2a9c0ba8a54949f00646004041808236aa07cc11b01f1292e1d78c1e947b36f40874a3781ae1112515c11d17d9166e2e1859a944b08f45704a2196f607ac5c04a1985660adc5b74a179a6e0f3a402c12d1009285656b8b0902ea29a24fac9f5030e05c40c18a5893eb209c0b7816d14c126be0b989a99352062459b49a994ce063c569469d8d3a2a1450b823114f92696685809a8f0b1e144d28a4d07ca291a4d2c3e707d22ee23c2cbb714920fac5e042af855e329c3c2499386e600a231dc63b0cf616042c1807c931f158c6b64135826a036c2734983842a23862e585b08c47084431148cf8b7a238244dc44b095211ca013c043004d06ae0d581c890af007c05a40f7823a0ad407b4853875e048c289804e8e4b00b439246ef8e921bba426c0ed1add01de03b8e5887df1d741f7482d96a60fac5154787819e01f22bac6550f0e15d44c941ff808e07fc03e47db819e0d723c6c43b086a01f23c3c5051c4501d603a807b05291d7e32c87868d3b1e3453f822d1431195627f84fd09f2262a28ac5150a262efa329c82d127118d619588b08bf704f46d1459196e22e5c15a8ac68abb1b1467d455187b20f6c014447b8c9e169c3ba875f0aa211ec33544f18b6e109c2fd445d80f23352173c2e70caa117432984e309e2327c2318639088e13bc27584d10fb6214c4d3896d128216ec67b89110c920c8414c869d0f621ebc3bb8dfb0c6a26b42c8884d1366109c2f985610a8615242cf855c90ab33dc47f48538a0619523edc65509d613c432989c909c613d44dc42e78c7219043ed833305cd21461d3836e8abb15742e58d7a88bb117432ac44b0ca613ac271898b09f2264a22ec65309d6138c327845d013213d44db445d8ca613ac271845d0aeb140c4d3445d8ca61174271865509ea15d44d6484990ce0c8c478465389fe194a2bac5751841194e67b884909c6112c32084ef09d6134442886530a02241a329c6530c92) (ReplayFast.packedGroup 6 0x258c4ac8b35001a2bb40c78a8712be2b0c070819117120d145c08d7304ce2de408b8a210496053c51d80f50de61bf437f86e10e86320c0ea8479090613f4281854d171e136c3d0840f093902ce1688e9c801b02cc5c880db12b62b0c09486f1029e01bc0a88a3b150e2e5405c872d07360efc1dc83b317262e345c7811f00191cb65c3804500fa2f2c0f38aad17011bc60598b9112b62b0c378811f023a2e4c5c083bf12ad1bc64ad8ac3161e038c0598b910de22e04396895781662e4406d804517951cb656183b907662e345c786fb942e03d2378cb0f0e5a1bec398895b15861bc45c3472d92b6346c56140b38e5a256c56181950ef22e045c380b3161e1cf437d87310de11cb65c580b3829e28ec4ad8ac300de05445438b95170e3714374872d01662e04378c11d12ad02ce0378a87029e28ec0a88b951b8a1b94378807f01860b340598c0492af0ba4159835912ae0bba059cb7904aa02ca355cb1f0d56260a4adcaa512b60b441ac495b954a2e044ff814d01ce04a461d8d6f1832056474e815b05aa28ec5c98b9516f2288401f8b37150e25744ad8b63081e112c247495d87560e844ae8b90966f0624587495b824a27fc59b895a989302e40158c931b8930ee1ac8aa5829a2c3c165818b1711293e09684a71a092406480850712211da61e081fe8e0f1c1c175876892c705445ca46f787d210ac37b80f492c334746e2495f830a0534587495d881e2e3a4acc95902f22bb24acc17d02e605fc5438b0f12b22e224adc465171925660ca82cb1875255e16a8a208f8b16fc045449384161f12085c10b0cca12b424942ab85560504657452d887214b2492c3c31d0201f209dc103027523de25c84b50fa1216e190832310b521b667b886c909313ac298471f8e3e2124192832110e91c7e49f8895063e243a119c5bd18921c7c1194491808a1242461ce81040a056412046cf9afa340a35bc37d09de32ea32cc5d3149d157632c855d12c21afc2ae8c0312c1157667b86b712ba16d44ab892511ee15744b186591c5a1b3c46146b78aba258c32c86b719e1255e2ae8963066e196243ec6450c96386a2aecc5712ba17542da8659034225644ab8925065e188c036887d11860ce471a855d12b6257c3288aa492af38ec4ab495998c624942e6887d064a2562631cc5712ba17541978623064221f415f88f698af315c4abc50512ad315e732865898ab13ac297495999ee23da32cc95901f613fc4b146218cb21882595c2f7165531361a8834f0e9531262de8696988733dc42d4bc384362f0a2d4c3c30b52271261dc35b19ca0d82619cc3b16f5299e61987e38a0a141c4c247cd96a205e457b475f8ebe299a2bec7cd1a2200a22b9c6c70b7e323c2b987350afa1f8a343c5610ac6331a318c21319ea18c43434c3b99662d92312ce2516c901c60388c9d0416189261ac5631ced1e362da8e76860716f42dd888886030c04181878c862b084c18a4c0b8b1a203230bc5a50b56185a56bcad7181530ce4d98503133130ae65c8dae984b1cbc2614c1782fe30fa605c99f0a0626e25cec28917392b463228e5b0f5e1dd43d887770b6a250c39f86611be6380c01f81eb08522b425b6c3c90b6a1a0c72d881519c21ec2584c64d15a9263e4c7893895a304945684ad78a0a39a256ac5d31ca92b4e697893894d330ec0b9817915a9299e5b68ad302f22b5a336c64b0cd91d7e0bf8ad2831b06340c5817f0326299a0c6c75f031a2c223afc17302fa29a2312c75f19390be619082f88bb7176c312487f8a1221fa3f9c6410fe52db60b98c0a918f025c615480b8056202a057cbe5015d19e61db867887a30f4446346238b7a188a07bc1f301ed20ce0f98832968b13bc5984b43803e2b823f6c0dd077e1fb2599c11d18692cc6034806308892cae60b8d5505ba198c70e4b2585ee355258ec11702422ba2577c44f08e128866198a2095c7036414a4ab385ba33640f2417195de05c45598ae282e305dc0b88ad495df2d04577816d162504ee256813a963707d40f88b6c8ebf1d7c03882c3076e00e2020c1ef00812b3601680311599226e55f8c2b145d224e1dc889a878b12a41c583c48e47224c13988da8e2f1c5c39142598bb6096233fc659095619fa2abc55718492b1628c8e7a95730f9c63a490392062d122a8cb1b164a07a458e400b96561544159800a894719a425144b3966219a459944b1896612c403e4a1994322ae41588ac495b308140e44ad18756013a481c5130a222d0a3d3c2050b922b422c0c581094a0eec33f462f8086012456c462d8c8a192448142378b7209cc10782368c4b084c196862c862318941884579827a1e9a1c6c57907191666322866a862318bc31586310b321312187c30f06210f6e2e4837d1bd909be1ed83d904de00a2344cbab08fe2bca2ccc6890b31293e2b18a4e871b0e3470843fd8b520ff2620c4bd09761f62182c03b060916a62d185a90c2d30ee583818515c52b4e6058b0903222b4a61ac02d19a61cf2619c1ed03ea2de2615cabf017229ea613cb7f14fd303e10181c88a2b309c28a8c0e984f14545ae457f8afe15f403e4c1f8102020c50d43998f960e62609c3bd03fd184e1448ddc872f03743098396981f14445ad4c0b830a062c57249f1944a08f40108de48c0b18144f84c0999ae15d25fec3570c160d6a474c35711d2)) (q (ReplayFast.packedGroup 6 0x2f2a240c00513250a7e002829e88fb00143f9445b800a132a0cdc00503351166002863a88af00146e6444f800a1d82053c005014d00de0028036888b00143494443800a139a208c0050b090f9e002858a87ab00143fb43cd800a1fd21d9c00508b10e5e002845a86db00142214363800a1042184c0050fbd050e0028142812b001404a42b7800a30e2123c00508ad07a600287d8839f00143ea41a7800a1f42098c005079902ce002844e80fb00140984029800a00a2034c00500f9019e002830880cb146428b8a74809319142da86950f5e1dd43d887770efa14e42e985630e7e250c3268df31c06012400c85f3024a0f1c6f187810dc209340d381ce8093174c2b18ad51ad617ca022cd691b2500760bc8a72800b001428280050a0e007464c8005072e0124022881e809300140248c990a0220ba031ccf7008d012627d8004808b13dc40d40438c96071a00ec1e917fe206a002c5cf00860114002801d0a4614ac031804913b1018e00e842f0b9d01260328005003a205c024883d09ae091a024cbff003b00742e780490862019a024c04900ca213c2e78045166218bc1ea883d09ea365c414401d800a1b0c2e7806300d2111400e8cf700ae0f6a033c065000a173c031806909e61112032c0050d761ae4059400580ce0adc021800500ca173c0228529031e2c0a033c06509d6126c0d0853080cb0db471383630d1a173c03180690bd20194033844480cb012402186a7180e01942e0884b104a13d441c4065980e01943468049008617a4353882f0766019c3cb43b38092207c02283b31609019660380650092010c35384f9103501960328045160a01241d9c4831779019623c85cf00ca0ecc3d28d948767012402283b315fa11f458143b3890601242858bba86db0db44148397809201146cb436d993220f427a884e86c72d142e742b7808601145b242478d7e21620f4c4a7092107261ea84c702a2133a0cac64b1ace0d9a0b7cb5102e62c5a084c44b03c1019e1e58cf700ae019a059c0430092173c4e38b3080cf2f943d38bea80af02b42778e74808f011c64c890c808f1414490804719e1013e1bb8542808f326448680471932243435d84f90131011e282892080830b64059401b967e05cc588401983ea07dc2fa4005951a006453d801b029e00145448045068a060200dc01914f6012454a804715060114532801d00ce013450d802b003605340ad8a6b1542307c072804115260e741b183eb009e0db43a387450d961ba40d2809f1a522a02027ca1b003229ec00d815b1542010454983eb029a29ac60f80051512011c54182ad057a091c5404041808a299400c8a7b003605345358a1b000a2a240248a95008e2a0c026849508d62a7c08c834f001a08bc405401b9436006453d80051512011c541804514ca29540278a8100360104060834f0019013e118880680372a4c0228a650226038402486fb152900660248a95008e2a0c00e8067032a006c00c8a810392089c0278a1b157e042452a816b00822a4c1b1816f03de07ac02b8aa3001a0f741f38a9b093a0e5c28f8a9e82df012454a8a93073a011463d8a648083011c541853f154607bc02041098056019c00e81c9044e0114532811500922a540238a83009a0424549853f08da11ac5518aa1153e07bc2408ac48213012454a8495005601341b183cf0dc61d1436c86e900a6015c53583eb02aa2a82027c01b00322a04033801d0392011c541804514ca08f400681eb018a04240278a54821301145328049152a01046468a928083012454a804514ca14fc40c8aa280330114532811500922a540238a8300ca019c01781e900322a4c020810914aa201c15b82270df20bd42fc8a9a82130114532804f82a6255a020c0191526011c54181e9005e0114532811500922a540268a1b157e08c44038a5508da12542358aa1153e120428c804e8033011c54181e9005e0114532811500922a54026839d0032286c55f82310f3e1b6440383eb0dce2954550873302aa29aa00cc01914aa054c0ca804502dd00660238a83008a29940248a9500ca018c0338069100e089c00c83dd0b8d006e0248a95008e2a0c0228a6500ca018c0338069020e29540208abf018a29f4006801b1502201c11382f50212006200dc049152a011453280650036019c11e8a2505ea04261ee85c715250106156804514ca041c52a84070df21d34016811500922a540238a8300822a8c08483b28a8f14fc5494109855a0114532810714aa101c37c870d008e36245414005808a29943a58109000a1bc452a4495873a0e84549846b153d001608381090e96011c0228a8303da299408b82e900922a543f282dd0cca112c24a846b08d22a4c550839d0a8e286c00280c1118e0d240064547808a05645bb410985d2007403382ad1afe2a040e48109047a2a341598a5502b20d82084c1090f422952084ca1b0e960114532811712b229ec0a68a8d14d6039408487010dce151c0c1800d06922a424acc04516dd255e0b68a6a8f430acc546474b808a2994024848315291cb639582ee8de3343c641449d83ce12740f58a89001a0f0406e803906861d2a24ec3a103da01344638a7b023600ac36c86e318b61be46ce83b3950214fc1e78a92856f0adc20341d58756049436d40b98bc2122a006c959166a003457680b9030a2c3a05cc959166a) (q (ReplayFast.packedGroup 6 0x3dc095804b141627dc360822700b60eac1d78a09141e025410589fd05ea08b44ea405b8a7a14e404389fb03a61c5438589f70d8203dc08a871b0ec61c4c4ef802d021a2814095803f004a1b6c05b8457141e15b413d805a822b043450280f7059e0b1c4e98464821b03dc1658a030256021c4fd804b141614f429d8539074e04344ef80e705b607bc0f58a0f13fa0dbc3a787470e261d4c0eb825513b62d641db8a07070a11e4087410d8096282c1d380f70596280c04389fb004a14f429c81190e9e1d4438986fd03a6075c0f5824b04aa27f44ed80cf1966043207bc08713f6012c505853d0a7228040f681d30e2a1b8c08a80f714090456500808713f607b429e853903a61c5438581d513be09244fb804b14161c6c3b181bb0229092629e824883ab012c5058a010a7a14e404389fb03da074c38d87630376283c37087030e2a1b9c09382db140a0ef42368a0d06d627bc0a6815913ca275401581d5041208144fe8d6513ed075629e8539010e27ec0f681d30e2600fc0258a0b00d21fc405b81d514110dae01285191cae065c4fe80b705e7082415b42db8a7a14e404389fb03a61c54371804b05a7282c07bc53b10a1021e4e982d305b6021c0938643089636ba043c2cd14020b6c169804b1416277c043872b0efe03dc50281bb141e14fc26189f6837714e433481f7075e15ba07bc04b059a0b4c16d8cff010e1d544ef8a011416274c29d853906d60e9c1b7874f0ea21c3c37e80f713ee2ac464d867902370e0c503408793be280450589d30a761bd438586e301ee27dc0d486430166021c4288a04810f112c4ef8a0b08c6377c4f28da7010e05aa08cc53b06dd01461c48a068097274c02889ef0096117c6d6817f1405045629f8a0e809701444f7804b13be14f429c8a0502320b344fd81150235046608c8a008237074c38a86f50dc6366c1e789e5140e121c6cc4119940a06ec08c804b13a614f429c8475023604b4012853b0e2a1b843718729079e2be41b782f3140e28241d48667090e147c5428a0e8233274c0f68118837703bc2428dee822b07ac02dc9fd06a22842028c04b13be00944e9853d00b6283c22289fd022a1d440288a0508be14fc69089f71636280415a81bb0e5e303208ac05b141e012c4ef89d30dfa1c441cc89e51b4e121408a8a050a7e34844fb80f7140104560758d23140e369c23c853b0a7201441ce86d680b7045402589df06e2281402887470ea21bf41cc875313ca016c6d34399804a346a1b8c9d30a7a14e422f8d21140207dc08dc1d30233347c4fd41158096277c01289d30e2a1c6c37a870b0dc61d240288a0508be348450080f713ee14fc507805b1b4e043668d89e480b714ec29c8479090e281c1d1838480a304b429d836f06e22be41e7839b07520f745048a07141e14a406d840d090e104469a404b80b6012c50089d303da01444fd405b81ce274c29e853908d6281402889fb03a61c5437183cf1a46281a028c2d305b63a72025c9d31b4900964e9802513de046c0918121022a277c5058a011b4a2782012c05500b614f429c80251416047c08c812513be2784500814d058e0b3416789e513f6074c38a86e713a6056c0ac8a0d13aa02046cf84651409009601289e10226277c02a8051009614f429d815b029a056450689e513aa039404086cb0dca367c2358a0481bf05644ea4083829a2792012c0510096016c29e853b0a7200944ed810d01be03ac07389e513be020c08e86cd14021c5416681d313f5043602e805b0222274c29e853b0a7235bc6918c1908f2281c1c287590e26074c086402580ba016c08889d30a7614e406680251ade348c60c8479140e0e143ac87130b9e04364fd82cd05a6280474e811d13bd009602e805b022214f429d8539004a043442b80e70496277c08e8a01059a0b3c4fd81d10e361d241c18a07076a124c1cc45cf8a7a14e40e9457d843e15f21c9c0c7000508866a682210725146e1978622802f005c6c1406580ca2a5c28d8a768b830b7465c82de8abf1414480431b844a051418d44e58c92191403141d983b2326445b41d983b222d40f084f511710a7625a806883c3076445a8bff0a0622da0ecc1d91182078414e88be83b3173c0ec41e18b9e22e42af88bb0b6a1704322844b09ca22dc26a86950f621ebc3be877509ee23042f581e1169117ae32e81e1131d13962f584e5116517ae2e788b90b82157c45d84d9084e198432945e995a2332449c45cf8b9e2ffc28288b68b9f39f446045c789d61dc22afc55f117206843638c528abf13fc2af88c08b8322f425b88bd066a23040ecc4ff117106c60e0883703620764614459b8a0a2592266c2411a5a053c266458b8bd6059a2c2c217054a381c12144558d9e11522bfc65110e50736328832d1c3e1ef43bb877d0b6a086432285631612154c6f981950d42073413b83a110390d8e0cc83628afb1a445ed831906662734080822318562caa292c6470c962112048c5ab0b4a0344048444f825a113a1e6c12d14790e4e5e48de907260f32291c5230a4a148462a443f86ee00a20cdc6c7033610fa2b9c21305f1001600289248a57001447b431d800a0c72285c005178513ce002857c89cf00142b94301800a0c02267c0050fd904d600281348997001457744b1800a12c2263c00518811276002857e892b00142cd4491800a) (ReplayFast.packedGroup 6 0x142c2e58414800f0eac0378b4b018e144c52083e9175a11b45648da9000e05fc08a810c80ff000c5d1807180de00465a5840f02fa2a32001c06f1696034c5d581230a2601c423c837f074212843b287670ea61b9c3768381174200440718ba700fe000c161809880ff2d2c1ee83f5013a2902001c0e3174e11e40698bab074201bc5a581230a2612843b287530dda2e841c3876b00fe000c06280bf01762e1c5208087151901fe0f3856700fe06ec5d7800d0a7e07c45b940e388f2034c5d583a100de2d2c091851309421d943a983870a9a1bb45d0876b0eae0dfc60a8a13018e0e4c21681e70aca17bc5d7862117b1034e0378b4b090a1224509864302fe03da066c06f18bd01c6629806f80de053458a80d3175601c45d383ab0a22056c0ac8bad14820fa43ad406f81a62eac564811f00e22e9c1d58511019a11e425087670dce038c58a814f00de05445208a8d1b8a2eb2071cbab159211e45d383ab0a223632038c0f3162a03340698129089601c40738c190312123c2078a8c80e3036c066807101e62c540d0847901a62eac0948ac91126047c071806903ce03bc07a81190df205742778da3148210346038973034e127c006871901822a34001840f1745046606d8c8509de0ebc206849d175d03be0778ac881e70334069814d02a2336a077c0f319b503360d080cc81a7068406684870232053c58a80d30832360419c818b173d034e06684850232034c0a78b1501de2b2450983bf0fe21244099411981de2b2406684851426046c58a8119174e0efc3f882fb02672e644198b73040236b41ac411982362c545208081019a121c5d1847902322e8437686ef1b6d046608c84671759046e08c81511759046652080ef09a205a40778ac9019a121c5d18489142601bc5468193173e0b2c16882d506922e645be800d144204741288305073a34ac5d040ef942601040a68b9f03162c52066c129021e369c58a80ef0232033442b833d039215d208cc189151904561658b9e80ff2e640f9807e821b2d2c0168123101a2e645a58123032e1c1c07c407f80fe2dca07bc2d1173d037e04280cb016a330c2e580de81cb05e457940df99860854509840a810f330c5098083847208fc205407f973207dc29f8bae80c30eb41d58baf088a2eaa028c3c1086601a2025c5c906fa35e45f283cb09de32d42028c5d01ae0f042c48069097a3a3a01ec6e70efd00962f7845c802f021c4f7801713aa053c07b401780c2282c04189df01be045402589e101c2046401e80250a7a14ec29c8d27002e1bcc03f875313b6103c028406181be046c4ed80d1021a281c07289d50096278404189df01c204640308a05077200f429e853b0a72120c1c487550eb21b34389808102f227940c889ef1c4a280c09b824b04ce01a43b789fa8237043450380e513aa012c4f0808313be038408c80df00c2281401e853d0a7614e403f86d10d9a1c4c3aa811b0706021c507805f13de074c09b80db182627ea086c04b13c2037c207818f13b5039602589e10106277c0708061140a037c1dc802513a60fd406b810d146e02e43e280a30b8a03d407286f3141e1d4c08d8a0704761512086c0df0a52043208dc3a30235039606f8061140a300411380d70106277c02589e10a7e27dc072870d0df2101c15a8a010272110a072c08313be14f43608d4f13f61f1c5004083821a03940414119805a00ac4ef89d502b2043604389ee81bf012c4f080df02f227ba06fc0df01ef2794072c04b030a278206fc11901be282c0308a0508ce283402589e1029a277c07081370776282401e80250a7a14e4061896101ea276c37980cd1ae61b84034824b03ce074436f89fb075a304c50740df8096278404389ef01be0384072808313bd037e504808713de045407b89e501be277c012814f13aa04340a88a0c821b030c1d585170ded03de02589e10306280c1a68a1081bf03dc06f83ab004a145c0868e8681bf00b401580df13bd04660a789d4822b012c23f89e080c3018416980610a760dbc0998a09077e021c4f7813701b601a40f3811513be0ea41ce8119141e281c38a813513761c2c500824913ed04ce030853b15f10456030853b022a283c1d4836e822b018429d836f026614f402f83a5073a2824503809513fa021c4f7811901b61c544dd870b13ee06e411680de810f012c0bc89e080c304544f78061074a0e745048a07009627840ba808680c304544f787510062018208dc53b0a720e0a030c04b13c200f4012816d02ea05dc4f289db140633944fe80c500c207d40f58a01059227ea08cc539074e0e941d4839d141628245078a07026e036c3b489bb13f62e944fb41158ea21bf402589e1022a349c4ef41158e8e00c4086c04b13c200f429e853b02b205344ea89e50102039436540f782b62832043c40f13b5016e04282628097021c4fd80f702560b2c501810d140a012c0f381ef03d6283c4fe82b701b2033c08c89ee809704544ef802d021a281407b812b010e27ec01f804b1416009429e853b0a72074c38d87130e92016c101817b13fa06ec50483ab0db602dc53f811a83770ee406e803882f703dc02d82030a7a14e404389fb03a61b8408a89df005a043450282cb140600fc0258a0b004a378c50483b90fe200e44f780d1023305ec4ed405b8a7a14e404389fb03a61c54385810d140a))))) (q (q (q (ReplayFast.packedGroup 6 0xc643bd82a90b5e08940a0811500520e4421041d5867233aa0e8c369005105ee17b817a81e3190415280f10765030e056816702d200d407e80c2839302cc1ea810301fa07220d8c2170361072601480b306ee11bc6bc829c83630a940d841bb832205fc574406b8d321a6c31386290b1e01ac18941b9820e339c173847681b70f0406d8068835f175c74c40458b6a01120d4c37307fd060e6c0825f0506060a0c2c3510a65021611e8201101e181430683f50a85020e0428207030a065c0418ae0832f0fe41f880ad04ca0a520c2c4310c09060e6ec8cc2830304e433b8a8482f70ce4066405180a2325a0bbc323000502e62fe86070b61013e0278028806300b40178031159a2aec29f8be5005a00bc0188abb159a14fc2a08cf7005628744f881770c3e02e430c4177805a00bc0188abb00562874566883f091614fc5634031805e00ac0bb8a330062291c0bd853f08d61a0426e809882ef041c0bb417b820e05ec0bbc7eb0062057c0a980fd00061a2c0bb884717721ffc1928d4b0f920ddc051802882f700ac0188a4708da29340178a33057a05de3f580030d16211c3ff832506121f24415831d09ae20220a5c175150104d61528e468267064c0c88a628253063c547411f84d231ac135411b86a6000a08cc215048a16843554115811a389468880288227294c0be817914a104362e183bb07860ff2085cc61178e2fd44c040f7895a12a40d340f58a0e1572060c0c901822922079c6c9000503860708a6701e615d421c81a116d503864c58575021603dc0d08ad701ea13ac5b585310876043408a892d064203841808d591d06044a08acced0556044e6f78c32821b15d408580f715ae068407a8b6b087610bc275898b0baa03bc3eb83250a3635f4070892d043e30ca085c0f715ae03d400140f789d215d207ac98b01e6299c2ea85750d8a261c3258cf701c221cc496898b1a12173446680ef06621492079c6c70ae903be07785050a0e222a077c8970a06223a032c065153103b6662804a81cf35f4682816081cb0c8400140e386520332070c6a50abd037e1a18c4c818702b406140a18542028204ec07b013901fe0fc807e81b315ec27340d38b2e0c42048c5ad01210346225810a819b0d6401a835a818b049425140c389de1202050c4ef053d027e4f18948810f12ec25e8068806b0d54678834f006a0d245db80d9033201a4043809f06920d3c1aa8035176e066406c806905ba290c06c818104c2362c05a85e5071a0f5c04788e115c5027e0a68151108102061548d091565014e1bd849d1c9100d667b803501020d5400180c3019a034201accf70252073c147828b0502020401a83550006030c066834f069209c402984ff09a2027c0508b17018a248c09f84d912222fdc47f40c581422c5c5cd832105660ac409f8acb16ea26e4073807f08b6306415282de8143038406f409f92aa136426a892b179a2502029c22700a6027c06f88c901c207644aa85d70b6a00cc3d887771cf217dc49584230ba202b41bc8e18810300d40d083550006030c066834f069233dc4a4822705020a3c04080e3013f031c029cb9b17662c5c0ad815d1596291439e82b31c661be437580528103068406180cd006a0a04147808119ee038a040c129039e0a0411384d1034203641aa80cd069e0d2406281591afa11e41cd80c7095232745cd8b17148a2ec404c8081024a12840508767012a0bcc3738785013d0316140834f06920d540b4823d018e031201ac129019a0d3c1a4814d1a06034c140828b006a073a071c8e51392246c4e18401129500d60948cb901c604a465c8da7006a39340a5403581b205440a7814d03ca0e3c254807f08ee00d4179855a81c705440a682df0c822102070c32b064223ba06fc63511e9034e1aa8003018603340d0814d1a062524068c4ff1151033609480d9069e0d2415483191a122f741518da719720b7c0fd8b211c5617740f240c7865e0cc40ec40c595962e6c5ba8833162d030e1aa8c0281432e6c5d88669176902761bd8db90a91021e31e86410c72112c42682e080ff20040d4837b0aee36e2037ca190b2101861e181fe800f06bc2ab4003813a001c0018688800f001c0d0801180062bcc037800315e600440628087174e000c579807f159203840898a131ae6053c19e8a410bda030c0a880f5175a1be437e83e90a1a1d5c37587430142300c21584db1a8e38341138c9900c214145d18baf19ee0abc63084130f4d03160018c50810f021c23c809d80062bcc03f8ac901c2044c07a86f30dfe320a043c00315e600441df8d3519321e942ba407f8006001c579814d00df061458a401182f22d2a003cb4b01ca000e0018d7d00de317c0378b4b02e62c540038003002214d464c8e93062e15d2008c00700de21240688007000601bc00884e309de037c0b08e9300e33424659401188ee30240b58d3b1836122a003c00300de2d2c0b98d991629000e0038ba100fe2e9c0378b4b01a62eac2898123018e11e463a83e5175a000c0ab81731629000e0378b4b01a62eac289812308f2001c5d080031746290405f8ab900e22e9a003c003174601bc5a580d31756144c23c800707ba021c0088ba6810f048c0638c74800f000c5d18365091a01bc5a580d31756048c2898479142603b403f8ba7018e0eac63a84a10ece033437a80071986) (ReplayFast.packedGroup 6 0xb7e1918b8485b7138c60442a5834231fa14dc1a71c1d04a60948af4837706ec3e6427b869e0d6c26b889084830c5c26b84d9120d08de21b8e8a8467219c26b88648203041c271844d1082355c14d81010fd21e4c25f4223953e147454d420f8b1a27d20f8c2ab115a23cc48d88cf10d106d65ef8c6c8353173400b885f036a1c8c0d48879067e141445341a983520b820dac01705c2217c71d88790353100443640c38a460c0204bc1ed0cf9005e07d80c3041e175c13985b90bde06d4150868319ee011c1928b4f1c5a1ec44a9871d0eee2f6c18c82370bee0894111801701e6000c0a080971062108c0148523035225fa0dac1b50a0e029a0dac5b9036a07c416d8063063e13fc28285db01320b1c1e384de83e338ec28282c6836b0cc467b8047064a00f6342820f0bae09cc2dc8be90c921ec461682330e3a1c843bb862b0ca206d411b8259102617dc0f8803c818703ec47680c303b238ec0b9c50511b5030e07d88ed04f60a9201ecdc3007a28a2053c2df048224cc061899d014e05cc20e827b8baa146a0b9c2df014e030c4ce82411266233c4688cf9132a176428d40a7911a030c4ce8375048224cc16f80a7027a33dc189841d0b6a01b4468827b06720c040d0817286270b7c023862d048224cc061899d05be0dd4189855d0b7601b44688cf9132a17642bf431381862674120893306260cb467188d08627090449980c3133a0b7c14c8375038e19443b98994814f223467b8375048224cc16f80470c5a0a641c082f9062616ec39c8c670aba1c9c3d9869909a2029a1c0c2411266030c4ce82df008e0a6431683750b1e0cbc65e40c3848224cc16f80c3027a09ec35c841d0b6a0e0c67b8381008e15cc468438385be09ec35c841d0b6a030c09e82411266084417c8455008d0e0616f827b0d7210742da86bb0132030c09e868d048224cc4468cf719c60a0402386ab0aba372417c809709b2109c1f787b086eb090449982df06e70c8403140c39932261c27c80c284f7090449982df19ee094e0728046818732644c3824112660b7c04c86bb09d605dc09f888d1632030c26b855c8483090419f899c848313fc04c8337133a384c0f3423f92760a6448541bf8c4a2dea0dcc199033a014c24e8b7f00d10616054894c82d303ec49581690a0a249a0b4c0fb12562ffc27f892882b734d401a8ac0829b160c0df8544825f12945bf83d506f6040c03440b599820ddc0a1406f989e1b1436386bb12a6253c4958bff1282140c35d827b17fe250426b88030a1217a449a400580de041c0cc819d000a04ba037c06f02b62502037c06f04c224441a98003064a02d2037c19d122200d418c83330b9a0a8c65482a90d62053c0a6889711be2b6455b806f04a61a720adc261034206740cc891106421274079412f820e06640dc819d1d020ada07cc00304c233dc4888321064a250405ac5cd112d00860ce8020814b2bfc3c78afa8043068405280210cae05340ad8461099215d204ec97112ce135411f4021814a11ac09784bf150a041c1da8da1006a12942a4809d0a8635ec010841b0b3e02d2052c33b029a02866d18574812709043c282af1105017e120849b01f61e141578885030a22243228194802b017c1598015093e03e200ec18f003900de27785c3020e2f3c01b863f01420294300809302d10dc63638c7e86df0f0c09c806886d700d426640f397c603ca1b4cbe30e3d0d765f18ad686b72f8c43f435997c623a21aacbe312910d3e5f1888086932f8c1e8410b97c6042a18bcbe3155d0c465f188a8860b2f8c650430197c61b2217acbe311b90bce5f188ae85cf2f8c46942e197c6229216fcbe313350b6e5f1895085a72f8c4e042c997c6211a163cbe313690b0e5f1893e857b2f8c4c442b597c626aa155cbe312310a9e5f189c8854b2f8c47542a197c6274214fcbe312e90a765f188ee85072f8c4cf427b97c62552135cbe31395099e5f1899684cb2f8c4c0426397c6273a130cbe31371097e5f189b084ab2f8c491425197c6243a124cbe310dd08fe5f1897a84772f8c4b5419797c623f20c2cbe3110d060e5f1886082df2f8c44a414797c62272095cbe31141027e0a3845a811f05bc0bf818b1615020e5f1817313ce06343af8319011e33f41ae80cd019e08ec6c08c6b0106092411f8185013d023e71c89e7031a1d7c095816702c2148c0938d7d04760d5c0678183016a023c5f181611afa049c0b3823908d2305420a838b0c162d6470586c883072f8c14482850f0e1b241c582c2825738e44f3818d0ebe360463580cb0492330c0958165024e35f41288183050a1e1c0cb838b1a7109465f1835705fe12545cb86c882572f8c1e5852307ee0fec1ba841711d20d5c30d812b0925092610a8281023e0b341ab423f99d60d74661825f07e505ce0b9817f03162c1a0b9cb4102e62c4a11dc12b058e08e627080e684072f8c101422f897212d40e7422d8c06182c049422b97c6087c4e484fd133d087e5f184ff0a0e2642103c207043e28e41158a30843f08c41178b68840f2dc45c1822d147d080e4a484f90e3d07fe282890683f319ec3df806681b7066446180da83ef138c3c982a7054a116a0f8c20f0e3a20c411b41e78a0e141407041e18ac2158c0f041e58ac2158c697886a83c32b4c0f041639a0a35f40b141d78d0e204a08acd0917b6)) (q (ReplayFast.packedGroup 6 0xd441b784cf0c2e2f6a009c28f052600d400983510c1618443018d59020e2f3c01b82c50c7e06b4027808b045a0582009c00105ee0332007c40914ba0acc0894009895e2122000c00119ca0d2c01a89e9006a004c0008ce500b60b4408b40018002004c100834b006a0024007801b089e010400a80eb1a46106200ac013000208042278023002a1062011c001006a08f40b0401b803600d41a5802300260b5459381ed000600240c48b0b00562ab455a402b96ba04940268d7d024e054c23c8155113628bc5af88e3005631240628b5b012a2d82011c17d0011003e0be89f280130ce401a834b000229ec4ee800f0046006c00982d5150607b4090804d0402000c0048041089e005452a8a9b152a00b4159839e801300d453d89dd004607b4090804d04022a7c5568a55024e002450d802b0062037452f829500d2016455185ef07362a542a7805480632a7c53d804d153602941d5880c801300d453d89dd0046013410080d50012057c03480650a6e0e6c018880c8047226c0048a7c802b121c69186cf00463792007c01b069600d453d8121009a004c00082010006089c146823d1136286c01582d5150607b40078a95100a2a7c02c8a55056600543924059809a35f409384791376214c551400f80360d2c000801305aa2a0c0f6823d143600d444d822714f60484001800f14aa0acc026872507460e742a38aa2801f0d2c000823d143600ac01a889b044e006c53d812113ba01340098041024e0b5454f8a83074207b4007880d15460254052400f80562a746c786e9001d0156334855880270d2c19c803516ca033c619400994be0212000c01b0696000c01a800916460ac40008b551569000601a80090696006c009805900ba000451781531616016c0c48a7a80032c8c0f980030562000439640138136004a017c5ef101d004e00d80350696002459181f300060ac4017801306760d0c19c8333062202fc1188a2f00b6013453d80bb00aa364405882f310b6076202ac9f300aa047458e807b00822ad205dc0d5006a27cc1048a5f101e2d6c30485ff017a022c6c8881d017604445ae810d00d102fe0018b2303e60ac419482490f86030459380bf1a2a1c242b0870b0ca230fc39587bb05de0bc43ba81250b31030619c81f300060ac401782d5163a364405b8c32817f2d8459181f300060ac459380c31a2a1c24385854f0e562d5c17782f1163a32b42438d7c8177055c0af8b0b16662ad204dc3431aa9002600d80c10696000c009833b006a0ce41998b250622026c05b8059017e02ec619812103e60ac417787290dc20ca413882d5001208a40a381a50daa074c12c8c23182d026e00d81f30696000c15884ff18b1000638586e7056208c4000809a81830d2c060834b006a27e4168817d1502339402d811782c2049c11c40c195d605d40b68a8119ca2c32009c34b022e03040098ce51601004e060801b022e0a34145834b000600d40098137009a048401782b103e60bbc398810300d20e6c36d8b77157d004e060801b022e089c1a58003006a004a060c2d50036045c09082270696000c52d814b01822ab455d414b80360d2c52d8117051a0a2c1138003024e01a41cd800913f235f416884e08013048401782b105de1cac38581b71a2a00246c880bb017e051e541805b1469045e113801b0696000c1a1803513e62c8c15881f3022e0b4416a82d9164e030c74e8d1516ba1c2c092872c822f006c1a5803515d2045c59181f300060ac411382ef0e561c2c0de4013824204dc15881f305de1cac38581b700263524536413782962baa060c2b105de1cac37a870b0181030e5918b27156a2aa46128d14818306dc68a80131b0e2af200dc343069600d459f801b02fa339454440a5844629ea050ca1f15bd024e2f7830080e717bc0614071811a03ac15484f31a0a01cc038407f832e094426982aa80f72cfc5ae8a4b16c1017e2f084370b521452010c349028e042c1988206801b0684010805f004206840068d35026e06740348575072e32442d1814c801b008400681a1002212ec03d8301019901ee1da83bf078600d452b4021804200340d080111a6a1ad406640218022003401083bb078601ec2a484a51a06197c416400d8342003419d80a080bf138c2ba400d8042068400881511b4e003402f8d35077620ec41a82e280c30724052405f869a0044006819d1b4e04dc32d845905c5003619c819d026e01841a682d703f200840d0834d02a204dc6818d731b4e053c19480351a6a36540ad83bb14de01fc00682af012603044d285f100bd05ee27f86a2802306841a2835304a605ec105827b05ee00441838d35077600841848575089a138c1b588351076132403f8798860f38ec2ba427b860e09ea105c34506a61aba0bdc353067a0d4c129820b00220bfc69a83bb02f63424252830986aa13fc188427b833a021a129c19d095212420a3c35b04f6051a105c20b033a0dba0e4c54b07d60f9451141a999ee005c12982a0802f0a84363841d002e254c67b80470352100447641a9802e254c1508cf7008e0c8414c84e5038a229c5c28bff0351071614082150b9639ac12281c1038a13ac05480a3039106a609f89b6802f342436380c30342107415085b5061226dc47680170352175c453831d12fe135c2728e5b0a061ec40538777185e171a170c36d0a6d) (q (ReplayFast.packedGroup 6 0xe4410380ee80d30cfc4e68306806b0ccc16e81fb010100be009807f06bd008601089cd1b4d008668483330b9a0454017400786520084003801d00d20ca41548bdb044a0c64075802906ca00d2034c3291a1200842e68319005e0aa40758bdb044a0742017c161122e00ba01acbdb000e376a017c01306ad001e3bd831906523424712807117b616943bd8d090d223754010802f06520cfc06883191c4a01f465980b7055217342be80311b020ca4011817f0322001c50a80a115b62b742a8827f0e2e0f8a018cc0f1bca0d5a010c57d0b9a00c418c814f1a1235cc1518353006a00bc194833f1c7606640a0815100d2024c2e08d7b015604540108d6f025101a60cc831906522fcc08a8d048063342419480e3063615c40ad82a306320b3c1238da6805f06840188d090652020c0178c551c4a00742e689cd02c100be19480831a1201d40a5835706523424041814b005e0aa40fe817f032201a456e824f142901d61948a4f010500c61948030805f0ca40188329055200bc684833f00ea0d4c1a885cd0106051403b801d122e03ac166877b072901de194808317fe38940bf819100d21794664807115be09cc07740759a120ca403a86b103461f6a03ac1a1061900be0d08329005e0a8c70a402f8652033403f85cd1a120d5c03a80770a461a440ee8b210546198c01780dd026614ba0b0c9171a0a01dc1ab4147860a051a08fc2fd023d057e08182b682b7061c548818f15ed01862d9817900c1052e6ee801c80230044066407980f21a62048c0790d29008e2d585af0122105a00ec14b003a008c53041578ce2190a022c5d30ac601120a6c347068a0ce40df41339d3a05aa094c1330251052e00e817f032629620a3c2a7027713e413041378d8a06840044131802604741ab40278bda1994098848f0842126420b812d138a009c0ed83e6826317b41bf838b0aaa072c1f3412787a6172c2c0828106ae0d8c67941218672088206ac21501a900ae01581f680d7132c05980fd087e11ba016c215005900c60358030805717bc0154015802a00c202fc05f0061004e0098030823f0a6c018411d837200c208bc185006102e605c803081e717bc079410d9bce00c2021c043006101762f7805c815702ac01841078a5a00c2082cb9d006103fe3d5803081b3036401840f78c3a00c2078c49d0061035e3db803081ab2efc01840d18bde0d62062cac1006101de2f7807680eb17bc03a40c39c9200c2060ce67006102fe1b68030817b37ac01840bb8bde34ca052c735006102763c4803081371b0c01840958c1e00c2045c5e3006102262f08030810f16fc0184085887a00c203fc6c7006101f630d803080f7187c01840798c8a1924023406b80261b1c7304069939a0cfc03488d509fa23940328e1311bd0196282806480d3012c709817a80cb140c46a405d8b9606c200ac4b50029016e120807e803b064400e40558b6e06ba029c7ff05910146078847c80971a940f3404380f2014a01bc4d716d900c6018805b006e0c2c021850300962662018c06500b6010c018803700aa253c3d4813f0eda2fec27c89c3034213ac02884d70792140c18784c5133205fc0c98447094e171c53c86651ab9014602d8050806f01744118043006201a426b84c1006e0272034c043027e0194018806b0f521db45fd8503061e13e419484491b6a2632032c069104600c4032832119ee245427c804280d300c4032832100b6247a032c05b0086130402e804b14cd0176021850309f201744a284971319017619b8e7d1261016e282804280b30684152843b086a019c01c4055808600c44088051806e25f2021c051128e014402a8043139a24ea021ccf7061626cc018890b047e192419084ff065e268425b8043083901567148051993233dc02887e31365014619f890b006224ec1908055067611244d080510f522fec1a0878b11b10156018890b12760c8411f898500aa1074327864913660cbc0e34055896e0cd44d084ff136501460188bf9006e259a027c13d03ed01360d082f70071012e4e6894e80730d8400080cc806f00e401b8beb17ca08141be85c9079613bc0258057192e10146a885e5035618f4172403987962fac5f2820509de040c028403789de2fac0e18be5040a0df42e480371aa211dc31e8451016604c464b840501ae02240438c11167900de5f581c317ca081407f810502620142018cc9904be00c428284f904c639f4169402b86720a0401581188063099c64c850304bd00b608f81188057053c1ac401b80362d040c98a70802700d4015800100260d44047401588820dc2009c001019a1844301803517fa1854009802b002a03dc1478289052600b401881671b020632018c46d078900b6225816102ca13bc04584730c6e0ec424740138056004c1488293000200d40d3802d0072049c066861102c2059427789f11b8d00b60d38291052600b403e802b00020a2401a882702c100b600a8035027500ae00a8613046e03440d3402382fa2b9200dc17f15150056009801b1c4e14ac1478289006a0054011802b1bba0c24204402b806a00040414023825a36646be8e73004500561488001002a02046cc83188037389c00d84e309d615d2011c10f1686039a00dc28f05220a4c00080350036040c7138c090d8e0b8200dc7d708ee34ec1bc85df0336302200ac2910526) (ReplayFast.packedGroup 6 0xd5434b87a917f6086403486bd10b901a600e8081021a0174027805b0baa3744034857f113101a600e805d010204342da8649009e0ab4010805b06aa1a5c3d48bfb0d79010e02780210086013c282804f0102007408685b500ba1924156802100b60d5434b87a917f61af4448405b80ba020400e810d009e16d4010806900da016c49b821911ad01a607d801d00d20b6a036c65b05fe01b202ec01d00b633dc483806901f633dc02d82db120d016e282804f81f6017407d8081003a00844a5810d1b921ec4156804f134e16d432d82ff00b6239419c8dd1026a049c4de83db113e14e42e98bc10029016e07d801d0042252c02d8080809f03ec027805d99ee246a027c0fb003a043404080211296017444f8211009d017607d801d0cb60bfc02e88e500db0ce4093405d81f600844a58081057e246c00e805b8802043200ec0fb19ee007448d802112960a6404083210132191402d88e50022227c5f4821105be1ea409e8bfb19de368c4d3405b81f6008400e894b010233dc48d805b113e015c00a85bb1c59016e07d8021003a252c67b891b1c5e020200ecc9900b6020400e85bd0132191467b8021044e0d5434b87a917f61af40ff405b8042010e2828936803b026432580810c8a33dc01080710106015c00a85bb003a0764029804309a21fec34a40538b9601740e082170026090a021c02100e200740ec809919ee02040418057002a192c3228397126e1fec421401d8102008404c8cf700e2020c02b80150b76192c322806d0642014c00e87ef1c7a1eec3dc87750e6e1b4c04884d100b61a3c2268043039a017448986631abe190c22d82970af1010e3478013023a010c01c808d1a8639fc10b80b8811b023424d866b0ac2030c1bb846b02860592046cbed00d603f404f404385d2010c33781170936085c10d806a80db03ec0408021013233dc038808300ae00542dd864b01e62f5403687af0f5222b43938bd117f61ab4194813105d2010c15c80a903660272041c0fb03e221dc1aa869f10b901c607d8cf7004200441aa80f301061414448401181f60ce42e58281023239ac05181c1016601c404980d102b200440ae847080e30ce4038408b81f6051a038c0710261020e04380130672020c2d78215043a36c474f81428107022c34785b101fe0f640ef81431b45020607d8c99028d006e0a8801a80e718cc677406189b2015c00a40518642242200ece5d03b1003e040800d00a2023c00e834700e62974000819f03ea26a42938061001e28ac0894073811e003402880fb1b3235f44eb8165079a01ca00ec01d1b320632028c00d00a204b46cc80e70156020a028c08f00a2003407d808d0002033c010875f19663a44263828501d2024c039816b096a12e4553408d811e014400680fb015e19d41a3809300e600843af84b5011a162c0658490815f023c028800d01f60d5c2ba85210a4e02bc03080ab02d502be0b380ab86723602030c15502a611ac1ff8060811f003405580af1b320b2c04740af815600340dd808109d60534299408180a203ec2ba405181022ffc00680510ce6060401c40ab801a00e2028c68f0102138c2268c8b00a2055a040c0fb17fe138c049800d007233dc07d809316ce09b40c081391b2a12fc1dd80af0101018600a8061025a058a040c3ff010102865ff893c81031e1400a407d889604ba03bc2e70a020bd2015c6a50056087a03ac4ed0029010e021849080e30bf419c82150182045c02187ca805f03ec0148071050600bc28482da806303ec018407181f600a4018c947027500be27a8260805303ec153802917fe09842eb829d0ba609ac6238503050500a607d82a70052199407d80150b6e13ac67b84a708960954084848f04d60dfc25b82a10c8e158c584864d0b4e1df43c887a30342100a015cbff06b900a65ff80fb0506140c13040158052005407d8264802b008401580fb002a00a442a401582d200c4014807f03420054038830300ea00bc082832918ca232a03ac2fd01b101c603f81a1023e00e2018c1690b6a0a643248321034200a45ff896d027e12dc4bf8b3b08020b7c65e87b10f5e232c44483290eee1dd471a8e3712f100ae0108169005203ec018802b19ee23fc19080f2805705a401880290056222442a821100ea013e2da804f05f100ae0188075005601c203ac02912ee13e44b64071806200a40b488cb0656052442a4031805205a4018809b19ee039447f4031805200c44b6807109a239046044071805200c44b68169005225fc08088ff0d52232c03880d5111101c632283210d321ea45fd85fb199900c601484f912ed00a60108cf700622ffc014850511f100a60188bff00e205a40148321000601fc2da806d0a0a2312038c031034201c4362800901e901c6014816900ea0c84191807080eb00c403a8bff02d200a4282832f10fa25a203ac339034201fc0458013005e393c17d80bf01ed01c60188cf7038a2192018c169065e00c2034c4530d1e268c25584e3016a07da01ac5b5186900c627f80310aba05a4014810912de30fc3dc82bb11f61fa42cd40318a0213ec64c8964805300a427f829e80532ffc282823a804713fc27c80f880430c64348802117b61dec2d285af0046375c06f8034804700841998069055215f42e681a10062050418d802917b60a8c6548e3b000e0cfc00e80231b02)))) (q (q (ReplayFast.packedGroup 6 0x10600b8029066200ac3dc86d30d6600dc32587bb0eea1ef43bb87210e3a17542da8023034214245f4823504e6095c6e9881304b617dc0f780b10ac215a41078b2d13da1de45948d910966025c555804115bd01160148017066200ac3dc86d31cb613442da8023004201147168586808f14145ff8368808b00a400b833100561ee436986b3006e1ef43bb8045002e00a4198802b0f721b4c72d802319ee3a345ff8232808b0cc42da8d0d1cee1a840ca827704ea04941d58cf70f861f046c84037802e00a4010806b0a0a0dcc49e402b802e17540118c3106ce141c28280a717fe33241604017805216d40118021008a00ac05c80bf002e38b40268046805733dc0148645008a0084011803701be1acc3d887a90eee2f44015801517fe013c281805301aa07640eb80ca80a70f2426b86b30f522fec3d8813f17a6034c03980710b2a39ba027c045004200a42da80b300a638b405a4037804601d40228021005216d4011805b009e01bc01b8bff1992019405740378c8a16d42eb803680df00845ff8cc90175016e1138045004200a42da8683004614e42e9856300b601f40ec806f0f461e743bb86d31be617cc048824d0e0901be32281a11c060ba4037803880fb00fc2b185d30c8a01f406680b706422d3c5a986590f5e10a421281eb04fa1dd41768e0280fb174c32285b5006f38b4109803717fe02ca01bc13f006d016e2b185d30a72011401080290b6a1a0c01185530e7e169c26b87910be60f7c5ff859d016a084c057404f81a22b3c0464045804200a42da802303420ce403e8645008a38d4671828103aa00b400a83570a46072c17482f7059a1e6c0468939064205c409e8bf117fe027c26b819115e101160148023004201f4322824b0056005467b80df0d661ec43d787a90efa1dd45fd80930116036402780830146016c3268563008a196470185990852109409282eb04f9028e5ff8c3d00d2140c02e408b802a33dc322802101be1acc3d8877d0f522fec04987af0eea028c0458d2f0aee031c108807317fe191419c8c3d001e13ac055864f024237a40f48103189501ce09f80731029031e5ff8c3d017702d428180ca81470054322802101be1acc3d8877d0f522fec04987af0eea0ce40d085090a7219342e98563008a19647018599084609c413c849b18fe09a42758cc300de10a473783df07c228b45f38c588127008406f81cb03c6154c02d808b811a24e4666813f17fe027a03ec0e5017100ae62780228053008c284802b189e00a2015c023005614145ff82c680d72ffc011402b80462ffc67b850500d6158c2b08093065e0d9c3dc87370056022c01181a102de094415a8e3505ea0c5409e816702ca02a46c080a300fa35f2051c1a1135d01ae0118093065e33dc05d8bff06ce1ee439b87bd0eee1eec04585d50d0a068427680150b6e343413880c708f2003c067863104a2191c14c83150d4211ec09e82e9056a059c0b28663014635f42e5858500d5033e05d801f99ee007a063c093065e0d9c3de87770176008c27680150b6e39dc2118cf717fe1ee439b85d50342031c318801e818f171c15e40bb99ee024c015802303420924323829901762ffc0b740bb865e0d9c3dc87370f761dd43de87770baa33d43ca8183041a163c19c85e71c6e04aa049c0230042024a04ecb4d0cd22ce2015c021004600ac19780938a0a03d2015c023004214140158bff19ba0b0c7288250811713ac011c0930036008c04e8c990042006c27e84ff09f2024c07080dd0116001432285b50f6a027c2e98563036a2f1400a850d00ae011467b8202813b006c27f84f901260274471849b001e04245f7809f007203740458563128602ec2878b60813b006c049802389c6008a03bccf70165014e46d80af018e0d9a00fc0210022014c07581a109d62ffc0678101013a172c035801f0436028c71882450206073c03b837b1975033e0758bff09d6068428480210022076402b801509ca03fc07e80af016e033406784d710860c845a387b10eba1ddc2c9810117520fb4091880d0a06107a080c4a7001d03fe0b980be81fb1754010801103b203e407e8505115503f6325887281d7008400881d9003603ac07e8321016e03e427b88aa81fb006c008809d01f213dc17a4011838a004207dce711ca503e602984e3072d03d65ff82c281e703ec115402381f6008a077c0fb137d03ae07d80f280cb03ec032409381f6024a074c0fb0ca9005e07d801681cb03ec0d4400581f60012070c0fb01c1038e07d810a81bf03ec18840dd81f625ca06cc0fb0f9d035607d887a81a303ec47340cf81f61f82066c0fb0fb9032e07d8934818703ec46a40c181f6241205fc0fb11d902e607d8952816f03ec45840b581f62502059c0fb122102be07d88de815703ec4c5409f81f626b204ec0fb0539026607d8282811f03ec130408d81f62472041c0fb10e101c607d886280d303ec44b405d81f6223a02dc0fb1145013e07d87d2808703ec19c80d0807b03ec6044027928e007607d82da803703ec0408021003a043417f865b0b6a013c2ea805d055a192402d83550d2e1ec43be80430d1e01a443b803d067204d46e88c1d04de24e432883970a0e24bc229802717ae39342f680d10b4a375c00d403d821a199c01081d9018e00f2034c081003a04342da805d0c92013c156802100b6) (ReplayFast.packedGroup 5 0x3a400d4009800201b40048947003a158467b8001096e006c03080210b6a005c32480330f621ddc01681d90bae06d461b85f3002a09c42118028805b008c20084f9015d0076000802d001333dc01080090046032c06184010181005e00084b70036008c27c80b28013005c0308008802f005c23c80230002008425b806d003a006c27a80ef0d5202ba00bc01708f2006c00e84f50069005e23c8016806b008c03b402d89563082015c4b1089613bc6898cbb02be19fa014c0ad0ba22f8470c402389fe002200fc2ff00010066255800e8013000400d81a10d8a002400bc0010d8a003c02c400b826e0002003c0ed0003008c00b80210a0a00040508001002e00a4197802b0f720aec0314001802e00a4000800b0a0a001c2ea85b50046192c00c832f10e600ac3de87bb0eee1dd467b81a1067238d471b8bff12110066140802103420ce471a8e3f005a37e449c400b99ee005c005864b000e00042ea80290b6a008c00f87bd0f761ddc3ba80350a360cbc43980190f821f0c0f285f31a1a19b42cc80c9104100d600380290046005c000800b003e1eec3ba87bd0eee16d4010824b0342078419c8d0d188a19b200fc64b004217542da868303420d9c1978505009a2ffc3fe887511e2012c62385ed0d0e2fa449c87b10f5e01243bb877509a2100a005c021002e175401480230016146c5ff85051279002e0108017005221e4197802b0f720aec436400789ca00a2000c02909ca00a400b8007066200ac3dc86d30d66002c13885b50f7a1ddc68685d50bee1c8412d87bb0eea008c00081a10a12007c01b864b0032013c107822f16a21e0c04e401f99ee00a400b8007066200ac3dc86d30d66008c0108046800f005c014800700561ee436986b30042007a003c007065e076200fc0170baa00a40ec851b0642007c621400b802e00a4011833100561ef43dc87770da61acc01b8041008a173467b850500161e3401a856117fe012c34387b500a1002e01485b5002e0cc401587bd0eee1ee436986b3006e00642ea8041008a14142e687210046013c01d800a8033175400c856b0d4100ee01f803b04ba084c5ff87fc809f005c014850519ee1734011804d064203e43f3404d97fe1fe2005c029002e0cc401587b90da6396c020804500ae005421283df07d20f9421187bd0eee01542e686b3006e192c26887bb0eea17542da802303421424605804d0dba1d0400585f10805002e00b864b066200a42da802303421cec5978b2d13d61de42b080fb16520c9c259846b00150136198804f0be2289c054804c809f1a840928194809b044432583310e7637cc59789eb0ac2309c07d8e111271)) (q (ReplayFast.packedGroup 4 0x2f941be84ad012a2b9c07840038012020400d800d003200040108013011213e427e84ff002a000c190801d01ae02f400280db1c9a030200ec0691c9a017200cc00d0042020400d8177002b13e427e84ff016a3934065400d8002006c02f8001007200340008013011203da006c085092100260008013002a01ec67484ab001a03140048038802b33a4255800d0cee00e2004c08500cd001e00380990012140c047400997fe03cc003c007094e00c400d4007928e023c007800109d601fc08340018002008c003802e8003002400084b7001f13e400d40098042000400786c50012008c67b8027015e02d420080b2801f000400c8ce90001002e06f84f900d202cc05a802903163332004c0210012008c67b80df0002002c00780030d8a13bc01e400f801600740108009004633dc06f85b5002a007c00d84d90d361ea45fd800f004a00ac534813d09fa037c02e80cb199a0302015c10f01ce2d0c021400f803e006c0108009004633dc06f800b001e0074481401f804200240118cf701be000436280028017251c0108009004633dc06f800b003600742da8001003e19fc2b0804304e20a1c142802b002a038c34d87ad09e100a605a8d6100d1007600e80210012008c67b80df023606740cc80010cfe12ac2258e950b060ada00ec1a1002f) (q (ReplayFast.packedGroup 1 0xe00b8947003613fc0018007000a038a003c001001e001c67b80b30006008405a86a9015e026c19080790f522fec00d80110015001600084ef0d6e) (ReplayFast.packedGroup 0 0x10026000c0008005010e0292002c00100fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19214 : (runProg 6 (evenMask 217) (s19214,get4 s19214 0) p19214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h103 h106 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s19214 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4414,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z6493 u94 94),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1973,Z2893⟩,⟨⟨(R u1 Z180 1),Z5131,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1210 96),(R Z6958 u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2198,(R Z3104 u122 122)⟩,⟨⟨(R u78 Z478 78),Z5382,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1431 96),(R Z7282 u64 64),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u47 Z2413 47),Z3424⟩,⟨⟨(R u15 Z716 15),Z5707,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1787 u39 39),(R Z7642 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u114 Z2706 114),Z3799⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4606,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z6756,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R u103 Z2029 103) u111 111),Z2911⟩,⟨⟨(R Z254 u14 14),Z5185,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1271 121),(R Z7033 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2264 u42 42),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u4 Z563 4),Z5416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z7401 u94 94),Z1507,Z1507⟩,Z2492,Z3540⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5819,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1827 4),(R (R Z7747 u64 64) u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2739 117),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4658,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1123 u94 94),(R (R Z6847 u64 64) u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2073,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z346 4),Z5234,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7108 u94 94),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2295,Z3307⟩,⟨⟨(R u78 Z631 78),Z5565,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1597 91),(R Z7444 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u114 Z2605 114),Z3601⟩,⟨⟨(R u114 Z897 114),Z5848,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u68 Z1863 68),(R Z7839 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2781 117),Z4125⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5071,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,Z6908,Z1161,Z1161⟩,(R u106 Z2166 106),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),Z5295,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),Z7191,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u106 Z2379 106),Z3357⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5678,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z7488 u64 64),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,Z2666,Z3692⟩,⟨⟨(R u91 Z958 91),(R Z6193 u94 94),(R u91 Z958 91),(R u91 Z958 91)⟩,Z1928,(R u117 (R u103 Z2835 103) 117),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4485,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),(R Z6545 u94 94),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u103 Z2004 103),Z2898⟩,⟨⟨(R u65 Z207 65),Z5137,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R Z6991 u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2225,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z517 u27 27),Z5392,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1439 96),Z7298,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2454,Z3488⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5794,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1791 u39 39),(R Z7659 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2717,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,Z6785,Z1081,Z1081⟩,Z2046,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z268 78),Z5192,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1279 121),Z7068,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u106 Z2270 106),(R Z3258 u111 111)⟩,⟨⟨(R u68 Z577 68),Z5525,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,Z7423,Z1553,Z1553⟩,Z2498,Z3581⟩,⟨⟨(R u65 Z840 65),Z5829,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z7759 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2744 117),Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4666,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1128 u94 94),(R Z6873 u64 64),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2102 57),(R u57 Z2953 57)⟩,⟨⟨(R u4 Z353 4),Z5256,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1372 91),(R (R Z7136 u64 64) u94 94),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2344 u111 111),Z3311⟩,⟨⟨(R u78 Z635 78),Z5570,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1640 96),(R Z7451 u94 94),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3633⟩,⟨⟨Z911,Z5852,Z911,Z911⟩,(R u53 Z1879 53),(R u117 (R u114 Z2785 114) 117),Z4161⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5081,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z6923,Z1176,Z1176⟩,(R u106 Z2175 106),Z3072⟩,⟨⟨(R u65 Z418 65),Z5309,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z7201 u64 64),Z1394,Z1394⟩,(R u106 Z2386 106),Z3375⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5684,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1706 u113 113),Z7503,(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2683,Z3727⟩,⟨⟨(R u4 Z973 4),(R Z6292 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1939,(R u117 (R u103 Z2846 103) 117),Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4502,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),(R (R Z6565 u64 64) u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u103 Z2013 103),Z2903⟩,⟨⟨(R u65 Z214 65),Z5165,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),(R Z7008 u64 64),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2237 u111 111),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z546,Z5396,Z546,Z546⟩,⟨Z1471,(R Z7352 u64 64),Z1471,Z1471⟩,(R u47 Z2459 47),Z3496⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5800,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u103 Z1802 103),(R Z7677 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2726 53),Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4630,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z6797,Z1093,Z1093⟩,(R u103 Z2059 103),(R u57 Z2927 57)⟩,⟨⟨(R u15 Z289 15),Z5207,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1299,Z7076,Z1299,Z1299⟩,Z2276,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z586 68),Z5555,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1573 15),Z7429,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2503 u111 111),Z3586⟩,⟨⟨(R Z859 u113 113),Z5833,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1848 68),(R Z7790 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 (R Z2752 u113 113) 117),Z3877⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4714,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,Z6884,Z1135,Z1135⟩,(R u121 (R u106 Z2119 106) 121),(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),Z5282,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),(R Z7172 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2348,Z3325⟩,⟨⟨(R u78 Z682 78),Z5584,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1650 96),(R Z7460 u64 64),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2634,Z3641⟩,⟨⟨Z940,Z5872,Z940,Z940⟩,(R u117 Z1907 117),(R u117 Z2789 117),Z4186⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5087,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z6936 u94 94),Z1182,Z1182⟩,(R (R u106 Z2185 106) u122 122),Z3084⟩,⟨⟨(R u65 Z430 65),Z5332,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z7253 u94 94),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,(R u106 (R u78 Z2393 78) 106),Z3382⟩,⟨⟨(R u15 Z708 15),Z5689,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z7522 u94 94),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,Z2691,Z3739⟩,⟨⟨(R u4 Z982 4),Z6316,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1954,Z2878,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4590,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R Z6721 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R u103 Z2025 103) u111 111),Z2907⟩,⟨⟨Z244,Z5173,Z244,Z244⟩,⟨(R u57 Z1242 57),Z7023,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2241 u111 111),(R Z3181 u64 64)⟩,⟨⟨(R u4 Z555 4),Z5401,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1496 u94 94),(R Z7394 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2467,Z3505⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5813,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1815,(R (R Z7696 u64 64) u94 94),Z1815,Z1815⟩,(R u53 Z2732 53),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4644,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z6820,Z1105,Z1105⟩,(R u103 Z2064 103),(R u121 Z2937 121)⟩,⟨⟨(R u4 Z335 4),Z5228,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,Z7086,Z1310,Z1310⟩,(R u106 Z2281 106),(R u96 Z3299 96)⟩,⟨⟨(R u68 Z592 68),Z5561,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z7435,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3593⟩,⟨⟨(R Z887 u50 50),Z5837,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u68 Z1857 68),(R Z7814 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2757 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4732,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,Z6902,Z1153,Z1153⟩,(R u121 Z2126 121),(R u121 Z3028 121)⟩,⟨⟨(R u68 Z377 68),Z5288,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1386 91),(R Z7187 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2362,Z3351⟩,⟨⟨(R u78 Z689 78),Z5673,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z7475,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,Z2659,Z3649⟩,⟨⟨(R u91 Z945 91),Z6044,(R u91 Z945 91),(R u91 Z945 91)⟩,(R u117 Z1914 117),(R u53 Z2817 53),Z4226⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5112,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,Z6942,Z1195,Z1195⟩,Z2189,(R Z3099 u122 122)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5355,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1423 91),Z7266,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 (R u15 Z2405 15) 47),Z3417⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5701,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u106 Z1749 106),(R Z7577 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2698,Z3784⟩,⟨⟨(R u68 Z999 68),(R Z6400 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1966,(R Z2884 u64 64),Z4389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R Z6533 u94 94),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1974,Z2894⟩,⟨⟨(R u1 Z186 1),Z5134,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1212,(R Z6970 u64 64),Z1212,Z1212⟩,(R u47 Z2207 47),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5387,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1432 96),(R Z7286 u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u47 (R u15 Z2414 15) 47),Z3469⟩,⟨⟨(R u15 Z717 15),Z5789,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1788 u39 39),(R Z7643 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u114 Z2707 114),Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z6758,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2030,(R u57 Z2914 57)⟩,⟨⟨(R u78 Z262 78),Z5186,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7036 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2267,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u4 Z564 4),Z5417,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,(R Z7410 u64 64),Z1509,Z1509⟩,Z2494,Z3547⟩,⟨⟨(R u96 Z804 96),Z5820,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),(R (R Z7753 u64 64) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2740 117),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4662,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1124 u94 94),Z6852,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2076,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u4 Z347 4),Z5249,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7117 u64 64),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u47 Z2306 47),(R u96 Z3308 96)⟩,⟨⟨(R u78 Z632 78),Z5567,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1637 96),(R Z7447 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3613⟩,⟨⟨(R u114 Z899 114),Z5849,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u68 Z1864 68),(R Z7845 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2782 117),Z4127⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5072,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,Z6913,Z1163,Z1163⟩,(R u106 Z2167 106),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u1 Z392 1),Z5296,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R Z7192 u94 94),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u106 (R u78 Z2381 78) 106),Z3359⟩,⟨⟨(R u78 Z700 78),Z5679,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1663 1),(R Z7500 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2671,Z3696⟩,⟨⟨(R u91 Z961 91),Z6236,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1931,(R u117 Z2836 117),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4486,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R Z6549 u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u103 Z2007 103),Z2900⟩,⟨⟨(R u65 Z208 65),Z5157,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R Z6992 u94 94),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2230,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u91 Z529 91),Z5393,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1447,(R Z7306 u64 64),Z1447,Z1447⟩,(R u47 Z2455 47),Z3489⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5795,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u103 Z1796 103),Z7661,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2721 53),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4621,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z6787,Z1087,Z1087⟩,(R Z2052 u39 39),(R u57 Z2920 57)⟩,⟨⟨(R u78 Z269 78),Z5200,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1280 121),Z7070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u106 Z2271 106),Z3259⟩,⟨⟨(R u68 Z580 68),Z5531,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1567 15),(R Z7424 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2500,Z3582⟩,⟨⟨(R u65 Z843 65),Z5830,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R (R Z7762 u64 64) u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2745 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4668,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1129,(R Z6877 u64 64),Z1129,Z1129⟩,(R u121 (R u106 Z2112 106) 121),(R u57 Z3000 57)⟩,⟨⟨(R u68 Z361 68),Z5257,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1373 91),(R Z7144 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2345 u111 111),Z3317⟩,⟨⟨(R Z651 u79 79),Z5571,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1641 96),(R (R Z7452 u64 64) u94 94),(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3635⟩,⟨⟨Z917,Z5868,Z917,Z917⟩,(R u117 (R u103 Z1900 103) 117),(R u117 (R u114 Z2786 114) 117),Z4178⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5083,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R Z6931 u64 64),Z1177,Z1177⟩,(R u106 Z2177 106),(R Z3073 u64 64)⟩,⟨⟨(R u65 Z424 65),Z5310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R Z7214 u64 64),Z1409,Z1409⟩,(R u106 (R u78 Z2387 78) 106),Z3376⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5685,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1712,(R Z7511 u64 64),Z1712,Z1712⟩,Z2684,Z3729⟩,⟨⟨(R u4 Z976 4),Z6301,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1942,(R u117 Z2847 117),Z4285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R Z6568 u64 64) u94 94),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u103 Z2016 103),Z2904⟩,⟨⟨(R u65 Z218 65),Z5169,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),(R Z7015 u64 64),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2238 u111 111),Z3158⟩,⟨⟨(R u4 Z548 4),Z5398,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R Z7353 u94 94),Z1472,Z1472⟩,(R u47 Z2461 47),Z3498⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5801,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u103 Z1803 103),(R Z7681 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2728 53),Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4634,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z6805 u64 64),Z1098,Z1098⟩,(R u103 Z2060 103),(R u57 Z2928 57)⟩,⟨⟨(R Z304 u39 39),Z5223,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1300,Z7080,Z1300,Z1300⟩,Z2278,(R u96 Z3294 96)⟩,⟨⟨(R u68 Z587 68),Z5556,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z7432,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R Z2504 u111 111),Z3587⟩,⟨⟨Z864,Z5834,Z864,Z864⟩,⟨(R u68 Z1851 68),(R Z7793 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2753,Z3879⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4718,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1137,Z6886,Z1137,Z1137⟩,(R u121 Z2121 121),(R u57 Z3011 57)⟩,⟨⟨(R u68 Z371 68),Z5283,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),Z7173,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2350,Z3331⟩,⟨⟨(R u78 Z683 78),Z5585,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1651 96),Z7462,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2635,Z3642⟩,⟨⟨(R Z941 u27 27),(R Z5914 u94 94),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u117 (R u103 Z1909 103) 117),(R u53 Z2807 53),Z4187⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5106,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,Z6937,Z1186,Z1186⟩,(R (R u106 Z2186 106) u122 122),Z3095⟩,⟨⟨Z440,Z5333,Z440,Z440⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z7256 u64 64) u94 94),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u78 Z2394 78),Z3412⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5690,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u106 Z1743 106),(R (R Z7530 u64 64) u94 94),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u114 Z2693 114),Z3741⟩,⟨⟨(R u4 Z984 4),(R Z6348 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1959,(R Z2880 u64 64),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4592,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R Z6730 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u103 Z2026 103),Z2908⟩,⟨⟨(R Z249 u14 14),Z5175,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z7026 u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2242,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z557 4),Z5402,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1497 u94 94),Z7398,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2469,Z3506⟩,⟨⟨(R u78 Z797 78),Z5814,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,(R Z7704 u64 64),Z1818,Z1818⟩,(R u53 Z2735 53),Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4646,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z6828 u64 64),Z1108,Z1108⟩,(R u103 Z2065 103),(R u121 Z2938 121)⟩,⟨⟨(R u4 Z339 4),Z5231,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z7094 u64 64),Z1313,Z1313⟩,(R u106 Z2282 106),(R u96 Z3300 96)⟩,⟨⟨Z595,Z5562,Z595,Z595⟩,⟨(R u96 (R u91 Z1586 91) 96),Z7438,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3594⟩,⟨⟨(R Z888 u50 50),Z5844,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u68 Z1859 68),(R Z7826 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2761 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5057,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1154,Z6905,Z1154,Z1154⟩,(R u121 Z2128 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z378 68),Z5289,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1387 91),Z7188,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2370 u14 14) u42 42),Z3352⟩,⟨⟨(R u78 Z691 78),Z5675,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z7478 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R Z2660 u113 113),Z3651⟩,⟨⟨(R u91 Z948 91),(R Z6061 u94 94),(R u91 Z948 91),(R u91 Z948 91)⟩,(R u117 Z1917 117),(R u53 Z2821 53),Z4246⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5114,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1198,(R Z6945 u64 64),Z1198,Z1198⟩,Z2191,(R Z3100 u122 122)⟩,⟨⟨(R u78 Z472 78),Z5356,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z7268,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R u47 Z2407 47),Z3418⟩,⟨⟨(R u15 Z713 15),Z5703,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z7587 u64 64),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,(R u114 Z2703 114),Z3787⟩,⟨⟨(R u68 Z1002 68),(R Z6409 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1970,(R Z2885 u64 64),Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z6537 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1975,Z2895⟩,⟨⟨(R u65 Z202 65),Z5135,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),(R Z6972 u94 94),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2219,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u106 Z482 106),Z5389,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1433 96),(R Z7289 u64 64),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u47 (R u15 Z2417 15) 47),Z3470⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5792,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1789,(R Z7644 u94 94),Z1789,Z1789⟩,Z2709,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z6760,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2042,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z263 78),Z5190,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7038,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R Z2268 u42 42),Z3211⟩,⟨⟨(R u4 Z566 4),Z5523,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z7411,Z1518,Z1518⟩,Z2496,Z3550⟩,⟨⟨(R u1 Z814 1),Z5821,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z7754 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2741 117),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4664,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1126 u94 94),(R Z6855 u64 64),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2082,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z351 4),Z5250,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7119,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2320,(R u96 Z3309 96)⟩,⟨⟨(R u78 Z633 78),Z5568,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1638 96),(R Z7448 u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3620⟩,⟨⟨(R u114 Z903 114),Z5850,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1865,(R Z7851 u64 64),Z1865,Z1865⟩,(R u117 Z2783 117),Z4154⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5076,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,(R Z6916 u64 64),Z1165,Z1165⟩,(R u106 Z2171 106),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u1 Z398 1),Z5297,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),Z7193,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u78 Z2383 78),Z3372⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5680,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1689 65),Z7501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2673,Z3725⟩,⟨⟨Z966,(R Z6253 u94 94),Z966,Z966⟩,Z1935,(R u117 (R u103 Z2844 103) 117),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z6553 u94 94),Z1023,Z1023⟩,(R u103 Z2009 103),Z2901⟩,⟨⟨(R u65 Z212 65),Z5162,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z7000 u64 64) u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2235,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u91 Z535 91),Z5394,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1469,(R Z7319 u64 64),Z1469,Z1469⟩,(R u47 Z2456 47),Z3493⟩,⟨⟨(R u15 Z722 15),Z5798,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1797 103),(R Z7666 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u53 Z2724 53),Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4622,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z6789,Z1088,Z1088⟩,(R Z2055 u39 39),(R u57 Z2922 57)⟩,⟨⟨(R u78 Z274 78),Z5201,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1288,Z7071,Z1288,Z1288⟩,(R u106 Z2272 106),(R Z3260 u111 111)⟩,⟨⟨(R u68 Z581 68),Z5551,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,Z7425,Z1568,Z1568⟩,(R Z2501 u111 111),Z3583⟩,⟨⟨(R u65 Z845 65),Z5831,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z7765 u64 64) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2750 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4670,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1130,(R Z6880 u64 64),Z1130,Z1130⟩,(R u121 (R u106 Z2115 106) 121),(R u57 Z3001 57)⟩,⟨⟨(R u68 Z365 68),Z5277,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),(R Z7151 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2346,Z3319⟩,⟨⟨(R u78 Z679 78),Z5580,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1642 96),Z7456,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2613,Z3637⟩,⟨⟨Z924,Z5870,Z924,Z924⟩,(R u117 Z1903 117),(R u117 Z2787 117),Z4182⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5085,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,Z6934,Z1180,Z1180⟩,(R u106 Z2180 106),(R Z3074 u64 64)⟩,⟨⟨(R u65 Z427 65),Z5311,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,(R Z7237 u64 64),Z1410,Z1410⟩,(R u78 Z2389 78),Z3378⟩,⟨⟨(R u15 Z706 15),Z5686,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u42 42),(R Z7512 u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2689 u50 50),Z3733⟩,⟨⟨(R u4 Z978 4),Z6304,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1945,(R u117 (R u103 Z2848 103) 117),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4510,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),Z6717,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u103 Z2022 103),Z2905⟩,⟨⟨(R u65 Z219 65),Z5170,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1231,(R Z7021 u64 64),Z1231,Z1231⟩,Z2239,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z551 4),Z5399,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z7361 u64 64) u94 94),Z1473,Z1473⟩,(R u47 Z2463 47),Z3500⟩,⟨⟨Z758,Z5808,Z758,Z758⟩,⟨Z1805,(R Z7684 u64 64),Z1805,Z1805⟩,(R u53 Z2729 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4638,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,(R Z6817 u64 64),Z1099,Z1099⟩,(R u103 Z2061 103),(R u57 Z2929 57)⟩,⟨⟨(R Z328 u79 79),Z5226,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1302,(R Z7081 u64 64),Z1302,Z1302⟩,(R u106 Z2279 106),(R u96 Z3297 96)⟩,⟨⟨(R u68 Z589 68),Z5558,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1581 96),(R Z7433 u64 64),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2505 u111 111),Z3589⟩,⟨⟨Z875,Z5835,Z875,Z875⟩,⟨(R u68 Z1853 68),(R Z7796 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2755 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4722,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,(R Z6900 u64 64),Z1146,Z1146⟩,(R u121 Z2123 121),(R u57 Z3013 57)⟩,⟨⟨(R u68 Z372 68),Z5284,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),(R Z7178 u94 94),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2351,Z3337⟩,⟨⟨(R u78 Z685 78),Z5586,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1652 96),Z7464,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2639,Z3644⟩,⟨⟨(R Z942 u27 27),(R Z5989 u94 94),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u117 (R u103 Z1911 103) 117),(R u53 Z2808 53),Z4206⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5107,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1189,Z6940,Z1189,Z1189⟩,(R (R u106 Z2187 106) u122 122),Z3097⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5339,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1420 u32 32),Z7261,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u47 Z2402 47),Z3413⟩,⟨⟨(R u15 Z710 15),Z5691,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u114 Z1744 114),(R Z7538 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u114 Z2694 114),Z3749⟩,⟨⟨(R u4 Z987 4),Z6353,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1963,(R Z2881 u64 64),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z6747 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R u103 Z2027 103) u111 111),Z2909⟩,⟨⟨(R Z250 u14 14),Z5176,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),Z7027,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2248,Z3183⟩,⟨⟨(R u4 Z560 4),Z5411,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1498 u94 94),Z7399,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2472,Z3531⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5815,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1822 4),(R Z7737 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2736 53),Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4648,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R Z6838 u64 64),Z1114,Z1114⟩,(R u103 Z2066 103),(R u121 Z2940 121)⟩,⟨⟨(R u4 Z341 4),Z5232,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R Z7106 u64 64),Z1328,Z1328⟩,(R u106 Z2284 106),(R u96 Z3305 96)⟩,⟨⟨Z599,Z5563,Z599,Z599⟩,⟨(R u96 Z1588 96),Z7442,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 (R u53 Z2525 53) 57),Z3595⟩,⟨⟨(R Z890 u50 50),Z5846,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u68 Z1860 68),(R Z7829 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2762 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5066,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,Z6906,Z1155,Z1155⟩,(R u106 Z2163 106),(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),Z5290,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1388 91),Z7189,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u106 Z2375 106),Z3353⟩,⟨⟨(R u78 Z693 78),Z5676,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z7482 u64 64),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R Z2661 u113 113),Z3675⟩,⟨⟨(R u91 Z952 91),(R Z6100 u64 64),(R u91 Z952 91),(R u91 Z952 91)⟩,Z1924,(R u117 Z2833 117),Z4249⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5129,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),Z6947,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u47 Z2194 47),(R Z3101 u122 122)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5361,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z7277 u64 64),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u47 (R u15 Z2408 15) 47),Z3420⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5704,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R (R Z7596 u64 64) u94 94),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,(R u114 Z2704 114),Z3789⟩,⟨⟨(R u68 Z1004 68),(R Z6453 u94 94),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1971,Z2890,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4478,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z6541 u94 94),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1976,Z2896⟩,⟨⟨(R u65 Z206 65),Z5136,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R Z6981 u64 64),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2224,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5390,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u96 Z1438 96),(R Z7297 u94 94),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u47 (R u15 Z2420 15) 47),Z3471⟩,⟨⟨(R u15 Z719 15),Z5793,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1790 u39 39),(R (R Z7651 u64 64) u94 94),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2710,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6781,Z1076,Z1076⟩,Z2044,(R u57 Z2917 57)⟩,⟨⟨Z264,Z5191,Z264,Z264⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7052 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u106 Z2269 106),(R Z3233 u64 64)⟩,⟨⟨(R u68 Z574 68),Z5524,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7422 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2497,Z3566⟩,⟨⟨(R u1 Z823 1),Z5822,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),(R (R Z7758 u64 64) u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2743 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4665,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1127 u94 94),(R Z6862 u64 64),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2083,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z352 4),Z5251,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),(R Z7128 u94 94),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2342 u111 111),(R u96 Z3310 96)⟩,⟨⟨(R u78 Z634 78),Z5569,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1639 96),(R Z7449 u94 94),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u114 (R Z2609 u113 113) 114),Z3632⟩,⟨⟨(R u114 Z908 114),Z5851,(R u114 Z908 114),(R u114 Z908 114)⟩,Z1871,(R u117 (R u114 Z2784 114) 117),Z4158⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5080,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z6917,Z1172,Z1172⟩,(R u106 Z2173 106),Z3052⟩,⟨⟨(R u65 Z415 65),Z5306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1393 91),Z7198,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u106 Z2385 106),Z3373⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5683,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1700 65),(R Z7502 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2675,Z3726⟩,⟨⟨Z970,Z6260,Z970,Z970⟩,Z1937,(R u117 Z2845 117),Z4281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4498,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R Z6561 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u103 Z2010 103),Z2902⟩,⟨⟨(R u65 Z213 65),Z5164,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),Z7005,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R Z2236 u111 111),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z541 u79 79),Z5395,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1470,(R Z7342 u64 64),Z1470,Z1470⟩,(R u47 Z2458 47),Z3495⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5799,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1799,(R Z7672 u64 64),Z1799,Z1799⟩,(R u53 Z2725 53),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4624,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R Z6792 u64 64),Z1090,Z1090⟩,(R u103 Z2058 103),(R u57 Z2926 57)⟩,⟨⟨Z277,Z5206,Z277,Z277⟩,⟨Z1294,(R Z7072 u94 94),Z1294,Z1294⟩,Z2274,(R Z3261 u111 111)⟩,⟨⟨(R u68 Z583 68),Z5552,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1569 15),Z7426,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2502 u111 111),Z3585⟩,⟨⟨(R u65 Z849 65),Z5832,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R Z7768 u64 64) u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2751 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4672,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,(R Z6883 u64 64),Z1134,Z1134⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z3002 57)⟩,⟨⟨(R u68 Z366 68),Z5278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),(R Z7162 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2347 u111 111),Z3323⟩,⟨⟨(R u78 Z680 78),Z5583,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1649 96),Z7457,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2623,Z3639⟩,⟨⟨(R Z938 u27 27),Z5871,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u117 Z1905 117),(R u117 Z2788 117),Z4185⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5086,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,Z6935,Z1181,Z1181⟩,(R (R u106 Z2183 106) u122 122),(R Z3075 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5312,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z7248 u94 94),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u106 (R u78 Z2392 78) 106),Z3380⟩,⟨⟨(R u15 Z707 15),Z5688,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1736 u42 42) u50 50),Z7513,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R Z2690 u50 50),Z3737⟩,⟨⟨(R u4 Z980 4),(R Z6309 u94 94),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1948,Z2859,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4512,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z6719,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R u103 Z2024 103) u111 111),Z2906⟩,⟨⟨Z228,Z5171,Z228,Z228⟩,⟨Z1235,Z7022,Z1235,Z1235⟩,(R Z2240 u111 111),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z554 4),Z5400,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1495 u94 94),(R Z7369 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2465,Z3501⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5812,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1808 103),(R Z7688 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2731 53),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R Z6819 u94 94),Z1100,Z1100⟩,(R u103 Z2062 103),(R u121 Z2935 121)⟩,⟨⟨Z334,Z5227,Z334,Z334⟩,⟨Z1305,Z7083,Z1305,Z1305⟩,(R u106 Z2280 106),Z3298⟩,⟨⟨(R u68 Z590 68),Z5559,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),(R Z7434 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2506,Z3591⟩,⟨⟨Z885,Z5836,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z7807 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2756 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4730,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,Z6901,Z1151,Z1151⟩,(R u121 Z2125 121),(R u121 Z3026 121)⟩,⟨⟨(R u68 Z373 68),Z5285,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1385 91),Z7179,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2356,Z3341⟩,⟨⟨(R u78 Z687 78),Z5672,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7473 u64 64),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2649,Z3647⟩,⟨⟨(R Z943 u27 27),Z6040,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u117 (R u103 Z1913 103) 117),(R u53 Z2810 53),Z4218⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5108,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1192,Z6941,Z1192,Z1192⟩,(R (R u106 Z2188 106) u122 122),Z3098⟩,⟨⟨(R Z464 u42 42),Z5354,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z7264 u64 64),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u47 Z2404 47),Z3415⟩,⟨⟨(R u15 Z711 15),Z5692,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z7556 u64 64),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,(R u114 Z2695 114),Z3756⟩,⟨⟨(R u4 Z990 4),(R Z6361 u94 94),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1965,(R Z2883 u64 64),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z6749,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R u103 Z2028 103) u111 111),Z2910⟩,⟨⟨(R Z253 u14 14),Z5177,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1270 121),(R Z7030 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2259,(R Z3205 u122 122)⟩,⟨⟨(R u4 Z561 4),Z5414,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z7400,Z1505,Z1505⟩,Z2491,Z3534⟩,⟨⟨(R u78 Z799 78),Z5816,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1825 4),(R (R Z7740 u64 64) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2737 117),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4657,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,(R Z6839 u94 94),Z1118,Z1118⟩,Z2070,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z345 4),Z5233,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7107,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2293,(R u96 Z3306 96)⟩,⟨⟨(R u15 Z615 15),Z5564,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1592 91),(R Z7443 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u114 Z2602 114),Z3596⟩,⟨⟨(R u114 Z894 114),Z5847,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u68 Z1862 68),(R Z7836 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 (R u114 Z2780 114) 117),Z3886⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5070,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,(R Z6907 u94 94),Z1158,Z1158⟩,(R u106 Z2164 106),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z387,Z5291,Z387,Z387⟩,⟨(R u91 Z1389 91),Z7190,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u78 Z2378 78),Z3355⟩,⟨⟨(R u78 Z696 78),Z5677,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1657 96),(R Z7485 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2665 u113 113),Z3691⟩,⟨⟨(R u91 Z954 91),(R Z6129 u94 94),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1926,(R u117 Z2834 117),Z4250⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5130,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R Z6949 u94 94),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u47 Z2196 47),(R Z3102 u122 122)⟩,⟨⟨(R u106 Z476 106),Z5362,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z7279,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,(R u47 (R u15 Z2411 15) 47),Z3422⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5706,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1765,(R Z7633 u94 94),Z1765,Z1765⟩,(R u114 Z2705 114),Z3794⟩,⟨⟨(R u68 Z1006 68),(R Z6492 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1972,Z2892,Z4393⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19214 ok19214)
