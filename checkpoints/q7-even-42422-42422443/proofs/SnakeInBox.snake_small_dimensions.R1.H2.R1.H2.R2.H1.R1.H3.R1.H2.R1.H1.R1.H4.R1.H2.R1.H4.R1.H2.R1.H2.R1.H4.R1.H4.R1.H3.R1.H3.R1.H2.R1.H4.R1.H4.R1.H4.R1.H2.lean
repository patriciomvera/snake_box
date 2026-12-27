import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s27626 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117656670355500) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 9371972905825460846638) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 138003608764448) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856721) (lf 1153029266813255702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1006739467) (lf 100064484081718) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8855401025763917086774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776290500) (lf 1022431477910601798) (lf 120960776290500) (lf 120960776290500)) (node (lf 140753059381432) (lf 7674728328156437577760) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1243006692703223812) (lf 117656670666838) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405154423445192728) (lf 8486484176279750525014) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6241853521) (lf 6051207674188580175886) (lf 6241853521) (lf 6241853521)) (node (lf 3195173) (lf 999907981678657598) (lf 3195173) (lf 3195173))) (node (node (lf 990879889287708812) (lf 981884780365135916) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15369576645) (lf 1044959917650018318) (lf 15369576645) (lf 15369576645)) (node (lf 893003) (lf 999889287162134548) (lf 893003) (lf 893003)) (lf 3408225))) (node (node (node (lf 1204363) (lf 139647037456428) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 126450682773556) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 1044959919126413348) (lf 14966988943) (lf 14966988943)) (node (lf 974931) (lf 7231844337501482516506) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 1144014369836744758) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 963882476215304250) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 8117360116132747804708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963870386017198214) (lf 1144034161180262490) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341815) (lf 8855473103149164445786) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 1153006176531857422) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 140752388128836) (lf 3260721) (lf 3260721))) (node (node (lf 270361) (lf 1144026463994478636) (lf 270361) (lf 270361)) (node (lf 4899528773) (lf 1022438071625023508) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1153049057888632852) (lf 1958091) (lf 1958091)) (lf 3359083))) (node (node (node (lf 1105927) (lf 1080959575597105159) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786292772) (lf 1026940568519524404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448785) (lf 1022431476434206768) (lf 5436448785) (lf 5436448785)) (node (lf 1126035161941164210) (lf 1153025968546758682) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957263) (lf 8321974277) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 119855089664058) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384969) (lf 1153002877862707212) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 1153018272770555942) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 126452897906790) (lf 14563877015) (lf 14563877015)) (node (lf 2105535) (lf 1022395190134030348) (lf 2105535) (lf 2105535)) (node (lf 108203214782563847118798886) (lf 7010555459613533536270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 140752388292696) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 1144046255204073516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 124809469149206) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 999887088273063958) (lf 8389501005) (lf 8389501005)) (lf 3506547))) (node (node (node (lf 1187975) (lf 117656804573236) (lf 1187975) (lf 1187975)) (node (lf 105015240155307) (lf 963870381587251254) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761491) (lf 1022425979815510078) (lf 1761491) (lf 1761491)) (node (lf 17114783959) (lf 7674638256163890004000) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1080976069681348684) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 963882478765523020) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 1153022669072302092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 1153030368069730352) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 139647037456508) (lf 10403094669) (lf 10403094669)) (node (lf 17248428193) (lf 1044959917515800588) (lf 17248428193) (lf 17248428193)) (node (lf 62129454227497) (lf 1153042460416114702) (lf 62129454227497) (lf 62129454227497)) (lf 3211601)) (node (node (lf 88859811120685952419553286) (lf 1026916379263451182) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132458688581) (lf 124809469181978) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 7010591492808599076886) (lf 1974511) (lf 1974511)) (lf 3473791)))) (node (node (node (node (lf 286731) (lf 125353386082348) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 9372026949020989390894) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 1022408385884373028) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314353) (lf 1153030366324899862) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812062219) (lf 963870384741597238) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688745) (lf 8855419040162426601526) (lf 62125695688745) (lf 62125695688745)) (node (lf 120960776175764) (lf 124809469542470) (lf 120960776175764) (lf 120960776175764)) (node (lf 1007707) (lf 999913477223612448) (lf 1007707) (lf 1007707))) (node (node (lf 1220755) (lf 1026940570734198874) (lf 1220755) (lf 1220755)) (node (lf 1515703) (lf 8486529212276024311894) (lf 1515703) (lf 1515703)) (node (lf 193520221225040) (lf 7305586271203111387150) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162407) (lf 999913479236878398) (lf 3162407) (lf 3162407))) (node (node (lf 2214780943) (lf 1144014369366392876) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 140754333843470) (lf 56630687899719) (lf 56630687899719)) (node (lf 909355) (lf 7674674278363839266836) (lf 909355) (lf 909355)) (lf 3514795))) (node (node (node (lf 1597587) (lf 95666437570606) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 963882476215304244) (lf 1400875) (lf 1400875)) (node (lf 14966939791) (lf 1022418281623388198) (lf 14966939791) (lf 14966939791)) (node (lf 679987) (lf 7674584209669826576410) (lf 679987) (lf 679987))) (node (node (lf 1171471) (lf 112159246352442) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 1080976068271767610) (lf 3557187603) (lf 3557187603)) (node (lf 135804116066455) (lf 1044959922884509788) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358756543) (lf 7010591500505180471332) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214797335) (lf 1080989263820882020) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 9372026973210245202010) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 7305631307199385174030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 999920076843614278) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 1026940568519524396) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 140754333892628) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7674539171474529533974) (lf 2056395) (lf 2056395)) (lf 3506539))) (node (node (node (lf 581639) (lf 95665833492487) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 1144034160575987764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16174948557) (lf 1044959919931719728) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 999920073890824218) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 139646903238714) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 125352647884858) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1153003977374351372) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1153025969352065062) (lf 3178761) (lf 3178761))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 12819243169) (lf 1022405085738827788) (lf 12819243169) (lf 12819243169)) (node (lf 131407143297191) (lf 1153022669206519822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 140753059430504) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 1026916379263402030) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 140754333909014) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 999889287296352278) (lf 16175177933) (lf 16175177933)) (lf 3219847))) (node (node (node (lf 1187973) (lf 125353251864628) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 1080963973643714614) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1044959920871243838) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7010591498306157215776) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 112159246745676) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8855419052257054507084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 1153029266142167052) (lf 8389369947) (lf 8389369947)) (node (lf 3195157) (lf 140752387964976) (lf 3195157) (lf 3195157))) (node (node (lf 14832328845) (lf 1026916379263352876) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 1022399588314824718) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 5903633724897170210836) (lf 15638257893) (lf 15638257893)) (lf 3490135)) (node (node (lf 127005338443943) (lf 1144009971319914542) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 140754333941786) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 8560117995003019984918) (lf 16040911023) (lf 16040911023)) (lf 9060122629)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 981884780365135924) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 1130504672546062372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014896) (lf 999917874599100438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11476787339) (lf 1035927978779656246) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 1026920778920919094) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 1022435876628267088) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 999920074293477408) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 1035947770123173978) (lf 5838659603) (lf 5838659603)) (node (lf 1515673) (lf 9371981935014948159574) (lf 1515673) (lf 1515673)) (node (lf 1585317652275527712) (lf 999881590177972238) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3375405) (lf 999920076306743358) (lf 3375405) (lf 3375405))) (node (node (lf 4228079639) (lf 131948912001068) (lf 4228079639) (lf 4228079639)) (node (lf 12027736550504451858438) (lf 1022408384810631188) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 109412288176133264657432618) (lf 999903580813508628) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381))) (node (node (node (lf 106501) (lf 963865986695086126) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 1080976068271767604) (lf 3959808043) (lf 3959808043)) (node (lf 1071978771065159878) (lf 1022431475763118118) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023635) (lf 999895884634652698) (lf 2023635) (lf 2023635))) (node (node (lf 96216999387275) (lf 119855827861562) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 1026938369496236090) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 17181728990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1153025969217847332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825410069) (lf 125353386279012) (lf 3825410069) (lf 3825410069)) (node (lf 12819292335) (lf 9371981942711529554020) (lf 12819292335) (lf 12819292335)) (node (lf 1062977070778040516) (lf 999887087736193038) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506487) (lf 999917878491414608) (lf 3506487) (lf 3506487))) (node (node (lf 12013838499) (lf 1035953265466703916) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1022408384944848918) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 6051252714582900473878) (lf 1941613) (lf 1941613)) (lf 3408241))) (node (node (node (lf 1630343) (lf 1144009971924451374) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 1144039658134208564) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579145) (lf 1022424879901212728) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798679) (lf 7010501426313609642016) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715087) (lf 981896877879017548) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730988573316399126) (lf 1144040757645852730) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191309338) (lf 999887087601975308) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293449) (lf 7010591507102250238000) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 131950456045680) (lf 6107389979) (lf 6107389979)) (node (lf 1515681) (lf 1022418279878557708) (lf 1515681) (lf 1515681)) (node (lf 8781695141208057757862) (lf 8560145012202737745934) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293509)) (node (node (lf 56628003282983) (lf 819750793585803310) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 1022413882771505178) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 999890386807996438) (lf 7584211047) (lf 7584211047)) (lf 3441021))) (node (node (node (lf 1253521) (lf 131950321729588) (lf 1253521) (lf 1253521)) (node (lf 105015105904783) (lf 8043699250522946633782) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564352197) (lf 1022425980218163268) (lf 14564352197) (lf 14564352197)) (node (lf 17248887001) (lf 1153022670414479392) (lf 17248887001) (lf 17248887001))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1026932873548824652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 1153042460281896972) (lf 1810651) (lf 1810651)) (node (lf 3326229) (lf 8560145035292481929272) (lf 3326229) (lf 3326229))) (node (node (lf 14832378005) (lf 112155286732844) (lf 14832378005) (lf 14832378005)) (node (lf 55530505183301) (lf 1022413881966198798) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145189) (lf 1153003977911222292) (lf 16175145189) (lf 16175145189)) (lf 3359067)) (node (node (lf 127005875364007) (lf 9371864819434403758126) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 1022418281220735008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 8117423158830949711894) (lf 1974385) (lf 1974385)) (lf 139647037456389)))) (node (node (node (node (lf 1138823) (lf 8926494764) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1144014369366392884) (lf 15637749927) (lf 15637749927)) (node (lf 14027415695) (lf 1022431475628900388) (lf 14027415695) (lf 14027415695)) (node (lf 9445818463007429755056) (lf 1044957169407819798) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7453250302387237781643) (lf 100064484622390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849681) (lf 9371981917422762115126) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419007622332438) (lf 140752723771472) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065690716) (lf 8560036937906308562980) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 118209782145171) (lf 119855693922394) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104749883086422042) (lf 8486529214475047567450) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 7231817309306648477710) (lf 1876195) (lf 1876195)) (node (lf 3408175) (lf 1153049060707205182) (lf 3408175) (lf 3408175))) (node (node (lf 1288063580436119566) (lf 981896874993221676) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 1153030366190682132) (lf 1941707) (lf 1941707)) (lf 3424615))) (node (node (node (lf 1155205) (lf 1026916381478387758) (lf 1155205) (lf 1155205)) (node (lf 95668988559498) (lf 1026938369496236084) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978771065127054) (lf 140754334040102) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056371) (lf 1153022670011826202) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 126452897726522) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1144031961552699450) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 6493893502061884063756) (lf 5973401673) (lf 5973401673)) (node (lf 17249067249) (lf 1153042461892509732) (lf 17249067249) (lf 17249067249))) (node (node (lf 5973155865) (lf 1080990363332509798) (lf 5973155865) (lf 5973155865)) (node (lf 139650796011694) (lf 1080990362728530022) (lf 139650796011694) (lf 139650796011694)) (node (lf 1062975421309026468) (lf 999889286759481358) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277113) (lf 140752388227152) (lf 3277113) (lf 3277113))) (node (node (lf 8338730055520019054755) (lf 1080990361923141676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 7305631311597431685142) (lf 7584194605) (lf 7584194605)) (lf 3359091))) (node (node (node (lf 598041) (lf 112159112134708) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169894) (lf 131949717749812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1044959920468590648) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 1153012774809681952) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 1026932874287022156) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 8043744298613848326220) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 999903582692556848) (lf 3244301) (lf 3244301))) (node (node (lf 10805797013) (lf 1144046255808168048) (lf 10805797013) (lf 10805797013)) (node (lf 2105505) (lf 1022431474018287628) (lf 2105505) (lf 2105505)) (node (lf 62129454243941) (lf 8117504219226196017166) (lf 62129454243941) (lf 62129454243941)) (lf 3293511)) (node (node (lf 56628540203047) (lf 9371765740242601426990) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663115) (lf 1022425977399590938) (lf 1663115) (lf 1663115)) (node (lf 7449927727) (lf 7674638250666331865110) (lf 7449927727) (lf 7449927727)) (lf 3359103))) (node (node (node (lf 1646745) (lf 9060712500) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 9371864823832450269238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836805) (lf 124809469526084) (lf 14832836805) (lf 14832836805)) (node (lf 140753999036632) (lf 999903581618815008) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 1080976069077368908) (lf 31339772813337) (lf 31339772813337)) (node (lf 140202699612375) (lf 5903624714399380570126) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359007) (lf 999920075904090168) (lf 3359007) (lf 3359007))) (node (node (lf 1220749) (lf 8321925164) (lf 1220749) (lf 1220749)) (node (lf 13758931139) (lf 1022431474152505358) (lf 13758931139) (lf 13758931139)) (node (lf 16175145129) (lf 6789122476433113088020) (lf 16175145129) (lf 16175145129)) (lf 3490139)) (node (node (lf 8486322024707362447494) (lf 8855419035764380090414) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100344827939109294114897932) (lf 1022431475360464928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992432) (lf 7305793441184017317910) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 100064484048940))))) (node (node (node (node (node (lf 155655) (lf 119855693643820) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1035923580129165358) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 1044959918857977888) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 7674737329858134196246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812045835) (lf 100064618299446) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 963870384137617462) (lf 1450033) (lf 1450033)) (node (lf 120960776290452) (lf 1022435875957178438) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056315) (lf 7674737335355692335136) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 117656804884566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405154423310975000) (lf 8855419057754612645974) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6241853473) (lf 6493929531958414721038) (lf 6241853473) (lf 6241853473)) (node (lf 3227941) (lf 1153030369009254462) (lf 3227941) (lf 3227941))) (node (node (lf 2214813719) (lf 1026920777309929516) (lf 2214813719) (lf 2214813719)) (node (lf 15369609413) (lf 140747018625038) (lf 15369609413) (lf 15369609413)) (node (lf 892971) (lf 1153012774004375572) (lf 892971) (lf 892971)) (lf 3440993))) (node (node (node (lf 1335435) (lf 95666437521454) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 131948912001076) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 140752723410980) (lf 16040730767) (lf 16040730767)) (node (lf 974899) (lf 7674566195271317061658) (lf 974899) (lf 974899))) (node (node (lf 13758472331) (lf 1144014369366392839) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 981896874993221690) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 140752723837016) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884832141374) (lf 999895885305741348) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 963870385950048390) (lf 1035953265466703877) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705591) (lf 1035947769384976474) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 6493974567954688507918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 8117504250012521594950) (lf 3309873) (lf 3309873))) (node (node (lf 270353) (lf 1026938369496236076) (lf 270353) (lf 270353)) (node (lf 5436416071) (lf 124809469132820) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 6493947550754970746902) (lf 1958059) (lf 1958059)) (lf 3391851))) (node (node (node (lf 122887) (lf 1080959577141149742) (lf 122887) (lf 122887)) (node (lf 90673421184014633310388236) (lf 1035947767908483124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7583965257) (lf 1022435874480783408) (lf 7583965257) (lf 7583965257)) (node (lf 8389566565) (lf 7969930273233320935450) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 8926494778) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1144034160575987770) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 7010438364923710062604) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 7674674288259443916838) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1144040757645852677) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 1022398488668962828) (lf 12819308721) (lf 12819308721)) (node (lf 108202919607636519910162470) (lf 8117360104038119899150) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3473723) (lf 1153049062452035672) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 139646433460268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 138003608682518) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 8560009908611962896406) (lf 8389500973) (lf 8389500973)) (lf 3252619))) (node (node (node (lf 1253511) (lf 119855693643828) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 981884780365168694) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 1022431477373730878) (lf 1794259) (lf 1794259)) (node (lf 17114783927) (lf 8117360113933724549152) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252850316) (lf 1080976068271767559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9371909871923351961676) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 999903580276637708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 1153035865627951152) (lf 3244303) (lf 3244303))) (node (node (lf 1269909) (lf 819750793317302316) (lf 1269909) (lf 1269909)) (node (lf 1153025970560958624) (lf 140752723214348) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 13282160193960348811304) (lf 140752387686414) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3244369)) (node (node (lf 96218610196643) (lf 1035923578652409902) (lf 96218610196643) (lf 96218610196643)) (node (lf 42336231399437) (lf 138003608715290) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 7674674279463350894614) (lf 16175194287) (lf 16175194287)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 126450682658821) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 1144009971320455214) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 747687706351681572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 8117504223624242528278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597722763) (lf 981884783251111990) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 981884782647132214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1044959921408114758) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 1153035864554209312) (lf 1007675) (lf 1007675))) (node (node (lf 1253525) (lf 1026940570868416602) (lf 1253525) (lf 1253525)) (node (lf 12416639145) (lf 1026938371106963542) (lf 12416639145) (lf 12416639145)) (node (lf 193520221224992) (lf 7674521152677973508110) (lf 193520221224992) (lf 193520221224992)) (node (lf 3227943) (lf 1153035866567475262) (lf 3227943) (lf 3227943))) (node (node (lf 4228128791) (lf 112155286781996) (lf 4228128791) (lf 4228128791)) (node (lf 56630687883331) (lf 1022399588717477908) (lf 56630687883331) (lf 56630687883331)) (node (lf 811083) (lf 7969822183543728963604) (lf 811083) (lf 811083)) (lf 3375461))) (node (node (node (lf 1597603) (lf 95666571788334) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 981896874993221684) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 1022421580158320678) (lf 14966907023) (lf 14966907023)) (node (lf 111830139851395718072385586) (lf 1153011674895384602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3154255887) (lf 117656670355514) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 112158508154938) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 140752723869788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 8560118002699601379364) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3825410071) (lf 1080989262411497479) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 1144034160576266330) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132933) (lf 7674566188674247294990) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 1153042464174211142) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 1035947767908483116) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1022401787874983958) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 999883789738131478) (lf 2056363) (lf 2056363)) (lf 3539307))) (node (node (node (lf 1171591) (lf 95666572329006) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 1035953265466703924) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 140752723509296) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 1153042461221421082) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 139646432919559) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 1144039658134208570) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 6493974566855176880140) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 8117504232420335550502) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576596) (lf 131949717749765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17248542897) (lf 1022407284762116108) (lf 17248542897) (lf 17248542897)) (node (lf 135805189808295) (lf 7674701296663068655630) (lf 135805189808295) (lf 135805189808295)) (lf 3547567)) (node (node (lf 125355399856260) (lf 1080959575597154350) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107537483) (lf 1022405086678351898) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 1153011674626949142) (lf 15906676941) (lf 15906676941)) (lf 3375485))) (node (node (node (lf 1253509) (lf 125353386082356) (lf 1253509) (lf 1253509)) (node (lf 131404458762415) (lf 100063880101942) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 140750239850558) (lf 14430134419) (lf 14430134419)) (node (lf 17249001689) (lf 7674674284960909033504) (lf 17249001689) (lf 17249001689))) (node (node (lf 5570207763) (lf 1144026464464650316) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 981896877275037772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 1153030365653811212) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227925) (lf 1153049059767681072) (lf 3227925) (lf 3227925))) (node (node (lf 1810587) (lf 95665833492524) (lf 1810587) (lf 1810587)) (node (lf 14161600707) (lf 1022405085873045518) (lf 14161600707) (lf 14161600707)) (node (lf 16175145191) (lf 6789077440436839301140) (lf 16175145191) (lf 16175145191)) (lf 3211609)) (node (node (lf 100617059360931) (lf 8043699246124900122670) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140365) (lf 1022407286104293408) (lf 51132727140365) (lf 51132727140365)) (node (lf 2089199) (lf 1153022669743390742) (lf 2089199) (lf 2089199)) (lf 100064618266629)))) (node (node (node (node (lf 1138821) (lf 131950321729580) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1026920777309929524) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 1022421580024102948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8892402629997261095088) (lf 1153040261929697302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 1080963975053443126) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849705) (lf 9371972910223507357750) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419557713788998) (lf 1022438075651555408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347548) (lf 1153042461624074272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838921751) (lf 1080983766262743130) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 1080981566635507798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 8559964868217642598414) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 1153042463637340222) (lf 3440941) (lf 3440941))) (node (node (lf 4228079631) (lf 8321974316) (lf 4228079631) (lf 4228079631)) (node (lf 14430052551) (lf 1022413882368851988) (lf 14430052551) (lf 14430052551)) (node (lf 1958125) (lf 8560145015501272629268) (lf 1958125) (lf 1958125)) (lf 3539301))) (node (node (node (lf 172037) (lf 963865986829303854) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 112158508154932) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 1022435873809694758) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023603) (lf 1153018271965249562) (lf 2023603) (lf 2023603))) (node (node (lf 11745239183) (lf 125353251864634) (lf 11745239183) (lf 11745239183)) (node (lf 100067571941522) (lf 1035945568885194810) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061472918) (lf 17181925598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 1153029267752779812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972893717) (lf 1144039658604183652) (lf 5972893717) (lf 5972893717)) (node (lf 17114325175) (lf 1080989263216902244) (lf 17114325175) (lf 17114325175)) (node (lf 1062977070778040484) (lf 8560009904213916385294) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178809) (lf 1153040265822011472) (lf 3178809) (lf 3178809))) (node (node (lf 11476983971) (lf 1080989262411497516) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 1022418280549646358) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 6493974572352735019030) (lf 7584194661) (lf 7584194661)) (lf 3441009))) (node (node (node (lf 204817) (lf 100064484048948) (lf 204817) (lf 204817)) (node (lf 25841409253391) (lf 1080990361923141684) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579089) (lf 1022431476971077688) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 999889287967440928) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456911) (lf 981896878013235276) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091763) (lf 131949717749818) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584816600607743361050) (lf 1153009474932572172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 8560118009296671146032) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 1144046255204073477) (lf 14698111123) (lf 14698111123)) (node (lf 2105529) (lf 1022421578413490188) (lf 2105529) (lf 2105529)) (node (lf 9076843046387410583718) (lf 1153025967741452302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661)) (node (node (lf 56628540153895) (lf 7527091332868290822190) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980235) (lf 1022418280818081818) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 1153012774138593302) (lf 8523751535) (lf 8523751535)) (lf 3473789))) (node (node (node (lf 1384593) (lf 131950455947316) (lf 1384593) (lf 1384593)) (node (lf 105015105872015) (lf 8412634131997808754742) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352149) (lf 1022431477776384068) (lf 14564352149) (lf 14564352149)) (node (lf 17248886969) (lf 7674701306558673305632) (lf 17248886969) (lf 17248886969))) (node (node (lf 10403111059) (lf 1026938371710943318) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 9371972922318135263308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 140752387670028) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 1153025970560024632) (lf 3162391) (lf 3162391))) (node (node (lf 1319053) (lf 119852807651372) (lf 1319053) (lf 1319053)) (node (lf 11953832472922519257092) (lf 1022418280012775438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241481) (lf 5903651739295679725588) (lf 15638241481) (lf 15638241481)) (lf 3391835)) (node (node (lf 6715398561535624495238) (lf 8043744282121173909550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344237589254090412032012) (lf 1022421579755667488) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 999903580947726358) (lf 62129856913457) (lf 62129856913457)) (lf 95666437472300)))) (node (node (node (node (lf 1204359) (lf 9060712492) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 112155286782004) (lf 11879653541) (lf 11879653541)) (node (lf 14966988999) (lf 1022435873675477028) (lf 14966988999) (lf 14966988999)) (node (lf 974965) (lf 140752387751958) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 100063880069127) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1080963974449463350) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 140754334384208) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 1153012775078117412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 819738705199775878) (lf 119855089664007) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 8855464095949909688410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 7674539167076483022862) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 1153030369411907652) (lf 3457327) (lf 3457327))) (node (node (lf 1288063580436086798) (lf 1026932871938015276) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 15503909063) (lf 1022431474555158548) (lf 15503909063) (lf 15503909063)) (node (lf 1941675) (lf 1153035863748902932) (lf 1941675) (lf 1941675)) (lf 3457383))) (node (node (node (lf 1220741) (lf 1026916381612605486) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 1080981565829988404) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770662473870) (lf 1022418282294476848) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859795) (lf 7674701303260138422298) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 131950321729594) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1026940568519524410) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401625) (lf 7010402336126691033100) (lf 5973401625) (lf 5973401625)) (node (lf 2105599) (lf 140752387866660) (lf 2105599) (lf 2105599))) (node (node (lf 10268893333) (lf 126452159528965) (lf 10268893333) (lf 10268893333)) (node (lf 1564857) (lf 9372026979807314968678) (lf 1564857) (lf 1564857)) (node (lf 1892455) (lf 1153011674090078222) (lf 1892455) (lf 1892455)) (node (lf 3309881) (lf 1153049061915164752) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 126452159529004) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1022431474689376278) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 7674566193072293806102) (lf 8389501029) (lf 8389501029)) (lf 3391859))) (node (node (node (lf 598057) (lf 112155286732807) (lf 598057) (lf 598057)) (node (lf 91277957880799342247591950) (lf 1144046255204073524) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839151171) (lf 140752723574840) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 6789194540624220913696) (lf 2023639) (lf 2023639))) (node (node (lf 14026940557) (lf 1035940071326973957) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 8412679180088710447180) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 8117360102938608271372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1153025970023153712) (lf 3260685) (lf 3260685))) (node (node (lf 10805797005) (lf 139646433460229) (lf 10805797005) (lf 10805797005)) (node (lf 12416589985) (lf 1022435872064864268) (lf 12416589985) (lf 12416589985)) (node (lf 57731273498697) (lf 1153035863346249742) (lf 57731273498697) (lf 57731273498697)) (lf 3342663)) (node (node (lf 88858040197222780681601030) (lf 918829986595946542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 8117360108436166410262) (lf 8523735087) (lf 8523735087)) (lf 3383707))) (node (node (node (lf 1646761) (lf 139646903238708) (lf 1646761) (lf 1646761)) (node (lf 8781442908838841073806) (lf 8043744286519220420662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836757) (lf 1044959921273897028) (lf 14832836757) (lf 14832836757)) (node (lf 140753999036600) (lf 8560145022098342395936) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161240211) (lf 1080981567239487574) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 9372026965513663807564) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114587355) (lf 7010429358823966933006) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 1153042463234687032) (lf 3408159) (lf 3408159))) (node (node (lf 14832279693) (lf 139646432870444) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311491) (lf 1022435872199081998) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 7010483405318030360596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539291)) (node (node (lf 8486322024707295297670) (lf 981880384600621102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1022435873407041568) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 7674728322658879438870) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 8925954092))))) (node (node (node (node (node (lf 548871) (lf 125353251864620) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 9371981913024715604014) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 140752723378208) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057660081) (lf 8117459187627968741398) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2885787659) (lf 918834388467810358) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365777) (lf 9371909859828724056118) (lf 26941189365777) (lf 26941189365777)) (node (lf 118761350267028) (lf 1022438074980466758) (lf 118761350267028) (lf 118761350267028)) (node (lf 1024123) (lf 1153030366995988512) (lf 1024123) (lf 1024123))) (node (node (lf 1243022086067363844) (lf 1144031962022789206) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416639145) (lf 981902374833176662) (lf 12416639145) (lf 12416639145)) (node (lf 6241787937) (lf 6789077437138304417806) (lf 6241787937) (lf 6241787937)) (node (lf 3260709) (lf 7969930293024530235454) (lf 3260709) (lf 3260709))) (node (node (lf 2214813711) (lf 1080963973643681836) (lf 2214813711) (lf 2214813711)) (node (lf 8412634141899923931268) (lf 140752723230734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909411) (lf 7010555462912068419604) (lf 909411) (lf 909411)) (lf 3473761))) (node (node (node (lf 1597579) (lf 819750798618968110) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 8321974324) (lf 15637881001) (lf 15637881001)) (node (lf 14966939847) (lf 140754334023716) (lf 14966939847) (lf 14966939847)) (node (lf 811091) (lf 999887088541499418) (lf 811091) (lf 811091))) (node (node (lf 13758505101) (lf 1144014369970962486) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 1026932871938015290) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 140754334449752) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832075838) (lf 8560081973902582349860) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 9371981937213971415130) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 6789122473134578204686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 1153035867104346182) (lf 3375413) (lf 3375413))) (node (node (lf 1319065) (lf 117656066375724) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 1044959918052671508) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 7010456384819777716246) (lf 1859787) (lf 1859787)) (lf 3441003))) (node (node (node (lf 188423) (lf 95665833492485) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 1080983764853276724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7583965201) (lf 1022438073504071728) (lf 7583965201) (lf 7583965201)) (node (lf 8389566517) (lf 999913476820959258) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 8321974279) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 1035953265466703930) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 8117243009348296425484) (lf 1777865) (lf 1777865)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 1144040758115811430) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 1022399588180606988) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563297027211302) (lf 1153018271159943182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3506491) (lf 140752388325468) (lf 3506491) (lf 3506491))) (node (node (lf 92370051022980) (lf 95661404356654) (lf 92370051022980) (lf 92370051022980)) (node (lf 15638077641) (lf 1044959918186889238) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 1153009475603660822) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 1384583) (lf 119852807651335) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 1026920777309962294) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728707) (lf 1022435875420307518) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 999895885037305888) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1080976069815566412) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 8412697194487219961932) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 1153025967607234572) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 1153040263674527792) (lf 3293455) (lf 3293455))) (node (node (lf 14832328853) (lf 95661404307500) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 140754333827084) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960214593576) (lf 1153049057485979662) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408215)) (node (node (lf 100616656707747) (lf 1080959575597203502) (lf 100616656707747) (lf 100616656707747)) (node (lf 51132458688525) (lf 1044959918455324698) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718439) (lf 8117396137233185439766) (lf 17114718439) (lf 17114718439)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 126452763508780) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 100059450884148) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 1022413883442593828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419117745) (lf 999913476552523798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403029131) (lf 981884783385329718) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 9371927874227233570870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 140752723689542) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 999917875270189088) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1035947767908483077) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9371972927815693402198) (lf 12416639129) (lf 12416639129)) (node (lf 193520221159456) (lf 7969669057857863204878) (lf 193520221159456) (lf 193520221159456)) (node (lf 3260711) (lf 8117540274411494113342) (lf 3260711) (lf 3260711))) (node (node (lf 4228128783) (lf 125351036928044) (lf 4228128783) (lf 4228128783)) (node (lf 12027664485213765386246) (lf 1022401787740766228) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 811051) (lf 1153022669609173012) (lf 811051) (lf 811051)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 918829990421299246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1026932871938015284) (lf 3959791659) (lf 3959791659)) (node (lf 16040648847) (lf 1022424878693253158) (lf 16040648847) (lf 16040648847)) (node (lf 2056439) (lf 999890387076431898) (lf 2056439) (lf 2056439))) (node (node (lf 3154239499) (lf 117656804573242) (lf 3154239499) (lf 3154239499)) (node (lf 3959840803) (lf 1144026463994478650) (lf 3959840803) (lf 3959840803)) (node (lf 8191327264458147414166) (lf 140754334482524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773386943) (lf 7674701308757696561188) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972893719) (lf 1080989263955099748) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 8855473108646722584676) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132901) (lf 7969714093854136991758) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 140752388145222) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 119855089664044) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1022405086409916438) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 8559982887014198624278) (lf 1663147) (lf 1663147)) (lf 3285391))) (node (node (node (lf 1237127) (lf 1144009971790233646) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 1080989262411497524) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 140754334122032) (lf 16174948553) (lf 16174948553)) (node (lf 8523800663) (lf 140752387784730) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 139647037456442) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 1080990361923141690) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374922) (lf 7010483400919983849484) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227913) (lf 1153040263003439142) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 131950321827952) (lf 1269787) (lf 1269787)) (node (lf 17248542881) (lf 1022408384273760268) (lf 17248542881) (lf 17248542881)) (node (lf 9076870068535266394310) (lf 8117423154432903200782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195205)) (node (node (lf 125355601207428) (lf 95665833541678) (lf 125355601207428) (lf 125355601207428)) (node (lf 1679563) (lf 1022407285701640218) (lf 1679563) (lf 1679563)) (node (lf 131957302001868) (lf 6789149499130388987926) (lf 131957302001868) (lf 131957302001868)) (lf 3391869))) (node (node (node (lf 1384581) (lf 126452763508788) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 1144014369366425654) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 140752723623998) (lf 14698569923) (lf 14698569923)) (node (lf 16577798361) (lf 999900283083882528) (lf 16577798361) (lf 16577798361))) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 9371927886321861476428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 1153035863212032012) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 7674701319752812838968) (lf 3277077) (lf 3277077))) (node (node (lf 10805747853) (lf 1144009971319816236) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 1022407284896333838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 7010438369321756573716) (lf 15638257865) (lf 15638257865)) (lf 3277145)) (node (node (lf 127005338427555) (lf 8412634127599762243630) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458639373) (lf 1022408385615937568) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718383) (lf 7674701301061115166742) (lf 17114718383) (lf 17114718383)) (lf 100064484048903)))) (node (node (node (node (lf 1204357) (lf 131948911886343) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 1080963973643681844) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 1022424878559035428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107209818288) (lf 999920073622388758) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11476885643) (lf 1080963973643681799) (lf 11476885643) (lf 11476885643)) (node (lf 11879702673) (lf 8855473083357955145782) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 124809469624400) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756268) (lf 140752387833888) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84023517546404981246148614) (lf 1080983766396960858) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751532957909018) (lf 9372026971011221946454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827491) (lf 1153003977508569102) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 1044957172092174398) (lf 3457325) (lf 3457325))) (node (node (lf 4228046863) (lf 139646432919596) (lf 4228046863) (lf 4228046863)) (node (lf 15503794375) (lf 1022418280415428628) (lf 15503794375) (lf 15503794375)) (node (lf 1941731) (lf 1153025968144105492) (lf 1941731) (lf 1941731)) (lf 3359079))) (node (node (node (lf 303109) (lf 981880385204600878) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 1144026463994478644) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074081079438) (lf 1044959919260631078) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056419) (lf 7674674281662374150170) (lf 2056419) (lf 2056419))) (node (node (lf 11745222795) (lf 125353386082362) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 1080981565829988410) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 140753059471464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 1153030367264423972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825475609) (lf 1144039658738401380) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 9372026978707803340900) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 1153009475066789902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211577) (lf 999920077514702928) (lf 3211577) (lf 3211577))) (node (node (lf 12013854883) (lf 125352647884844) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1022421579084578838) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 6789122477532624715798) (lf 8389533805) (lf 8389533805)) (lf 3457393))) (node (node (node (lf 335889) (lf 100064618266676) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 126452159529012) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823225868432) (lf 1022435875017654328) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986667575) (lf 1153011675298037792) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940559) (lf 1026932874152804428) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 1144046255204073530) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388194831515674) (lf 999889286625263628) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 1153022671488221232) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 1144046255673950320) (lf 14698111115) (lf 14698111115)) (node (lf 1450145) (lf 1022424876948422668) (lf 1450145) (lf 1450145)) (node (lf 9076870067985174806694) (lf 1153029266276384782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 56628003266595) (lf 8412535048407959912494) (lf 56628003266595) (lf 56628003266595)) (node (lf 1663171) (lf 1022421579353014298) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 6789194535126662774806) (lf 7584210991) (lf 7584210991)) (lf 3506557))) (node (node (node (lf 1646737) (lf 8926494772) (lf 1646737) (lf 1646737)) (node (lf 131404458745999) (lf 8855355989767643299894) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832787653) (lf 1022435875822960708) (lf 14832787653) (lf 14832787653)) (node (lf 17248755897) (lf 7969849211738563002400) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013723795) (lf 1026938371845161046) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1035940072803582028) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 5534689832924518449166) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 999906881764360248) (lf 3211543) (lf 3211543))) (node (node (lf 14832377997) (lf 125351036878892) (lf 14832377997) (lf 14832377997)) (node (lf 11953940559313576148996) (lf 1022424877082640398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 7674539170375017906196) (lf 15638241449) (lf 15638241449)) (lf 3440987)) (node (node (lf 8486285992611741450374) (lf 963865986091106350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 1022424878290599968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 8560145016600784257046) (lf 62129454063665) (lf 62129454063665)) (lf 8925904940)))) (node (node (node (node (lf 1335431) (lf 139646903238700) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 119852807700532) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 1022438072698765348) (lf 14027382927) (lf 14027382927)) (node (lf 958547) (lf 1153049058022850582) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 100064618840118) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 1022438076188426328) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 6789194542823244169252) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 119855828140122) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564735) (lf 1026940570130219098) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 999883789201260558) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 1153035866970128452) (lf 3211569) (lf 3211569))) (node (node (lf 1288063580033433614) (lf 1080976068271767596) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8486466154191170060422) (lf 1130517865612050452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 1153042460818767892) (lf 1958115) (lf 1958115)) (lf 3211625))) (node (node (node (lf 1351813) (lf 1035923580733145134) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 117656066375732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022421580829409328) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 999903581216161818) (lf 1859763) (lf 1859763))) (node (node (lf 2214731791) (lf 131948912001031) (lf 2214731791) (lf 2214731791)) (node (lf 64325255864357) (lf 1035947767908483130) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549287205854838808) (lf 1152999579327774732) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249067249) (lf 6789194543922755797030) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805780631) (lf 126452763689062) (lf 10805780631) (lf 10805780631)) (node (lf 1564849) (lf 1144040757646032998) (lf 1564849) (lf 1564849)) (node (lf 57731273252903) (lf 6789149494732342476814) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 999920078051573848) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 1144040757645852716) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 7969714098252183502870) (lf 7315693645) (lf 7315693645)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 112159246352436) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 139646433460276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151123) (lf 140754334187576) (lf 5839151123) (lf 5839151123)) (node (lf 2023607) (lf 7010555469509138186272) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 1035940073407561804) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 8486466156383682871372) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 999895883695128588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 999906881227489328) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 139646903238780) (lf 1319067) (lf 1319067)) (node (lf 17248493745) (lf 1022438071088152588) (lf 17248493745) (lf 17248493745)) (node (lf 62129454243881) (lf 1153040261392826382) (lf 62129454243881) (lf 62129454243881)) (lf 3457357)) (node (node (lf 88859811084653856798556166) (lf 963865983540740142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 1022435873004388378) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 999895884366217238) (lf 16175194343) (lf 16175194343)) (lf 3408255))) (node (node (node (lf 7379454317793767374980) (lf 139646432870407) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651726) (lf 8412679167994082541622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 140752723673156) (lf 14564237461) (lf 14564237461)) (node (lf 140753998905528) (lf 1153025968949411872) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7748434236364146507923) (lf 1080981565829988359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 1144026463994871884) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 17114587351) (lf 1153002877996924942) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 140752388030520) (lf 3490079) (lf 3490079))) (node (node (lf 1810581) (lf 100059450884140) (lf 1810581) (lf 1810581)) (node (lf 15369543875) (lf 1022438071222370318) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 999887088138846228) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 1022438072430329888) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 8117450180428713984022) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 112159112134700))))) (node (node (node (node (node (lf 155659) (lf 125351036813319) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 1080959576402952238) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 140754333990944) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419314385) (lf 999907978994302998) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5033271307) (lf 918834388602028086) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 8412697182392592056374) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960373522580) (lf 1130524466037358662) (lf 120960373522580) (lf 120960373522580)) (node (lf 1040507) (lf 7969930276531855818784) (lf 1040507) (lf 1040507))) (node (node (lf 10268876947) (lf 1144031962157006934) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 9371927891819419615318) (lf 12416639129) (lf 12416639129)) (node (lf 5973352481) (lf 7231799294908138962958) (lf 5973352481) (lf 5973352481)) (node (lf 3309861) (lf 8117504245614475083838) (lf 3309861) (lf 3309861))) (node (node (lf 4228128795) (lf 100063880069164) (lf 4228128795) (lf 4228128795)) (node (lf 1630279) (lf 140747018821646) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1153018271562596372) (lf 909387) (lf 909387)) (lf 3490145))) (node (node (node (lf 1335443) (lf 819750798753185838) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 139646432919604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13624729743) (lf 1022413883576811558) (lf 13624729743) (lf 13624729743)) (node (lf 811059) (lf 1153009475872096282) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 112159112134714) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 1035940071326974010) (lf 3557187619) (lf 3557187619)) (node (lf 122609976533143) (lf 124809469722716) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 1153018272636338212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 1080983765658763354) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 7231844330904412749838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 1153040265150922822) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 1144031961552699436) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 140752723279892) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 7231817313704694988822) (lf 1859755) (lf 1859755)) (lf 3457387))) (node (node (node (lf 319495) (lf 95666438111278) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 119855089664052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716465226405969936) (lf 124809469362224) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564533) (lf 1153035864151556122) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 9060712506) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 1080989262411497530) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777817) (lf 999881590043754508) (lf 1777817) (lf 1777817)) (node (lf 3383707) (lf 1153022670817132582) (lf 3383707) (lf 3383707))) (node (node (lf 14563942553) (lf 1144040757645852679) (lf 14563942553) (lf 14563942553)) (node (lf 17248542905) (lf 1022401787203895308) (lf 17248542905) (lf 17248542905)) (node (lf 128108608413863) (lf 7010591488410552565774) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 1153049062720471132) (lf 3522875) (lf 3522875))) (node (node (lf 1026913085091496068) (lf 918829986595897390) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 140752723296278) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 7010501420816051503126) (lf 16175177957) (lf 16175177957)) (lf 3187075))) (node (node (node (lf 1646727) (lf 119855827861556) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1035927976698921014) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 138003609010238) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 1153018272367902752) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 112159112527948) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8486484170782192386124) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 999906878811570188) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 1153042462697816112) (lf 3178773) (lf 3178773))) (node (node (lf 1269901) (lf 981880382318559276) (lf 1269901) (lf 1269901)) (node (lf 13356277955) (lf 1022398488803180558) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 5682272796012252938260) (lf 132506789404901) (lf 132506789404901)) (lf 3424599)) (node (node (lf 100617059377319) (lf 95665833590830) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140421) (lf 140752723329050) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958119) (lf 999900282412793878) (lf 1958119) (lf 1958119)) (lf 95666437472263)))) (node (node (node (node (lf 548883) (lf 126450682658823) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 918834384642424884) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1022418281489170468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 1153035863883120662) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403045515) (lf 1026920779524898870) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 8855464076158700388406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 47834326425623) (lf 140754334302278) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056411) (lf 1153040262600785952) (lf 2056411) (lf 2056411))) (node (node (lf 5838675991) (lf 1035947769988956250) (lf 5838675991) (lf 5838675991)) (node (lf 1515689) (lf 1035945570361720918) (lf 1515689) (lf 1515689)) (node (lf 193519952724000) (lf 8117243010447808053262) (lf 193519952724000) (lf 193519952724000)) (node (lf 3309863) (lf 1153040264614051902) (lf 3309863) (lf 3309863))) (node (node (lf 1812127759) (lf 126450682773548) (lf 1812127759) (lf 1812127759)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 7674701299961603538964) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 1089541) (lf 918829990555516974) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 1035940071326974004) (lf 3020251147) (lf 3020251147)) (node (lf 16040845455) (lf 1022425978204897318) (lf 16040845455) (lf 16040845455)) (node (lf 2023651) (lf 7010555466210603302938) (lf 2023651) (lf 2023651))) (node (node (lf 9961448974183116652550) (lf 119855693643834) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388643) (lf 981902372551442490) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 127558584352872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 8560145024297365651492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214797333) (lf 125353252061284) (lf 2214797333) (lf 2214797333)) (node (lf 8523341871) (lf 1035953266943115364) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 8117288046444081840142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473719) (lf 1153049061244076102) (lf 3473719) (lf 3473719))) (node (node (lf 11476967587) (lf 1144034160575987756) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1022407285433204758) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 1153006177068728342) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375473))) (node (node (node (lf 1368199) (lf 1144009971319816199) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 125352647884852) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 1022421581366280248) (lf 16174948497) (lf 16174948497)) (node (lf 8523800631) (lf 6493992592248802672672) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731956877) (lf 963882479369502796) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 126452159529018) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 7674566187574735667212) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3260681) (lf 1153042462026727462) (lf 3260681) (lf 3260681))) (node (node (lf 6107127819) (lf 131949717749767) (lf 6107127819) (lf 6107127819)) (node (lf 1515697) (lf 1022413881831981068) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394278) (lf 999903580410855438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227973)) (node (node (lf 1368103) (lf 1144009971319865390) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1022408385213284378) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1646725) (lf 126452897726516) (lf 1646725) (lf 1646725)) (node (lf 96218744414351) (lf 7896125297933001785398) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836819) (lf 140754334236734) (lf 14832836819) (lf 14832836819)) (node (lf 16577667257) (lf 8560118000500578123808) (lf 16577667257) (lf 16577667257))) (node (node (lf 10134659219) (lf 981902375437156438) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8855464088253328293964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1153040261258608652) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 999903583229427768) (lf 3293461) (lf 3293461))) (node (node (lf 1319061) (lf 100059182432300) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 1022408384407977998) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 7674521155976508391444) (lf 15638257833) (lf 15638257833)) (lf 3342681)) (node (node (lf 127005875298467) (lf 918829989817319470) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551661581) (lf 1022413883174158368) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958063) (lf 7969849206241004863510) (lf 1958063) (lf 1958063)) (lf 119855827861509)))) (node (node (node (node (lf 1335429) (lf 131950455947308) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 100063880069172) (lf 12416524455) (lf 12416524455)) (node (lf 14966989003) (lf 1022425978070679588) (lf 14966989003) (lf 14966989003)) (node (lf 9445818464106941382832) (lf 1153042460952985622) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13624369291) (lf 1080963975187660854) (lf 13624369291) (lf 13624369291)) (node (lf 16174686383) (lf 1035927978175676470) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713690646) (lf 1044959922079203408) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436586065756252) (lf 1153049058693939232) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 118209782161559) (lf 119855089664005) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751532957843482) (lf 1144031961553010774) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843875) (lf 6493947546356924235790) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 140752388079678) (lf 3522861) (lf 3522861))) (node (node (lf 1288063580436119574) (lf 963882476215304236) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 15503777987) (lf 1022421578950361108) (lf 15503777987) (lf 15503777987)) (node (lf 2056429) (lf 999906879348441108) (lf 2056429) (lf 2056429)) (lf 3408231))) (node (node (node (lf 565253) (lf 981880385338818606) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 981902372551442484) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 140752723427366) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056403) (lf 999900282681229338) (lf 2056403) (lf 2056403))) (node (node (lf 783705509597364358) (lf 126452763508794) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579221) (lf 117656066375738) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 5903597691702104670220) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 1153035864822644772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972959257) (lf 1080990361923141637) (lf 5972959257) (lf 5972959257)) (node (lf 140200551833775) (lf 1144039658134405220) (lf 140200551833775) (lf 140200551833775)) (node (lf 1044961022799544484) (lf 7010501416418004992014) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227961) (lf 1153042464845299792) (lf 3227961) (lf 3227961))) (node (node (lf 12013887651) (lf 1144039658134208556) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1022424877619511318) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 7231844335302459260950) (lf 7584194637) (lf 7584194637)) (lf 3482023))) (node (node (node (lf 598033) (lf 8925954100) (lf 598033) (lf 598033)) (node (lf 61026049777679) (lf 1144040757645852724) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1022438074040942648) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 6789149504627947126816) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 1026932871938015239) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 139646433460282) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1153011673955860492) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 8117423173124600873008) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 1144046255204073479) (lf 119857170497674) (lf 119857170497674)) (node (lf 2105521) (lf 1022425976460066828) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 1153030365788028942) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 56628540137507) (lf 819750798014988334) (lf 56628540137507) (lf 56628540137507)) (node (lf 1794251) (lf 1022424877887946778) (lf 1794251) (lf 1794251)) (node (lf 8523735143) (lf 7010555464011580047382) (lf 8523735143) (lf 8523735143)) (lf 3539325))) (node (node (node (lf 1384601) (lf 8321925127) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 918834387863830582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832787605) (lf 1022438074846249028) (lf 14832787605) (lf 14832787605)) (node (lf 15638143161) (lf 8117423164328507850784) (lf 15638143161) (lf 15638143161))) (node (node (lf 14161207443) (lf 1035945570965700694) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 9371981929517390020684) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967070935) (lf 5682263785514463297550) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 1153035866164822072) (lf 3326231) (lf 3326231))) (node (node (lf 1810593) (lf 131948911951916) (lf 1810593) (lf 1810593)) (node (lf 11953940561512800755716) (lf 1022425976594284558) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175145161) (lf 1153006176934510612) (lf 16175145161) (lf 16175145161)) (lf 3473755)) (node (node (lf 8486322021408760414342) (lf 8412697177994545545262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 1022425977802244128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992464) (lf 1153025968278323222) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490021383)))) (node (node (node (node (lf 1597575) (lf 139646432804871) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 125351036928052) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 124809469263908) (lf 16040845521) (lf 16040845521)) (node (lf 958515) (lf 6493974574551758274586) (lf 958515) (lf 958515))) (node (node (lf 9887797105876965343236) (lf 1144014369366392837) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961229026295952) (lf 1144014369366966326) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881943) (lf 124809469689944) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832141422) (lf 7010555471708161441828) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7896026202252887867526) (lf 1144034161046044762) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 9371972930014716657754) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 8559982882616152113166) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 1153042464039993412) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 112158508154924) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1022435872601735188) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 140752387735572) (lf 2056431) (lf 2056431)) (lf 3309929))) (node (node (node (lf 1613957) (lf 1080959577006932014) (lf 1613957) (lf 1613957)) (node (lf 11068262641749675245580) (lf 1144031961552699444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583965261) (lf 1022424879364341808) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 8560145018799807512602) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 131950455947322) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741530148) (lf 1080983764853276730) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777879) (lf 6051198665889813790732) (lf 1777879) (lf 1777879)) (node (lf 2105585) (lf 8560081975002093977638) (lf 2105585) (lf 2105585))) (node (node (lf 12416393367) (lf 126452159528967) (lf 12416393367) (lf 12416393367)) (node (lf 1564833) (lf 1144046255204171888) (lf 1564833) (lf 1564833)) (node (lf 108203214782563847118798918) (lf 1153012773601722382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 1153042465382170712) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 131949717749804) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 1022438071759241238) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 8117288050842128351254) (lf 7315693613) (lf 7315693613)) (lf 3473779))) (node (node (node (lf 1106053) (lf 117656670355508) (lf 1106053) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 918834384642457654) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586579) (lf 1022424880303865918) (lf 6107586579) (lf 6107586579)) (node (lf 17114783975) (lf 7231916398394055458848) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1035940073541779532) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 8855401037858544992332) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 1153018271025725452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 1153029268558086192) (lf 3162383) (lf 3162383))) (node (node (lf 14832378011) (lf 139646433460231) (lf 14832378011) (lf 14832378011)) (node (lf 17248493729) (lf 124809469067276) (lf 17248493729) (lf 17248493729)) (node (lf 62129454227529) (lf 999920073085517838) (lf 62129454227529) (lf 62129454227529)) (lf 3490125)) (node (node (lf 88859811120682653817520134) (lf 981880382318657582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1022438072027676698) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 1153018271696814102) (lf 17114734831) (lf 17114734831)) (lf 3441023))) (node (node (node (lf 1138699) (lf 139647037456436) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715618958) (lf 8486466144289054965814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832672917) (lf 140754334285892) (lf 14832672917) (lf 14832672917)) (node (lf 135255501242552) (lf 7305793446681575456800) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 8412697199984778100822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652943790294) (lf 5682272792713718054926) (lf 139652943790294) (lf 139652943790294)) (node (lf 3522847) (lf 1153029269497610302) (lf 3522847) (lf 3522847))) (node (node (lf 1810573) (lf 963870381587218476) (lf 1810573) (lf 1810573)) (node (lf 13758963909) (lf 124809469083662) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 1153009475469443092) (lf 893027) (lf 893027)) (lf 3375457)) (node (node (lf 2751782949) (lf 1026916380874407982) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 124809469231136) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074449) (lf 999906879482658838) (lf 132507192074449) (lf 132507192074449)) (lf 112155286667271))))))
set_option maxRecDepth 524288 in
private def p27626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2828c04b00a210d2637c59f0c2218b48274b0b8442071246ac62d0b3e15dc30783c30cf11e1e06f807c87df18b4637867d07de1e1c0a38c068f0f0fbc3168c6f0cf615dc2bc90511616301c3c3905d02ee32b23c3c5a90b3e185446a80dd0f0d0fbe3168c6f0cf619f48288b0b0b3e317482b905b07de185446a862d0cf615dc2bc85a90b3e0a743c3c07d1f3e012c21a43ef826a15ac2bb85790c16313410680c920ba32b425b847918fe00dc656843d0d0632cc284842108361e1c2248b89191e1e2402183a10faa1f8c0bf8fb10d3240845b2903b07de2a9a82ec68f09d2242c22984ed15c9416e3168c6f20b3131c33e50578c5a31bc33e84c70d1a41443168c6f0cf615e42bb9053126a24cc2cf904920ab113c30a490b9216242403e4f979eca1caa637d0570ad615dc11290510b56167c19d834f06220c246378615189a113c7cb9055187209e41268838a0ab1a3418890531f0e415445a832710751b3e36781010f5a1bb23b1c6cd0f861d8a46acc9b0b5200fc01c840f18fe2d941f488d4a0af167c1a78610a0ab16ac2cf8fab00fa012c14047038f861c0a829c933126a01f2828c62d0b3e15c4308904f869e19ea826c0d500f92c2e826859f0d061a3459b868f163a2b24194862d209e19f433d85790aee15ac5978b0b067a1852585c64b0bae24c44978449089e2bc403e84e70796130c3538b0b0fba3f84814504f867641363468b3715920ca4637504b829201f2824c29d053601f2823c22d062d411618b903f09a9410e17982eb01e604fc08e50418d120aac0a88f71099e40fe3a3874b0ef540f6346865f0bca1ac281dc68b06463fe280dc65520351d9e3e28766a073052411080e100f940de3a58746a06b1edc3cd4fbf8d160c8c7df50338d160aac1908312a0630e6c2a646a18fb21cf434386a10c460c4a817c3050f9540b62fc828304f140ae22c84cea053116426650278d16054426850258efe1432811c7cf0f01408632585d70d3d407e2d2863b09c140761eb85aea037044c1684fdf9f163f7a80cc4490869405e1e6840aa02b0f0403e5013830a0972808c3d108c613bc2704faf9f5e017239bc7c30e6d1cee3be873aa01f116424a500d8b92183a805c5d30d3d40263d38590a00f177c3574ff387ae3fca802c1131c35400e33086ae8d871b0c3e64fcf8d120f2c2e08fce8d8f1b1c3e58694a0030e0c2054ff19fe21d9a7ffc7db0ee13f7e34484d1099e161c7ef46a58d0e1a927fec39b1d053fee2ef86b49ff3193c3514f8b8d0a1f643ee86c70d861f2c3b98f8a8d8b1b143c34ff781e6048a7fac5d31f093fa62e18fe90d3d12ce2328467005912b6259863109593fce2f085ae9fe31f143ef43d587b20f5401646938d0e1a4c7f7cfc51fdb1a1c32585d70d41151628b85449fd7146c2f3839b0cca15527f4cfc50d313f9e19b86b09fcb086410985329f93169410c82131f913f8e28d851f03e93d567aa869e8f431b1c3d085908ef31b143bc4fe18f9e1dca1e7c3d3079e00b27bbcf770ee53f0e7e187de9fbf188434f4fdd8a3a147c0164fdb8fa61d763db875c9fb317e47ebc7cd0f9e1ec2754c21104163aa27eacf4f0f5d3f4e22c811309313f461e586871f9f1f7436187730fb21b1c3e584eb0d2618742664fcd8ba63f2e34386a09f9316642994fc7815210d27e2cfb70fb13f0e3e287989f8308ac14382589f7f0aac1894fbd84620aac18d469f8d0e1a7a7ddc43d0bed3ee63b88fb78fb61f2a7dac7b70e35097e3438231064e097c353871b0f6e1f827d9c65d061219fa7d8c30100ba1ce47d7c7ad0d9d3eb6158864101ee0bb20e3c03d0426071a7a6c11b0cd20472741c6671e993a062a383bb1f45071e0d681c69cff39fc1d183a11d0139fe74183a91cfd3e8e0278fa29f57013c10b807c9f53083417d4fa789b616ba7d2c3d10b5d3e8e0fb802b07393e8630384549f3f01441dd807c9f3b3a5c2fa8e8a9f37394c3548e548e031f243804f95809e3e527ccc213009e06b40fb4f97809e085c7cac1f7002e01f27c9c04f042a07e27c8c68d0cae3e227c7c6851f1a134418a87710c3e1b1c3e5869a9f1b1a1439e87450d8e1b143e587791f17133c268861d0b021a6a7c4c5ed066a1ac27c3c30f062201f27c2c6870c9e0cb43534f83878a01f27c0cf810d361f2c363873d0f720c4c2c6862a9f0315fc2c1862b06263dfe3de87c50e810c163ed873c83cb0abc18281e505d53df634382ab0c9e0c6c7b386a09ef7079c148827e9ef33dbc2844f778d861f727aec5150c8e16fc7ae4f758a3214c27b9c3bf0cf13dc60a8831a9edf3d3c3bf4f6d8226065a7b5c68f08d213dc1eb84dc9ed31a3c23484f707ae138a7b1c519070614e2529c6450b861a524dccb3b13720ca456649b996762b343438b3913721f2c363873d0fb21a8c35286230b120c4a4dcc6871372191452949b98d2a170c4dc4f5b8d0e3da239fc6871ec61b1c3e58f5b0e7e1b0c3ee8f698d461a9430d857d0d293d6e18a861f1eb53d9e3ee8f658f9e1cfa7b1c6870e7a1f6418a86230d453d8615283129ebf14547aec1bf0a513d6e18b85830d293d6634387710ee61b1c36187cb0fba1a4c2be869e9eaf054411884cf0c520c6a7aac5910fba1f3c3d14f5385560c627a8c68902a20c5a7a7c7db0fb13d3628d85e903e215527a5c6630d6d) (q (ReplayFast.packedGroup 6 0x1ef60df8eb08e371c6c3f9479ba0461f3238dd075064a1fea142c7290d0a00fc12e805f002e01b418e8285058607cc830879b104621a442b886d0a2a08c4155871b06251e6e02f806d002e1ca414282c303e6418418e8685007e097483b87bd107222cc492822b1ec2145c38dc1d90ca617643a187b70e361e6c2f082591f6e15023dec729050a41dc2e182a30c8a017c0368017058607cc830831d0d0a00ec01f85151efe20a441e822d0626194c39e87410fb61f143e587bd20e53dfe394828520ee06fc00b85c30c8a017c03682c303e60c74342822b1efe3d8439e87db0bc23fa27bfc1bf20c200f47bf88b6993707642a04285863a00fc12e90790b860a14411886910a6215c1158643066621ec3f6c5db0d431a1435042858b860c74342803f04ba00bc3228c9b1102223c3f6882504620a947b08515037e1cf43ed878b0e221c94293852904820afc160820f075a0a1483dc1311f61326e18e8685007e097464d883911663d8439e87db0f96294a64dc65d0c8a170c18e8685037e326c41482a5045a0c4c39e87db20dd326e0df801300d2017c05b801700da41ec0fa833d193541ee01e8d3b067a3a6c1278ea6a0f31fd483bc31d20eb1914342803f04ba1fcc3fd88051ec216ec36350738d3618ac2728457090d41c601e8eb0a0df14543c587250a4e0afc2ab82f50cf541b632185bb20cf1a1434a50618a361f62828c65717913fa628a878b0e22149c1208fb78aae0a0c30847158f6e1c5234bc6850d2d3d861188f608fb315ac32c87d8993715ac2ee86108d431a547db86a08ec7135c0ab46c78d8e1cf2394c7630ad624f42ab803f04ba24bc39485e310320a5c7c8895d193621d42eb864b0d0e16fc28a86470a4e1e2c3ed873d0f2a3fa42a081cf04f208a446182a506520c4a64dc1bf10e91ca639487630ad624f42ab803f04ba24bc28a88470bb2326c82888990ca607642a087950fb61e2c2ab803f04ba24bc28a88750c8e149c2df8818a0af0acc320505190ea0c2432e884700da017c3b1856b002e07d464d8557007e097449785150c8e0cfc17582a111861a2c11888190b7e149c3c587db0e7a0c9418947bb8d1608c418f83128f23118c24347298ec6155c01f825d125e14543dd88190b7e0a5c7c8895d10ea191c0df85270f161e443ed87b70e7a1ca47f4836305ea0c2415f906111853fa6198889911863e4e1168fbe98170afc46ac7910f6e1ca23ddc7630ad6017c00b806d108e07d464d88750ec615ac49e85d90aae00fc12e892f0a2a00ec01e864711aa226432981d90546302c2a087950f2e1f6c3e7878b0f76149c31585bd08ae239c27a848691ab00fc12e892f0c8e1d8c2ab851506123e4c1b18819063a0ccc2df822b12ba230c2938687054a23543c94f938c8e145414188190b7e08ac293878f0f8a1c4c1204f7f83b23a6a652c78f0f8a1c4a64dc875007e097449781bf1031323e2d1861498ff3ed43a14c6f9efe18aa62ec523196930e60ff8c34984b419c02e4c0780ba419c0504bc98bbe1ac25d4c7db0e7a0c4a5b2c5e10c21235681b83128fb317742a7476381ba1d8c4ae86570bbe19ec30883430d611d8e2f0860f087a1d8c31886490cb224f42eb869f0fb21f6c3bf8827807600fc2428487096e13942844763807e1784307843d089219e425f8901096e239c01d87630f4f24643b8c46309e2121a3b1c6870796116427384cd0e331dc43ed877f0a111a0e2f182970c210fbe184865d0cf5097628c85710a61037606e8c6f07de0974224860b0ad61454347868d0d061c642de876312322574461893d10320f2c11685d70b221e9c3db87770f4b0f2c27390268f4712fc2554763807600fc347868d0d0618dc3218487090a139425f8763103a200c40688010796192c7ac90288ec700e401e87628f331edc3c84763989a309411e8b648e3323ac46e88e70ffa234432585d70a7f13a47f4425d81ba00ec01c803f18de15ac2ab83ef0d1e1a3434186370b52167c30a840f04ba121c272853f11d623743fe864b0bae3fa229fc039007e326c63f83e916c90976141851512322574461893d11ce192c2eb82970b7a0f2c40c8847045a0c9c2c887a50f461f143e787990e3214fc12e83871f8d14fe2eb853e8d9b1f0c366805c83731d8c02e40dd8c5a235463785790b3e209c30a83ef20a203742b585210c7218d42d58c9b180e032c652867718ba04d414e807d098605040a18bc9175201140199057191e0e8c14b81cd187230940dc82091f260b0c7d8506b8f1e1f143e85057975200cc065839d00560d9c63f83a9052e30e65e4804518ba04d40fa8c390592080c7d84ca5993618b406e8c070a0e3292132c26503e9037682b80dd0cf91bce3e386f281bb051406e48338f9e1eec315482798de2354227862d104e19f430588331f0d1b3e367805c9067329462686370c5a16ac2cf804d0096013c0288bc9171230e413d8c8f0962093c24688328dd31f24374506980ba0274833c6d70d95209e22786770c1615e4263807d0b3e012c2d5804f04f60134316863905de31746268bc9171230e4164824f104d41960a0811a8e3f1cdc38f506387423ec2830c2a50556285a396c7c50e59417e323905d8f8a1ef431546df8f8e1b7a82dc64b0bae12c41c386a71f8614fa828c5a90b3e414236bc7c90dad415e0a380dd81ba) (ReplayFast.packedGroup 6 0x1a6a840c1850a1941fe3628508a0fb1164275906f8796133282dcd3503163452823c66109fa3f42822c20d1f61410e10d81cca083088c2bd503181e6046a815c3831ee91a4e3688723051d12b62e084ed0d2511ae25684ab08d6046a814c2310635402632b8fd09ff31b0c36040ab81563ef2219c5a108653b36766853d1e4d3f9e1b3839c9fa317ac3574fc1826a3ec27dec0110d913e06323906e9efb1a1c82d4c078062301a7b8c68b20893d5e1928f569ec31a147c04d27845a41e2048c04b012114fe342853e96170c8482047bd8f7a410a298c5190a611f6e01e8b0a8f9f16d47e8425f8bb6097a3e4c68b1ee11f1e1918f7c8f8b145c818430d8d0e0c323e1c68f1a4d1f063468fe68f7f1a2c7b04265809e09923dcc68720551ede34590468f6b1a2481447ad8baa3f023d4c31f1f791e563438ff88a87145c2a143178d160c5a292c5150a49070e01a81c2838300d40e04373806e0dca1bac03706e90276018809c813f00c404f40a18062028208ac0450229040e0198102815f010c05741dd808e07720efc04703bd076e02381da820b00cc0824377806e0dda0f0c04703c104060198100871f01241c7438d80920e321c8c04907211a8e34386a28a83145c2a0478d8f9e1e323c4c7db0f511d5e3ed87948df31f6c37c470d8f5a1c32382c7ad0e091b6e3d686da8e431eb4390474f8f861d3a385c7c30e151bae3e186ea8e971f0c3ab47178e961c5a37fc74b0dfd1da63c487688ebf1e243af46fd8f121bf23cfc7b720111e3e3db87b48e4f1f1439347538f8a1e3a3a4c7490ea51dbe3a4876e8eb71d243ad477d8efa1e7a391c77d0e451c3e3be870e8e0f1df4383474d8f921d32008c7c700211c263e387088c571f0431547ab8f7e18aa3d4c7b90c5516463d585908da71ea42c8405d8da60172368c6d100b91b2e365805c8d931b2402e47478e8e1d2c3f28fca8ee70ca40a883150c521a1c18b858f0c4616247e587dd0f9e1dcc26a43138d160c4a18dc68b06350c56345831486331a2c18c469b8d0a1a6a34cc6850d313dee1988f7a89a31a2426844d58d121352266c6890999133e34484ce89a71a2426945278a2a149a294c5150a5141960269064a0a31a348284bc98d1a2f226dbc4491b6d1cf62e4873c9ff71a347fd50078d1a401a801c68d20053d360268f4c9fcb14647f24ff7809a3fda740c2191d013e263468f8883e7013c0f941f5809e07d20fbc04f03ed07ee02781fa873b01441ce46b38d1a1aca358c68d0d611ad634686b48d5f1a3435746b78d1a1ada7a5c68d1e9507e602781f889bf1a3c26f44e38d1e138a26ec68f09b9138634784e086db14741b645558a36155208ec04d0239047e026811e824701340914121809a048205bc04b016d029e01c80a68237013408d45338a3214ca29bc5190a6d154e28d85528aa3146c2a8454f8a36153a2a6c51b0a99071601e81c4839b00f40e641c9807a07220e5c03d03950e1601f838494a71a1452945358a3214d229cc5190a713fa63428fe89ee71a147b950118d1e40425d4c03d175109762e3825ca03f1a3c80f4fe3809e3f8a7c8c6bb1f213ad611e8eb4a0f305447c68f50a0ef1cec18046c18d0a26145298a1480231b040085075819a3ec2049c6570cf5024605b8091012616ba839c39d0a3a0dac32050718c8203f482ac5a70b4a02647ee50318bae1502811c04b009e09ea3ecc51b03e21f627f4c6890d162b027dbc5710cf13e562df81bf04813dce344868716551a9e32d85e10a3615ac818430d8bb2192c353430b861a0c2a298cf730a613dfe32d84bf0cf93d4e2ed85d7140538860a0813f0cf936de2f083cd086d349e231864086170c2c03e4c9b8cba15e4185867a9753019400e81c88f7b013402782f28f23349c6db818f1c411cf62f084490c291ca626286788d8f178482a46958bc215dc226860e89971a14363428581ba0a14341856b1f221ca401f825d0d2a170c3c884cb116621a44478925126608b432283231935132e034806d00d61a0c2b5806f1f2a0a5c2f185571f223dfc13c82290b5a408c7a984cb10a60c8c3de44cb8c8614542e18685037e0a945d485271fd20c8c3c787db11221f1439e87b90c961f4418c862b0d360534265845709ca13844454f538c8614542e18685114221ec4a282a30ca606fc2938fe90f1e1f6c3e2873d0f721f447a9862b0d360534265845709ca138448f4f7f8c86170c341856b0aae178c7c88685063a3dfc81147918d2a0a1414b85e30d0615ac2ab8f910e5200fc12e830906620d8c0bb8fb70f2222cc19489328f23408c194822d0c86170c342803b007e21ec0df82a51fd21f6c39e831902a21e4448f50238c8614542e18857116e23240df852720423fbe7a7878a9f6f170c3de88b310d22494499822d0c8a326a3dec5c30d0a190c3de8f7f845a2ea443d886d1937175c3504ba9845a06fc1528ba91fd11ef601e87bd10ad1a5614286830ad61ca401f825d101a20142dd87f50c8a3e4440e87fb0d0a1a541948fee8e37145c2ec865319350a1606e8729007e097414290510e36208c434885710f616ec32187cd84621fb238dc0dd050a4144394803f04ba191438d85c30f9a20e4459893304561fb619387ec8f9b037439482850e3606fc82887cd1052213419490708f9b037482887cd064a0cbc46447cd807a))) (q (q (ReplayFast.packedGroup 6 0x10428d9c12b180d46c63a486f0a35f17d47a44fd98b6a3f621fec6670bd207c42a742f187fa101c2d742e985e218cc17451ad8266039c2468114a357196432051a988e219028d3c3cd08214696067917a8a5f14bc0e451a381f219028d0c24b0471467e0738100a33b16bc8cdc1af03891c1e02c805700b6070438386ef0dba466608180070139464602c8057001200348c85197894204728cac073089e15ea8c9c2e10c81464604e918fa2c604028c6c0e90201462e3748100a3131c1c3775187810202ba8c2c63d0c5e0bba8c1cfcb23033d9c189421b843607227eccfd90d3545fe10e81c8a2fb1974175510b89d2442a80ac03f202945ee04580a6a2f341ac29251778c460c4a8bac3af192d45ce0ff81b8a2e313cc27f516f85ae04822b2c6d10efa15927f3c3b51fcd45b627a84829edf1a947b7850ca2d710ac2aa5169827a04828b3c5e703de15528b2c1030dd21bd28b1c6db0dd945867d7876d0979457e32686a2a2bb07c4179515b81e604728acc62122af161c266515585460b3a8a9c7e30faa454635286a30afa453e30d869aa29b3014320514b82260b3a7a8c2311ea144ee3bd8779206e1f8c89d51498bce19941cd854ca28f06fc3238526a28b0cb43ca51438b1e0c6a8a0c7dd1eca1f2289fc32f0d4544f60a8913b86521a9435185890c460c6a89cc32f0bb61a92892c65d22491f0633185ed0f8144de15781f4a26b0c9411887c8a2670c94118877b206e1f22898c3091efd44be06180a0a25b198c19990faa257054418c51298cc643ea893c1bf057d4496184867ca24716ec2e189b2a24310f421a511f83b2406a88ec69b1f8a1a8a54ac5e71529446e2c584cca233191488a51178d761ace32b86b29ff317b47fc51158b861a6a889c6bb2011444632c8554a1ef0aac87b510f8b82420a886c32115a9442e7c586a2898301bc26051098b1e1342883c5570a9d44161169032a2071e243e5510185ea3dfa87fc2ab203543f632b90fb8bd61ac287cc1a700f943de1518a22a01f044c80750f58226195480750f385560c52878cf8d0629438e0a08120a1931164585c2311615422e10b81f89f733ee42684a7586f21202285ca752116142c23190e88a17422c54d8a750a162a2427490e3153a0d048648f10a1db17ac35b471f8e3e0a3a845c4f12115439e0388454a1172a242728a9b21c62a748458a810c9a11648738a14a1d30f5c26e4ff9866a1ada742c22d054a0c6253aca9b21da13ec54e8e8509da29d47fc90109d0b3a1487684fb153a13dc540864d14d20ca435187dd0d8643a434d50ef87a213cc27041b98372111a876ca8921c613fc84584e91535422e544908b14ea2a6c25f865b08c22a747e785c1204226e41cd85e70a9a12c45f48557151e190c84487d30f3214941b784852173042c85c508b95122a6c8458a9d1fbe3e2c3bc90210faa26e48728a8f21d716ec321869aa1d3170c4c250e38d76142a849c14500f93f962b7867a97d319647f24a95873610c2285c50b214a2a2454a850b0d5e2a745f48a810c9a424c87150e789d219147ac50e58ad240aa357c65f0bca1aba7accf59099a16042c3869b1f8a1a7a870d09b016609f2285c50b1535349e7b386a28a17349c27d8a9d08c60f5c28584e509c23fe60a68a690d830ca439f450b9a4e2a5432c8e8508c63fe453a850b096e19e42ab85690d822a3a285c4fb153a13dc540864d211243843e5850b1e9e1a8c0c384f121ca392a7fccd27152a1964231901109de43947498ff9096e05642414ff98a163fe43c050e589ee3fdc70b84fb152a179c0c4818b1ac23c4c215833904e61552693ca951512349c5f484fea1c71a8c864c32914d12fa62308a950cca0e6c86484bf1efe12c4534813f02a2046c0798be89a4f2a6c81e84e9063a29a469389849fe33fc424a50e18f021dfc3618f4f0d3615f434f50df9e9e133486ac5870d3d432632c851b073611847bf84bf21913f962b4854d0aa6164c2f48fe521aa07ca86ecfc520cd1b0632185bb0d821f4c3cc852506de13c424050db8362071286cc0d504f9435e2e685aea1ab06b4299507fa0fe1f52315c7690c55434e2308480a1a3060c6fb40b1846e02c413e50cf843207ca866c7d50d35432e0da81f2a193190425880f5212d431e3a78376a18b3f8426650c386e61d2402e50bb89ea102a742c64514291ca67478e85091a3712298c5730a61130632d84c100f601e403a84610e523e7c1e090baa1831de431550bf811e02da85ec4c50cf942ee24284b1217303bc08d50b781e6425e09f811aa127424c54d4a95952a425a85ac2250af52a5654a90b5153a40843ee86c30d822a6a85ad0b509f62a2285ac4fd15022a6c32b85eb0d62116454a865109d20c7450a8a690c8a0a947b050b38c8a1a5a858c27d04fe08d40fb50af8e461b42856c3290e8e1dca855c57b0cf142a60df8f80a14f1b44391828ca14b0f5c23190a389e21372850c4c70d01427e23184ef0706120284ec4f3081540062e59000a1370a54148807ca12f2a548048a9d2042425c54d509989ce0f2c3da5097a1262a241eb909514ea13b42788f44a12b13bc23184dca12713a47e78f4509ea29d2848c4e720dd1ad619a85ed0d69423e152831aa11b13b42e08698a1170544534508989da421e2e0869aa057172c81550858b8213ac83e90839f72) (ReplayFast.packedGroup 6 0x437490a52e5a06e1f5c34b52cf8cae4b3a971c57d0b06460a970c57125bf1afc1f7504b8cce1552110c22120954b76022812d0d994b6e2f78434a5b308443a7c1390d99001601b874f0d9a00141b952d781a642fa96ac5a30b5a10ea02dc2bb0209016602c805700b53e0e1118f82a5a7025c04a85aea5a30384111860b053d3e5e2e083cb09d60fc23c3c13d0f0d0b4615582d11f2e0c4a967c6b9200d4b362e483cd1b6e4b2e13180d301213f5e7eb85fa84ff18c433e427784fe168c13b52c98a2e17443d052c7967a2a7c5058b37258b15a41fe52c38fca1a928f0d1e10dfe1f947c252c18fa61e6429452bf8b66477a95ed14523c21bf43f152bb8b6a476a3e3c2310f8d467e093919ea5731af45e452b7827e0b5c08d51a3a50e0e7207dc0fb23454ad61f592b381024aca7b1c5cb1ec5078612a81e0a56702ec04f52b1806e0ea47d752af877201f2956c273217d078629e81e0a55719ac8e552a98106031c61292a2a54f114c1c2518b80921b3a21cc11508720e3a3b5c4bd23161daa952c3bb07394a8e06383e9013d4a86041809ea53f198427e90ec871b0e8c1c6529d89e24a6e23184e0a53300fc1df807ca52f15c42e38610a52b472c08e529382923eaa948c2df05ca1902828c6b920a14a3e1f3837285b303bc08e42d385b20b4c320528d8dd60412945c015003601f2944c1b10565004e009801900f9466636b9198a38b4714082519187da027a7d0d1cb24f10da61b483848e0b196c32c839c8e0701241b290c283870f147d0405b80b608f48c881c30e061c1436c86ed013a001c08052878bce153a942c12f23194a0e24f917aa503084c0d6527f80ee0474090865d23951b3e01986cea4fb00cc09983af0d9d45ee0a0915a880f101c8bd527b878611528dac3a106ca0e341b9874d0ea9109e21983cd086246d42f7925c84db109c21685ae84c7098c13685ae849303a415d8102847f08fc2c18248a4f3050424f811ca4ef011c368873b05f5077e38781dea4eb128c07b811ca0cb03cc832527387ae1382938c461097e12127c1c0e11f0549be09a82fc98cb31942838c62a4db023c7ee526b97ba141c5ed5269809a013c8c25267817a2de2932c5f517f1498e0998bfaa4ab03f47ee5253a4a631ec1d48c969873495461c8c20a4c304dc0978b9ea4bf033c92ec08b016d496e06192598106027292bc5190a3e086a92ac20b040a3022929c3b1075a31ca928c6cd0d961b648ccc6e92331493e64b8507194149369268c49040230d2926c20f040a309a919c3b92465327e64a8507193d492e5cf8507173549261278b80a48f324c2fa8c44a48b146428f917e979b2f4c5e682bb1719490e2918bf4a48301240228bb8a47f2fc42818c56a47b18bc31d84b1083612ba64ed23d0a0e141464e523d9926140c648523b8b1e134a91cc5190a3e48de10f81c8a46b116426752338a36147424d839ca4631b5c04e522f994632642838c0487ff0ffc1de8384a44700ec911522d98422e9415d8c5886ef01743a48376a4570ef406d840308a948a6607852318a146e606d91b8a15f42bc14552278aee183a912cbf117d60aec5c7522381e202347ee51cd8a32146c7d1c07900ee15ea2a5c77b206e0c52254c15502a600b2170c04505c23452252c5930b3609f2170cb89170a01240238d571a7e0b842a385490a9619e433d84a123990b9e0da82b285c3011c69f80491aae01345c48b8509520b9c17082db094a01246ab8b89217a41ca254c0471a7e01246ab8b89170a12a40fb8027036a12947d1811ea3270aec67e44a98092355c03d807709523574250839d0052047a254c0471a7e085c10c84b70d01129625284a90c813e8e03c8077073a3e8c1b582e72325488610b81f69e9b3d348c9811a835b06b40e2521f8c8a190c4e450cf8aaa433c2a6521d8a72087c7ba521b81b20384207521981a242fa3bec77d0ddd485e7c3807d0af21a0290ac64f1f95484e2ee856b0c1d484624284090905483e32e82eca41b193422c8618a41713ac8874f59a1ba1a7a30cc4e91eb1185e30c85930c2d482635d86b08f130a8c32a8788a40f1f4c3c785f6a40b0e6c33284aaa407193434f52018d7e15ac1f751ff9e9e40828fec1f505d51c76062828b013a1b5c38e51fb8ace177430751f9843e07328fbc3c1070947d61b783f0a3e71de43ea8698a3e305440898daea3df187c30d861d0e5a1d9c167849505ea12dc33e51ed8ba616dc8f5c43f0bed47a61168312a3cf155c14185f8a3cb0e0c12e51e3835a07ca8f0c32d1ed91f3e2e987cf0d3d15ce2e5840b08263dd406d85750ae601f28efc5590a494776318867ea3b719148334fd59faa1a7a7a3c53d1e8d476621f84ed0a11432e2b790cb0aa9475e2bc828500f9475622a80d50875474e3368640a3a3016402d91c6a39f0aec0e051cd827e19dc337854f05b6047c8e5c0f701ea19028e0d1c10d91465e0a09196a393039c0814415a22215ea206c4150b3210328e3c10305f6471639d86eea3630e841b2810123620dca0eec53d03b9470e000809ea3831c240ed824b016d46fe0618031008a039c3674145828a034480a46f78c0217fc2d744398eb61bda219c433087146f602480451c0d46ee2f286b69e87141c7a04ecd9d9a3d0a8dcc40508a90bc61788454a12b0f4484a51b78c62120a8dac5930b42)) (q (ReplayFast.packedGroup 6 0x385c4c78d5f1e221f743618a531441357e6af80b7253e008408e4f1189922b4427f91452262299a6afcf890f8219840904587899213d456784e90b0e0d641a08e911e22062c0c681871c2a357c72493c981e64f1e04781568b0f13a49e387cb1ffe3d3c9e4861d0c3613342c386bb0d3e2b429e4c4f509d24f1c9e487d30f32132435d84ff08c212fc2408a211ebe263a9e5c10b09114f262da85bb159a479456253c7a78e44544c753c78c8a28827afc36f07063d7c56253c58b8213ac34c53c3a08e2aca9e0cd630312386a9dfc64d20154ef62ab9146a777196c25f86bf1f6d4ee627490eaa3eb47d456253b7836e0aca9dac23520394ece27f84308d6f195c35b53b18242046c32d91caa75f0efc01f804b01a608829d6c44908154306344909908b24302806c4490bc240329d5c52720d643aa9d4c3ab075e3e5a92dc36f01fe121a612cc2524b54e9e07386cea74b0f2c3cf52ef86524bba990c5cb26413e963478fa4a5b3084496c45458c96151299cc5c92671451e2df9146828b012c0a251c1808e470293bc03524ed4e8e1e584e707e9302e2df9147037e302a9d0d0c10f694d862e19360a1d313ec874539f86420c6a29ac5670a694e7619c8f12a7371e0428453998ba217da9cbc335253d4e5619090648f770aac3dd539384620c4a9b2c66526c94e46835869aa71f0d9c1c251439eca3f848a1538d8dd6467a77bcefb1dee1414738538b8bc210d29c4c43f0b6e17ea9c3c5d30bed4e161e68412a62b009498a538389d213b44cc44e387ae138a80ec68f2039450e8a184d4a7031a3c1eb901d09c2054c7ee537f855608b43e4537d8fba3d947c951f58b6e0f2c21f91f50bed4dee345822d0b721e7a9bcc36f096e12029bbc3bf090d4dd6116896aa6e7044c58253719f2640dc3f2903aa5df1dcc81b87e525dd4d9e81b87e50e8a1de422c8fcb0b0e13529b2c39b09694b8e155832325c6419c9b29366a6df10a42d7536d8b32168430847c78bb61f1a9b5c0a307a610429b4c5ab04f90dee2e583cf005a0dec2055367a5c643729b2c7cb0b120c147df536384624d7a98dc5e125994196155868902a2163498d9064a6bf4d7c1895361a20a4d7e817869aa477177491d535d8d7a411a973c5d325cd4c1e9838554a6b716d434d535980e20a7a881c515220643aa3a3c22d0e8d446e3e887cb20ba3ffc88d5357a396048a0f6c23503d94d2e13b8219216148ee2e3934aa0cb48ec18d4f778cca0e6c9029065096931be10c81f88b17163c2c58c6f0f91163619082ab02a216323dcc7b91eee480a9aac2970e794d4e2d98287228e32966528f94a3cf199c8f3535185060bd41b148d591aa0b029a7c32923d1460e19385db0462460a9a6c3050f154c660a8868b226a16343a0931909a94d2e2b38610860f0c1c0d28362a6933dac0af8f68a5ef13cc7b552f58b8e3dd20f5c1eb05d50f6e31f82b107b6138a26ed2f525ee13721eec15507ba138a2a2c5d70a891fb611685c30fd94d1e1929216a68b085414f534386664a7a95cc66306664ae27a8c3251ea10ac615782b0a683035485f52f3845a4bca876c4fb21d9397672e8dd70312350299fc0b304ed4cf60a8913b099d4c5e2298faaa5cb4b943df52cda59a1cf2801c5c9007e00e499c4fd189f63f4227cc4f92005469e27991a709f64c5c6db51a78b9211248d3533b9a9a37c40c48e76a67311241e6840ea66f067c0c05335807e00f429c51f58aae47d2999c75d07e14cc633382eaa3cf179c2a6401180221b520f6c1ed23cd4cbe3a68760a65b17bc21b514b8caa452a995c9b70ab226f2994c6590a994c9e0c78d5ea64b013c0288554a64727748a489e2a20f145c8835057805200ac82b52c9a5921eba990c02b06f64bf2158c2b1005940762f7901ca63f0b5413e531d8bde10c298dc74109a64c662c5905ca20f194482e4f71839e441a2c6c68b0eea1dec82e90370b1a0c6a2f6c1511ee10cde2f683371e954c5e05280a3016d4c560148156a62703ec0ab4fa58b923e92988c1cf0f594c3e2c985a108154c362ea85f8a61715a4984c6590a9d47d68fa8f74a60f01441cc802ca60b156459e53038bde09e2980c14102394576333915ca5ff07ac13b42458b72091297ec539243a0712862d20308b243143ee52fb827e04728f3c5e904f2479c2a752f98aae17e2293c5bb0c86149a97bc3dd00594bd623683db09b93ee61e584eb1f7243aa979d067205e40ca978c22b1f2940b62f483fd03e2155c81652ef82a21a9435185890b0e18847b852ed94a63f1489c52eb84560a1c5298f9525d31c5c3eb50dda1ba3f2a90bd1db205e1efa8f4c2a523d1475e35f921685e3036c17851ab8aee475a7bec51b235516a628b8f7c812f16a404b52e78b6a4b9a3b5c1330ed51c0e1d08702a38f04c48e350cb8c66432a839c05120e53d5e3458f568e8f193c3a352d982720c0290ac3b325b1078610281e0a37f04a48df51fb8ba6485202dc13100b51e1e0268786849304c412451cf825e04020a2c2250289077610281dc8a5f08248e74407843e14ba16cc0cf080d04ee09d82d8a3c7171c8fd51678cce459a8c3c0bb230d45be09f916ea24716d489147c58c961f12132c21504c91ea634587a8a377084c8f142e180860b822cbc65f237503762cb80dc8e8f0c8c3a38fbe812f03ec04b8156a5cf) (ReplayFast.packedGroup 6 0x41361e1904c9f873aec774823d19e515168108fc30a893cce72a8cd3047a399a75bce931e7e141c79b478d9dc63adc11e8cec8af314142818f328aa312fc33c44b58aee15e403e405f918e017c028804d0aa222c43c684690cb612d23c6c55111621e34466805f096e22b4326909507ae4f623c6c05f00a2012c2c3c3d725a515462a888a909d2017c028804b096e10cc1e6843d087614242f585e70efe4f5c466455180be01440258433096e10f424ec4e90f0a4e6a02fc4b7118e1e3445884e90aa222a47ef805f0bd6161c466405f896e231c3c688b10aa222a42748051009e006c00c805f003a012c7e787850f02142421e843f086a22fc84387cb1ffe41f445684fd093a4c1c466902109c1421e27490eb116a15c435f93d08f0b3f8436190910c3a421a2a8c4e900a2012c1e69019117e16d49ea8435087a14243c287810f1e3f84361869b0c3a455c2a853d5879a13a42c985eb0bce107c46684e120421f7436190eb116a0e0c85d478d918e12dc27b83d709f622b4466864d27b213bc80c88bf0b6a402c2e987e10fba1e3c2a885930bce107c20584e1070622d42ac878c8aa3406445f8051009e012c21a843d0bee155c815855127aa22d29ecc06100a2013c0258067115213b42c38435087a115428490610efe4f5e8ff84e08b0f173c2f0869f0b0e22fa80cc5e100a2012c1e690188f1b16ec321878d0d861494875836f09ca13a420583d111614f562ac84e0a7a7179432f9324a7a317842cc84170c1d4f3e2b59328a79b426455f93bf15854f0e38d84e084c7098c048539d865244fc7b39028a6f319743e15367891a386a957c051255d4d562788f6a9eef11a47bb4fbf8fba3d943ef87270fc21c543cc85bf045a0a9432381bf228e3efc996c241057e2b441608529075a083c83d42598bb20962989c22d064e4bce2ed86a0a10f13ac84350ff864243fa971c1851a9d4b4e2f5843aa53f11649b3914306361f742c48fcaa3eb0f3499651a7876e0e728c0c2a50c8a4d7a8bbc61f20cd459e08982d0a2cb13c423190e8a2a7170c979512b8e8244aa55ec0a30825132e265831887f308c455e43f387f216041f946a18d42454c30f9180a2a73f2c30d86a0a25316d483350f98c3e0c6263fc5bd0c8613ac34d4259863e1eec0ec8c7f04b10df61be8486a09708641744f71811a00b26dec39b20951eb62ea85b50d361f4c7da82870f5a3dc47ec4d2d9a5a06546de50dfa53e43361a09046a13b35246f581891ce1420e3548e12a0d705448958629099d135622c815109a91ede3db902f20d940e674986a91d213e963e5906c9ebf0f442e4909c9eaf0ca486e4ad1848e03141204acf9ffe437a566c9f507fa2a0a562cfc50d492af61928316952b4d941cd8a9522ce04641ea4ab38d4a1a8c2c49176954f039c093916494cf174c3524a218ab24e624f1c64f25c5263e19990ec91733ffc1828f56916f012402385448d5715c430b45318bbe195c2984587887e3de227cc6571fa10ee61dc839c89c3263c56784f9159a1aac553843f0b72161c55e8a2109da13c452988b702c61f5436287d30eba118c27083c90a124de41f848b78faa1b142318483096e1422355c4f9159a16e42c38abd09e2118c8088acf02c62884243864514a641ac7af44f9959e13e456888b713c6263c9768a2089f3161c55e84f1159e22dc27c91a7154d13e64f188b915a2177c95c8a6706561af42768587157a13e455981131e263d143558e16917313b44f1869d065e44e43ee86c321d62b1435f92e1273922de2c38abd159e22dc45c85e3052e3e9455384ed0b821afc81c831d066a0cc45688a670c9e4474321929715893e962f184f108c640441e885c902a605547ee8fa5046a12a41bc841302c2121a81cc587157a2b3c27888b9116e4d5455384ed1e260a5c7c88ad1065a299c32e830920713c4624081710909161e7888ad10b0e2a9c45b88b9159e3f3c8a2913914ce278c18483311fbe19743e78acd0d7e0a5c81ccc9b217a416487c83629fbf170427386210c36420c8484f8b89ce3f3c8a986a30ef218848484f118d76161c55384e71f162b347888f9113c6175456790471566426484287770c861d743c791f49e232b3c32b85930d620c742c38aa706663c42298c5c70ae24a5c7db85310c1e40e433d4f8ba0a20c742c38aa725722b3c788ca672786195c83e865502261dd43968767201e12dc33e8a2105ea45526ced2d32625357e8b1919e8b0f13d456784e90b0e3d146af8e931b3a13f45598f111c2e1aac7899129030e3fdc72546ab8d560ccc8b7905902413c460c581131e260ccc5334d9d8b0e2b3c27484f51abe3a4c7a283df09922b4427f8f111b3a35840c28f7b9f163f7c88586a50ef2186c2be90cc9b3b122c21584211e563cdc1d191b50a0e0e4478f8f3f0eaa127c23e86e91c2e467c6ce4f1189d23d140c38f8b1e21357e2c384f5159e13a47a284c9034a069c6af8d61279a2b4427f93cf1e26064c0ca832f065a392c70b89e314ce056494180f30bde3dec244815706fe004a9e7c3451efd4f360d284f5279a0ccc5339047156604840898e16a79b13d47898193032a392c70b84fd22b5357e0d381a50b0e13d456784e91e8a0cfc78993cd1f16392c78890bf1abe4a7c3e08e171566044c53353cd8b0e13d456784e91e8a069c0d2831d0322)))) (q (q (q (ReplayFast.packedGroup 6 0x14741ff540d97da14f46015405a80a32d2960c5bb0c864b04875540b875a0ecc63a52218a36147c910540998e2148c60b5405986e14f46465403a32a300a914cb352452296aa00c33b0b3a50042d3851b02ca147c11281f7069e09e2a00c673067648e4a0194052802502463654018a322804a008c22a813146428d83c5216a182c3399407849a312aa02c51b0ce6059428f822503ee30daa01c6730cee0d449175401939e4fce0df896ca6a71c5c123534da28e4d348f452a796aa0fac639416586120592934c6c320d947362ce8595069e47327ddd21107092af65a48bef047a2faa0cdc24f033526f68a387530fa2294a289d2690c5e18f44de4165a4d20594317863d0a262af41ac833f137b0bb409e89bc957b18bc31e93f706920baa4dec59d0b2a185430880df2355144e9f493f3137a144c55e8165254e49a428c9401063a0d047dd935315953eee32285c3054a08b48f4935f0e861e648a38fbaa8034fd40b24abd8a2626f49f493f30a322cdc55e914717d61e2c182927715ad144e52e851313794ffe61d8c0f047a2d429fcc209041a30329fbc51b0a3e4ffa289d40102ca144c9fb89ce8a2718f431782eb144e08b428d8a570b8649a40b2824b0bb23f8c289829b146a11249fc5401944e08b428d8a570b8649a40b2859d0b2a0cf41a083310c2a273c2ec8513089228d2289c51914a2190c43d86850a2613b434d87d30f3e0f2c52484f127ad26f64bd89c302ca18bc31e851b0a3e26f418e82eb0d7e0d8c9ffc29b052e07d29fecc13189e0aec5cb53fb868231a29fcc59d0b2a1afc30a49bd8c8a1a149f981650b4a144c28c85950a3626dc4de89950b764fe44b685d90f7e08c43a191810f321e7c272852506de0f849d689a0a7f30cc49fbc29727eb1afc1b1428f841a032414753f382ca155c96f53f183ce089a9f5c40307094c1664285051901128628d851d09420e727ddc51912663eea953c62f0c7a0a6c14b8fe3067a0baa921c03f0a3214741de92a7061547361a98610a32b490c5f5507d82da056482a49478ca243022a1c4e71655059628c851b0a86251c0b28b11a60a2cda0b2c30902ca2c444a3862f0c7a146483e82eb038e2af4610507d82ca0d0465a416596220c244a385430c5e18f40b282eb066214644e18b3720fa282a0b2c30927b64734934863b232a0864338901502ca1212588c94714b92af659b81bf1385251e18482c3157a2c444a38c59174a04c49f4922d184208248e282faa7d3146428f81ca928f150c28c851f2656072c4a3532b8a32146c9f549478a862c441f78abd05861464322835706b244a4912932b0f960c144a38acb24ef0a948f4822d030e0c627ddc4e509d24f5c58f49478a3615642af8561037e250c4a38c0f181a04d40648fb096232c447dd51c7818a49da8c2c2bb238d3eee31e862f232a0bac198851b0cfa0f1c8c293db239a16742d2863b0a3a44c4952811d22f6008405b8fbb21de13fc21d4fbb8b3a169422a84349623146455e863b0a3a19c4242916d23ed2c363c78fba957b4fa4588851914a2191401d926902123f747d9847b08fa12fc9eb8abd161a2c7c8428af2a7d32c4428c8a5124d2150c2da862f0c7a4fc4338816505d60c7419893e8962349a4317863d16224fc4338816506820baa0b2d3db007604247ee810b0c7608647f19015090205940bd80b520a94fc68c2913102752c46588803b24d204247ee8fb308f611f49eb8ca9157a4fbe27484ed15d92af62d2859515792c4601d926902123f7432185430b4a165428d93e70ab211ec23e84bf27ae2c445929085157a2bda9f6c3c708294f5e28f851d27ad4fae528855914ad4e469c88524a7d3280490b8acaa30b18bc31e82ed230a0cc49ee53e78aae3eca9f2cc8118e20fa45ab53e3819e01f215fc2a5057d4f866118c4b047a2d8a9efcc2318b60aec5d353dd84323f8a9edc5190a364f6603a80730af54f5e254901ea657146428d932aa7ab058c084817920a94f462fa8c4aa73718bc31e826904ce0baa923d24719514996601926517dd4d4e0df8c22a4db18ec8cbc3bf090530965fa8b5517ae030c0978c24a0eb001c8e749538cfa0f1c82045438a3618bc2ce85a50c7a146428e8543239a0c244a9833106822b548ca867d05de0f1c2bd807320ea465c0798119254a10d421d84ff08aa13bc80f51978b3a16948cb9279087541d605b90bf0042047493c8f69165205445f049538a3614642a1830926a6254c4ab82c30c5e18f41759195043219c41ab857b073e0f149368bfb17de2fc45fc8139041a41d2936cc65193a061c0b5926a8a870c242a15229837e27022a1d0e1098a150a870c62f0cfd2cee079926c8a8725644aa862f0b3a169c31e854316763f8c19882ed0282438403e4b3b8c5e18f459d82ea8a8718bc2a18b3b868219ea2a1c1fd26a6146459a895312ae146c59d82c30c5e18f428e82ed05d6073c0f38213042a28242ec8b3f0b76190c83687d30f3240d42a1855b2736418c9148479070a12fc62b917b09d24044594539b8a322cd45f5852317ea11f49128a5aa0c704d40d18fb08a8731646018c490a4a150c09a80c920c54d4e317863d06120cfc1ac82eb25a7465433d524994120c9456a51958c5e146428d82190cfa455e1e3857aa12b146428d9194a10f492461a4dbd8bce36f283ec22b26a5) (ReplayFast.packedGroup 6 0x2a141008a9d17ea04bc5d5824f16ea012c12586e90a3e147485f808f00d200b407291ce975731cc5d58c35214d2eae5d58c7c98ef146428f823d22fe3052632c16b18ed2a760b98b550dea2a1436b815d02ee2f5c63b92a725412a1663988a5818e032c5aa817317e91e7691082db176e0b5462f818b17ea0d7c63e46f581fe18ec37a922105b60b545db8c5f031606445fa8bd70eab057c24346f5806630b40238a85176e049c54e88a50d961bd46328c728deb30b45428bb7024e2a740198047114a1b2c3aa86f516aa0314061879c8eab1d541e183b7078a31d46388c7b091a14f41c84c65819a032c3cecc3f06b62fd237ac039185a2a145db8127153a00cc02386f5114a1b2c07f862f0c7618f431a851b0f3a31d491e907318e246b41658c5f068630fc06480bf17ea2dd4025808b02b649523cecc2d150a2edc0938a9d0066011c37a88a50d961e7407f862f0c7618f431a851b0cee31ec632848b20e631c429e84870ac617c48dc4c6581ce049c08a82cb18be0d0c6328c3e914b30d4452867718f60e9c638841b18f122961cf862f0c7a18d428d8c75074a48f44524c35986a31ca636c0b70042046a632c0c9068a2fd261ac3af24a619dc63a4bd58d5231f25d5c5f50ce631ea542cc7d185a2eac61f8201008e00cc3398c7b150a30d436580c917a930d60978bd586be2fd25d5c35d18f92a761028a9d18f52cc660a9257187d2c3602382050d952a763398c7c95330d8463e4a85873e502c1d38953894231c2304c2230c1215ea452d07318e1076e10182c903b5228e32386451369227e01d907c8a2716742ca93f70a264f74308471380764f52289c2970c5e1afc293867b28260cc428983628a4f0c2491044a98c5e4b4a126d32b030606145b4416582ca12a418e824d06560c844f487130a3613845138519113e50044ca81bf17aa149a44fc32115951c4e2ce85a70a363e6492b82788a4f303c61082c528263022126c1651432059444f89d9049a2a7c451898904560a0c28c8a93280218bc0df8f950e261d4ca0b852691470d5c126489f849a0a5c1ab824d2802254a126c8a502ca093435f8a9c849b059454f889f0a362a6428c8a93280218bc2ac824d114619445428a05897e19fa126c89f189212a418e81650b3a169c13c8c35049a2762451c1650a362a642e88519152615640e7854124d21e5a44fc165153e059428c8a930c8616ec2ce84a9063a169ca09827913b2155c452835920da1f4c3cc878f0a4e149435f81650a362a642ec94130aae227c45184a928022a742fc85f7040e09341d48c2920c62fb2452c16509520c7428d851f114a07eca0389d8914b5004254831d02ca18bc2ce85a704f2504c33d44a982ca146c2548a990a322a4c45286bf153a15649fd81650a3612a454c88a50d7e2a742e885191526156454f86710b760d041ac906d17e6319458687d2914b12a45028165153e2cc40b2862f280219ec452859520b21b1c8d54b3182ca14642548a050c5e500433d867d078e146c44f88a3153a15ec0fe8b311756312c62d8c051932032409a84431f612eae0b2851b1532174428c8a930b76155c21e920720d92cc619f8c6c940b0cf463644a989520cf41ab8c6c92a718bc28c851b12a619ea2adc51b0a3e08540fb44a98b4e16745028165095209f413d8341283e504c65a44a989522814598940102ca50845d58c4f187a506c6098ea9283200d41ac8bf3026a032428c851b14ae294443e855a9757281425494150b4e1674811940102ca18ec28c941f144e25ec528887b0556170c1168643220a4d7c3a184e50f324f5c2928a4906de054424390b9175550860b2859d0b4e146c7cc82790682500431785190a3e48dc33d541589522972995cbad031e2daa254c4a92802059431785190a3e2b2c0e58995037e303c6098341265619f4a098c0905922ebc0a08f7f02412f562ac941528312eae0788bd504e62eaa078c03b0a3e147404780f10059507e1a09418a83b16d42dd8b34a83716742d38279282631a2254cb312802146428f81cb095250641a08c3d27fa304c754817902c62d4c5ea823d01061c72254c4a918d20d0499544a98a32506c15185a70b3a28148118165282609e41a0833f21e25074254806f284112a69eb817f0a3e147425493d702fa507a878c15109d243c2a10c5190b2a146c03682850af5507e28c851f039650045e6818102a213c4a0ec9af269a2c7aa0dcb37269a270aa0cd4010c5e505e2ab867aa7e708b49af4a05a7d22cc44b68519140216742ca89e9139e4fcc9a68c130aae28141a08610a7e74fcc50054138a36147c10c81f6a6575004317867a8ab74cac2ad90a697a705a42434bab979e2eac1648bd29663505c598851b0a3e059412581fb282630daa0bc51b0a3e059412581fb282e0764a0c54179662146c2704b31a82e0aac28d851927261d0c81b90350fae1c6c598906d1679505e31794010aae19ec28d851f02ca092c0fd941728330d0461554178a32146c0ec8b31167a16ec90b8a56a8030d4ca0054158d7e2b52a09c4e103b227a2a00d401196a0594910941306760d3ca0091cd140a501e61b940718d9281628c851b140a28242ac8a00a82716742d3834f067609e2a08cbff17462d7c8df8bc0a81b50345fb5175a2ea0ecc1d88c90a2eb45d4650540f874e0e9465043ff8a32)) (q (ReplayFast.packedGroup 6 0x495c02d8c1284a318bc2ce831d065e48240b24213824a022428c851d077a0e141ef92b30daa1b7c8c3862f0b3a084c18e832f03260594358815906c22f42109c12504260944370c35b068a30f2128cc3b0692313a109c47d281e022428c851d077a0e141ef92b30daa1b7c8c3824b0dae1b6405d8031008600fc28f82130f0e3f8c0e48c390d961d3c0958bbc8427010c054806503fa1b2c3a7812b177a03bc44f41258112146428e83bd070a0f7c95986d50dbe461c12586d90dd61b5c05d8031008602a428d851f04a2093c092908703ea085c10981fd18b230843a7805b194211f45d24125874e083c365812502620cfc1a88c4e824b254c01f851b0a3e0494370804d20aa03bc5c88b9705c607ea370c953007e1b9423e810920aa013c619812d1761049609286e102b21b9628d851f17222e2c0fa821702562e52370c0f3023605645c882e3172d02264a98b610dc22d3c0ae8088843b049c9d34089877a254c01f8b470112063c5a24089968e022410780bf074e037c02180a9009a1e1c09e905501ca03bc5a186cf02622d447d5821d169a2d2c12781ab015e077438786e48dc7064c1a48b528dc3254c289c36116c50a361c383c1051a02ec05f86e112a60e445a7428d8a3214741e0838507be0e1c14686d90dc64acc370895307222d3c3a580af0112144a3a5c24b049e4f745a646e181522f4a146c38701520a34040808917a6254c289c15d168d0a36054838717261d2c28c851d07820e141ef8043015e1b9437087230dae027c5e98953169e2f5430385f1051a144c1008b4c97ab1bac28c83c10a3615ec85a81fd043e2d445a5803500b61d3c5a1847d16b52f4e2ce85a508692e4e1e0859d0b4a0e4421a474b84964f743a58c31049e0954620834918c51d2e12593dd0782254c1c8874b00622d341278b4e8723146428d83908e971d2c12593dd0dd6010c613825118560d14614820d0e9e30cc23e8b9100b648e4604474b8dd6010c12782550e96182c61e8b93068a30ea5c9c6eb0a32147c101874f188611f45c9805b246e30323a7c3a50e9d1d2e28c83c10c5e146c2bd90b52082087c61e8c3b181a016c5c9847d069a19f20f0c5190a3614745fc83bd07fe254c1c28b4907be00c404080bb013e1b6436a86df015e092c0f093dd17da093c5f783918c1641020f0c6eb0e96010c60183a703c22fec23e8b8f233e2eb41c88bf102620844366439187221c2e16d92208723300c1d38387281a2fb41c88255091645bc5f941e1874e1c2c021863b096e48542418bf1248a2fac10592dd175a03bc85c92b705860b6c5f981e117d92ede1c380a90b3a16948904bab8a3214741e08b9989ea0e125bac63b0a3214748cb838496ab169428c85950a3a10441c2806724da042444f424d815216742d2851b1fce10dc253824c966332d49e88c98950b0ffc01f859d0b4a18ec31e851b00a23f9c82a843708fe129c07e49538a3214741de93ea914b190c2dd93908383013407981c08e1b18ec28c851d07823eea379caeb02a22aaa001c003173205f44a9800317321c34379479da706267a386c79d18f2127c3868bb68f3b000c5cc813b176e2294542901f02b21e72542cc7909fe2f5463c84ff0c5e167490449538c761202452c003173205c43cec70d17e91d5610c867a8387070c33f470d80062e640c1818917ae03c45ba47018b4a16549d646f582560b240ed83010e1a1ce2379c16f17e903c602580f08697146c28e91a68007000c37a8c51041a0824598400386961bd4628813100062edc073875502062a14073804518e61bd462881310066146c28e86e70dda1bcc7d7839f24a60e8c638839d0916045416182c9282630b2001c34b18e61bd46288131006601343ce89530dda22940018b7500861b2c36b93e9182a0aec124810317ae03940e08b5525664a9c63241c18a3e147401c8f708007146428f8bd312a61bb45d58c3f069631cc452879d009a1bd4628813100660aec124810317ae000c0068b3b0d9600e43808b55047a07025d5c04d0dea31440989257182a0aec124810317ae039459d806b25ae4e6c08d495386962a144a94a99842a099c7f1495380660d2c639879d0dea31440988faf00862dd40248c71085631e23cec39f075e0e8c4a98c7486970d2c5eb879d17ea06145d5479d9532309460a834b17ae03a437a8c5102621d5408186ed0db630fc0b98b55047a1e72612c34b17ae03a437a8c5102621d5408186ef0e76146492b81c7187e30b47d482c518be0d3463e479d8106031404e47558dea314428c851f18490d2e1a5875517e90d2e1a580bd17550d2e37a8c510f3a146428f834b184b0aec5e9c1cb18291e7628c851b03fa08441068c7b187e182c1e2857a8697309462f879d0db24fa45e9834b18f92f4e37a80ff182a3144098863b187e1fdc5e98b548fef00cc11e809d23321fdc00487070d951e7637a8c5102624a3237ac79d0dea2fd463e834718be30960c68bab98f210845ba46f58dea1d5607f863b0ea92a7613490be8deb2a745fa86f50dae2f5c5d58b55184a0d6c61f4c25818a31dc92c4bab82e62fd454ecbd70dea1ba4942479d80661e746168047150a0d3c61f8201153a2fd40978bab0496093c5ba925f20462a743ce8c2d069e30fc1008047186a00cc5aa8c771849408e1a78c3f0f3a30b401980470dea) (ReplayFast.packedGroup 6 0x1b2c374859d0b4a467c5dd804d167610d2092c0890006146c7f384a7237e2eea08dc089000601ec1ff8c9f0186026c935811b190210ac542411b81d2462a078c00308fe01ea06bc225202902c62ce85a70a36147c10b81f503ee3eac16a80e121b102865a5924516a101ee0448003007e18ec28c851b0a3a02c41e083850906042c1ef92390142254c0b080a500f6035c2bd8f9f009a012c020804f0be210dc08180f11922306c6418c33074600d48b940f18a0e2f6c0c18bba814302c428e80030a320f041c280890b4a165420883910142310c2818c44814303c404480b100060f042ca85190a3a0e142d284110722182431d9239090604241ef810b007e147c09980a1009a046c016807f013e1b6439b8251028a0b0c0f0812484a30f0428c851b248642d20f0c2c3033e0c0491f412583c20c0462a40a1800600fc05883c10a3214741c2863b0906042c91c85950b4a104409980f101120e4430483df0a3648f421b8fe7024a2ef460d823d01421b7439181e118aa0a3c14585f10312060c12593db16f642fc5ee41e18ce6328a099c3910a32146c0fe93f9040e08042bd8c0f262e3022092c125047a140c60e4125a482301c1d28503190903c609280888163078431d8483021202c40998089051a03c4128428d800600fc026863b0906254c3179055083a04ec21084aa826718ec24180b1009a02a438940b183c218ec24181090216146428f828d0396022428d8003247a3f9c25484372482254c058812596b6140c5ae40b18006254c0998089017a146428e83bd070a0f7c01f859d0a36147c95986d90d9a07f461c8125009e07dc016807d01c202c40c493f905aa2eca146c1e10c76120c084810b02c6022400189530c76120c28d923d1fce12a414682510112030c018851b00060ef491e8fe72482146428e838507be254c01f851f00960354016807d00fe07f41d7428d96822d14078828c8c1303240618b4e875f10dc1d744a9a81e320c1d98c8a886f04dc0948bbc875f1b2c36b809f168a0a360c18b4684a32dec2818b7c849b01240238c2e83c33274044407b80f6019406b41dd8a32147c0e44145826e04d462a4133806a00c45a5412583fa3f8c61c41038196499a06bc03f0c7614642ca851d070a120c9b581091fb902be5e283a7177102260448359015d0226057808900062dac08183c1020e19cc06b41078a32146c30440d7800602bc0448b6b020e2e3c5f881030aae18ec338870d0906035c272812524722faa092c519057625e44528974820f146428e810307820e14025803f0b4a165428f847d08fe2fec0928bf908220ebc067808b005a03bc0838bad202a48e409681fd044a08641118beb17e22fb45f78035059206ac06691c0824b147428c810308fa2fec1e0838507be146c4a98607083a19cc1c88b490af62fdc5f88bef01ae07f402483a502720512081c125020611f45fd8bf908fe14045fe410398062fe41d88b8f02062d2406381dd03c204c40998bf1275e2fea0f0d3e917d62a645f681ab008e300c1058035007e1b2c37481e1231a2f2a0f0ca9917da034c025808f16762eb48e082cb153a2fca0eecbf902062d240638b8f18060ec49f48beb041600d4025803f0b3a16549328613157a20540ee8b3b043a2eb20eec81516922e3c5e592590db20604366847924c5040e5c78103026204cc5f8867517f5040e025851d0a3e00fc045802d01ca2e3c5fc8c0327d22fac31d81e1019a2fbc54c8bed0356497c125824d04a2040c373870903ba2fdc1da84a124224692128c35d2449093631d863d02ce03f20f0cc0327d22fac1058bf907620784025851d0a3e00fc045802d01ca1b3c5c741e18c76146428e8049008a2fdc5d683b509423eea0bac04b007e169428c85950a3a0efc23c8149070a4f8c2084145818a301a092c42117fd02be04480af1809035e28c851f246e2af2057c003028a0494057859508f211f45ba85a50822035c1df803f0c5e167428d84bf0cf63f9c21a804b1f0d02be23c847d16ea00fc2ce85a50c76169c2ca851b015e104425f80d71fce10d4025808b016e4e047c893b2815f19dc23c847d16ea0efc1c889530c7a146428d84bf089215ec25481fd043e02bc210817522d20cfc8be4175978e30dc62d82c902562e8c5af8c47183e0aec07391d1238d0516001817503c205145c241e18c5e19f20bac125170a32c421581e102be05c40ba8c8d1932328c65a8b6317ce2e9c02480c701d249f4108820f18b60d6c62541e1994632642808caa824b2e142108cb0815f2d9c5a08b7316e22db4098805b057603148b187f68113000c04480af17ee049420d8bfe824b146428e83b5070a146c7f38051015216742d2863b086e48cc2538bad024a4844911824d179504961ef85a50b2a2d2420892b308fe1b649c68b8e815f000c28c851d024a0ef44a9838507be07845ab80bb01024acc36a86df015e094419f8c6083c30ef44a983ff015200fc0ae80510c5e18ec31e863520aa042424184a120e1049600180a9024a02a42ce85a503c210d2109c6db013907862ce85a50c76146428e83b5086e0e14919916c8113000c5db808903c104960b6817116a9022614680890b4a0e1c2ce8fc68113146428e83bd070a0f7c04492b30db21b5437586df230e049410982510dc21b941a4834d18951b9661e8b97189e))) (q (q (ReplayFast.packedGroup 6 0x10845af400f8c9e0aac94f4007878a0e42001c0030112003c003860912a60282003c0890006001c23e847901e22dd4045812f001e0f7c28c851f01b202bc0fe8103020e046c0a286d90dd604148cf8175039219c461c922d0e162f1208dc20f0422082c08d8c3a8207001c0078b4f041e04da06cc0f10116000c003847908fa2dd41ef808901b2041c5af923316ad03660448003000e11f423c80f10b2a2dd42d2841101b206240018007077e040c64484a11781040e9198bb925062f62057c0890006001c23e847901e2040c5ba808b025e00cc1ef8049070e1b2c1d38137020e051436c86eb233e05d43388be5195e4a0c057417599622f1c9418be6828b0224001800708f211f45ba83df0b2a16942088137001e146428f92b3225e0514338923727c105165c08421195d04de5b1867116c103c6044808b025e003c001800708f20efc4a981370942070498281450092040c94287350dda07742828c41193203c4629820d02ea0c0a0eec003000e022c0448953026e07040a292850dda11e41df84a1260a01240a0804d025e00cc01f8c93074606147d78b7d03fa4f8a09bc00312a60224045812f0066003c0038479026e1bb40ee8c93188a2efc0228ca7195648cc98283a31f5e083c1068ca90ce6315a0eec00312a604dc377873b0dda0224045812f001e001c23c850518822eec64a8c99008a48cc98280f118a608340ba82fb0312062c0c182c916f2318c0a28c31019e4ab2078c089011604bc0198673192e03c402d41758a32147c15d81cb183104de0458089026e14148cf8bba826f022c001800708f2467c5df41038006001c04580890dd24a1423c847d16ea0f7c081919f026e254c0a281c1177614145df41458006001c23c808917b614145ef4137800e2d1c5a2928316bd040e36b86e903c103c60078007000616742d3851b0a3e07f4926817503ee4c7c0fa40a1801e022406580c91881022e001800708f211f4044808b0006001c23e80a116ce10845d140a18112000c003847d031206140508ba281b3001c06c8b7724662dfa06cc41d08423222007c003000e0efc2ca847908fa2dd42d2800f08220e44044819f007e0364025841d1532495c61c810308422cec6578c89074e504206cc0d901e2040a083c0c3250a458c95041038006001c23c847d001e4cdc04440d981b2000c003847908fa2dd42d2800f07be0efc2ce8b7f16be4acc36c843b0dd612848cf8bc081e303640018007077e165423c847d16ea1694007841107220384044803f24664a0c0788b4117022ddc5b483a7237e08441028b7325262dba078c0d9011202f409780330006001c1df859508f211f45ba85a5001e10441c883df0a36147c0c4818d168a02bc5e28bb52566099436b8b0d176103662ca8003000e11e423e8b750b4a003c2088089174610845b38189030a02865c592831719003e001800708f211f40448953001e022e5d085051735003e0b38003000e11e4044800f011614145be818517bd022e044800312a6003c081812f02ce147c28c821b000e11e41df8c1916f22f6c0218c95193248cc0839305192e082c1d38124801f0224097816701b2000c4a9800708f20efc23e803f0c7618f4025808b15323f7407280fd0282128403e824d260a07f4111800f0d9e0e8c1d38c96801f02240978003000e012c01f808b1fba039408086ef0e764ebc28f85190436254c065800f18320aec629407b87463eba02dc3a71f5d003e06c800312a6022402a80cb0206314c0458a9905f630c416280b704d2318a003c07b00062eac003800f040a016c04480a1000e003c105805b03fa1c2c078411ba48a3032078d22105aa02240ee8c1303162eba050c0a1249a2ec40c18bcf0312062c5b7805d1855028638592451871003e003805b248a003a02ec0d31539003e0448c3924420b5416d8c6903162f12003c0f1000601ec1ff91750112146c64f811b16b6001c7f384a708fe2ef48df924a800f016c17a811b014203c45ad8089000601ec1ff8c91019645d40998c83001e0f7c001807b07fe022423f926124961b2c36b809f000e1b3a007c089000601ec1ff8c910196146428e838508fe01e4930924b00ba46fc092875b0d9e2ef4935800f22b6122c1c6411b8112000c03d83ff01e23244065805b22ea146428e847f081249849258385076a04cc092816924d503c602d800300f60ffc044819f245e141c07880c906ba3102078c0890a0e016c001807b07fe45d40788133026e0514019805d0ede046c25e41e1a0ea027a0a2c089000601ec1ff847f2495028601a8031014104ce126870b2481046e2458089026e000c1ff8c81009212345dd813f22b62f6c092847f173503c600180f100f5016e03d800308fe046c02d8089028a0ffc8ba813303c232445cf8b5b019605a436780e917b90786283817f16b104ce00185190a3a18ec03d847f22da0e141da83ff0112012464185071901049607486ce8237146428f81fd0236084410581c9181d046e0fe85190a3e316410481c9184103c628c851d076a2e6202dc089028a000c03d83ff22ea146c64f924f01e2492c08d8c550422016c6418fe7094e46fc5de405b8422022406180310a32147c02486cb0dd2016c0e58c1a82370224001807b07fe493c078924b193e030c018814522ea00fc2838c530422046c0928c810092) (ReplayFast.packedGroup 6 0x1f843ee90350f1e1b0c529885f10da19342eb906d10d214dc12e85390aae21c42c9859b0a8217e41c6c1cf05060cc413c437582ca1f6496283fd0aae0dd43ee86c314a641b4434437585f626f443893bf10bd0bee49493bf11e50b560b285d30bae244c3ec890e84370b5417d803f007649c40b2803d111e226444485371ec609742ab88851126086c2e993bf0fc21e3c8f54361839e41821a5c03f125e09744a642fb807e0b540b282fb125e09744a688191186174c3a342fb85aa0d2c1ad880502ca174c01f803b24e200f47b188010ffa0a34401846305f61f8c21f86c5104d0d6e01f880504ba204a1a5c2d506960d6c3ee82fa86b7059401f8f650d863e4c52988bb04ba21a21a5c34b06b50d76022821c86b705942e9874710ad0d2e0b28645065a4b9a16ac2d502ca00ec01f927106962224326835b090e115c231888b1132190c30c435b86961394875889886970bec3ef87dd0ece41b401d803f0f4e00fc01d927112023f840b2909911ce13d4327803b007e122425b900e866f190c84442d585aa1f2c7a782fba28a059216cc6bf0cf10b5601f803b24e21f2c7a78fff02ca00e444493bf11264ce444290990ee2222a147c81320c22032146c3cb09d64312137c1bf275509b6310900a84cb00f401f85c70a71094628a905e82cb00fc01d92711f2224140b2803d04a218b431986310c92196432e81dd090a474c4a288a110f614dc28b82a31266191c27884f5123e4304475425f88b218ac87a42519f2205d44ae8f91007e00ec9388905002a01ac08e806900de247c27f84e9103a094445081131c36385435f84f512aa23ac22a843f1c1909467c8803f007649c448284590d0a0cc418482e910f60bb40f8864514a60a844a286512235086e2d885bb0b6a4cd449442158b6a1a620fcc43f093907d6813858f20d507860c78dc083bf18fc24341dd807600fc0e4c631090d070627a840c82eb00fc01d877082e305442a584ce826f044c8f7410789f6055a082c5c327e503c6652914681b30c241b140af809e012c2d685a1050102860238043237a374468880af01b204dc66380f10b92172c0e381451b9238640828ddd047a205440380a10a4638342008dfe820b034c9a240f1815e46f407885c7020a041c70680471ba202bc07885c7038e372409b8cc707d21ffc46b823d0a4637743018e18820f011c6e880af01e2171c0e38dc9026e331c8de83b70c0a18049c78ddd1c3237fc11e8523100d03c60218d11237a03c40838e19014205c2083c107026e331c06c80af008634440238dd1043214ac2968dff1b920fa43ff823d1bba034c14f4171826e331c47183e907d637fc70a84791c22141c0bb8dc0820f04dc66380471ba246f40e381451b923864050892b11c6148c083938f1bfd051610c83bb0a8e15ea06cc0d9026e331a06cc0d9008634440238dd104ce377411e92811b9104de0218d11015e0b640bf81731c1a38542828dc0820f0edc1da8e0d07d237fa06cc0471ba203640f883370092207c2a2880e81b3011c6e880d91f3237240218d1104e637cc1338ddd020e08f4663816702e636ac0c38dc0820f03640218d11008e374413980af0b26203c08386b7103d041e02380490a8903660238dd1008634441338ddd015e46f42a38e1901b217242e381c7234a3724663823d100e148c082cdff02070ed49c740d9a37a011c6e885471c32010c68882730b2e37cc1338ddd01b217d4078c41d1c19036644a832d12ad02be0218d11015e02cc0218d11015e035470680cf198e034c6ee8073008e37448de80d903f246ec2a485471b923864309823d0142205206cc0431a2246f45e18bc104da010c68880af01a6011c6e880d901aa383403991bd0b4606cc0fa85471c32184c0508841066622f44ab839b04be193447e40d981b2010c68891bd17862f0413640d98086344405780d31be603547068073008e37448de85a303663d2c0fa85471c32184c050884112ae0c9c45e40af808634448de8bc3178202bc2168090814302842fa8ddc815f010c68880471ba246f45e18bc104de09b2050c5f1008634440238dd101a60854133829e811714bc8c482488113170c7ab405788e61902006c00d02f200340bf805580060dbc31d848680a7000c1b7863b090900360d1800306de18ec04480c5014200347888bee801b02bc050923d0696068c001836f0a32146c00380d9001a0b0c2ad835b175a2fec601940d17ee1234045400d81b2022405d81a3001a2a641ad8b6a801b03640578007014248f41a581a300a6015c02a800301e20d6c5fd8bed281a2fdc1b2848d071e10e43ac800d03bd03c606c81a306b62eb206cc0af000e028487040af8112031406381a317f231041b08c988143022406380a11932031c0d18bf9018a0d8462040a18142022406280bb16e2108462340a1814202e41ad80070c5e19ec001836f0b4a1654306927b09ea104a050c0890176068c5b5842103462ffa045cb0924ae4652044c08916ae068c5a4800306de18ec0458171090248cc5af408b8c76000c1b7808916ae2d7c91984848113022c5af808908422d02044c0891686000c1b28b4500ae030405f8b59169e001c5b080a10a46495c5a540a180060dd43a486f1233d0226044808b96b203345a781a30a262d22044c1a3169202245a080bf169e05643718b468113)) (q (ReplayFast.packedGroup 6 0x19ea037c01501c23e0c110867a807f171c2b88532807b00dc1f483a9218500ee3229362802f19149ad40158076005c00a803f12ba255495d8015007e00ec00b895502ca213440e8287119208c42ea87d30e2a1e3c7ca803d126500fe01d8165007e211c3228165108e17ac0378068807f07e401f803b050e20642da85eb02ea01a210ec5b5268d07e62f581f9063a01a20fcc5eb00d2005c32b894d06661aec44988bb21ee3f448788912807f005c0b2803f00da0c7410e883f0666224c45d90f703f224e432f90f112261aec7e8421d807e00ec322806d00de16d40bac31d242e195c32286850d760ccc8238fd1110222ac45782a30caa13a422c911b0d3501be32b831d02ca1aec19990471fa220944148831106a1954274845920c901b62f5806880d706340ca8db2807f17ac01f80698cae482201fc165108e00ec18e83331132230c15186570d7608c47e890471232240422c87c90caa044c98c91ef0e8100ee00a887b0d7600fc42f803b02ca208c43a801510f617ac7e886b110c60ccc274845910a62c2c42b403f802a411c43d403b802a195c43d4039a3d206fc1828f80802f00540358069007e01b4037825904ba1afc14285c9002e0b0c95c82fb12ba207482988eb0d0a08ac13285d92402251200bc259007e00ec938806d02ca005c0f990610d7e0a142e4825d02ea087401c8899125e24f4473890112320a8c323834a843b01b40b2801703e641842e485b1007e0974322828f043a20e44148825107a20b441888350a2a0a941a5421d9fd208ac1b8888f11220874442437184560dc445388d1063e13a48c0437184563fa41d782650bb213841b8890e875f22cc4848371863e13ac8c0428f80da059400b81f30be21fe414783af1002200c15185170697194c86042fb802a059442692b91049096600a887b2572214c35e8875007e0974142886910ae172432188590fea13b49b0421d8bb2099210dc66306661ac20fcc23104b1070632391268073145428b892f076a24f200ac015043a25340fc8039050e206201ec03d007e4cd429b85b125f100e600a821d129a07e42ed803b007200fc9388901277e1f843c7821b125e16cc2fd843d087e0704473421b807a00fc29b93350aae16c410d421d802a21d40fc821d045617c42ed8687007600e401e803f06961afc28a85bf037e0a1466b8eb30b92239c1f183ed0da63ae493884f10ef224043da891885ab0a948c1421d802a20620fcc01502ca211a017c327076d0056017801509ca07e49df8165007600fc938883110be19149ad87cb060a0eec45541f98b6a07760ee87dc802b005401d803f091212dc0179271090e118c10e93bf03f223ba10ec7e30d8a476200ac02f0b6a00ec01f801524e2121c4678463277e23443ee84e903bb1b0c34c4015807e00e4206843d007a3d8c01785b50076121c938846303ba4e1c2ab801483bb00bc2f887b10f5e1b0c7a793bf05f64ee44774015807e00ec243846324e201a401785f102ca01b401c840d079a104c14f8593007a3d8c0ee848900d6005416a83710c86157c2ac85610782153420d841d19aa3a8c6c08d39018a010c10e811d1b910dc603485f102ca01b414f803d121220e440284e9050e3a8216ac069005e17c40b2806d053e00e416a8371121220e440284e9050e336a1b8c02f007200fc32185590a460f04673841b0a990b5601785f1007600fc16a86430ab2148c1e0854d08360dc46cb43c191ee4834487437180d20594036829f007e3c8476e8675047a3bd415d87f485ab00bc2e988f312122014326853e805f00bc438864502ca20fc2ed82d521121f2c7a78371240623ea1b8c03b007e49c2132c5c10a2a06fc1328f5d078244643e9871506e21e7a1e0c3e107da4d4c2c842658b821e2c3c987530f421c5c3e8824707ca4462017c26507820b542e0802f0f9a1fec45985150bb61704343822b20ce1fb43e988570f321c543cf81bf1eba0dc61f18246805f0b542e08165005e1f9c41187f3107220a452981bf045a278c15287d30fa21e6438a87271eba451c56882bf05820dc4108907a8783190c32283c087ff19347ac42d585aa0ffc80187fc885b17749e743ff85aa204a1dbc23125e50b561db86430c8a0b541e0c26510d10ede1db81650d7e0a142e4882d0fda229a1dac5c707690eee19387be876f059441f87ed11750ed601e803f0a690ebe2e487fc87230a8c128438fa0160e367e2935a81b30a5c35f833101b10b5649482d511c10dd61828f4f06522aca1adc7e10f1e4e1a16ac03d007e172c29c421b8ba617e20b2c165007600fc10d927105aa2404326835b06ea20643f0879910ea451c2ab83fd127a156496f894c86eb0b540b2803f007649c4480864d06b61f843c79035007a24bc1a585370a7215a42e985570b26166c2d8893d0bf20e343e2435b82ca408434f893d0ba61f644a642d5807e00ec93882d5071e0d6c2da83750722118c24384e50d310e4616a835b0b6a00fc01d927105aa0dd483386990c8a13a4431438f85aa00fc01d927120da0dd60b287cb1e9e40844068375277e20021bac7d910250b5601f803b24e2059401c85c306ea0e3c81088f710da19349df864514a61a7c49c87d30faa162412e93390f321c54362892511ba3d740df9085048e0b541f48463104d0e3e01f803b24e20dd42e18165007a) (ReplayFast.packedGroup 6 0x1de48ac46dd8c9e196c25f8f7f08c2099417a8557059e04342d446d58fc61a8c3f186d50d491b6e32c85690cf51b56326864f0fc6299c36d86d51fda1a744dc86e30fc6299c36d86d50bb6281a36dc7e30faa13a48a846d58daa1f8c36d46d58daa1f8c7f684e08db71a8c35287950c9a1b6a36ac7e30e8a44f2364c4e50fc6299c3ea86d50dba1b8435186a50c3615f42ed869b0d921b6c371cb131ffa2a6a370c7e322bd1b763f1879489271964216856b070e19e425b84928dab1f8c35284e50fc61f542be86d5229e1a8a36ac7e30d461f8c7a985890e8a188c3e486d48db7176c2b586a715991b2e36589e48dab3fb42708a670f2a2b4c3ec8a6a8d9729a47fe8ab48d9327d43538a068d7b10c41e291d48b430f1422a44aba29236f410c81ef0736199c2f393250b4212ac9b2811902820f54301843a8d6f0a1c98644038d124e921bdc40301460dea329c027038919260d381a5096918b62b8860e87e700c401b83f28c570f2c8624529806a00dc2dd85288c1b195c33e4609999233bc2468cea8b1f044c7f88f8487ef0ed47bf40b1816224ea1f2c8d51eb902c605888db0b8200dc018803509da0f943e9875d0e2a0fdc2c7824710150f96058908d11b502c630483e5126e02c448684490b920f34272840b0706118c49190e90b7618344a184e106ea1e2a058c3e5126e11241e6880b0b8618242729001124618343a987d1016118261f28609126d183601a80370a53190c2944609806a00dc8f292c112450f9630483e509da236a304c3e511b618162da8031006e1a643e9875d07e710fc1f943e58b6a17c41e684e10c0a24344058031006a08b412387110e2a0c143e983e50d320534272929a8c0b24dc2da8031006a202c11682470e2a1f4c058c4e90d31005600a80b08c07005482644b5802a12d22eec015255d168600a8a948a6300542984597802a4c1a1bdc01506f50ac600a82b089bb005426e43db802a0f6a2c8c01523ad15ce00a85728b0f005484d455f802a41c2185c0150615156e00a904887ab00541ea43cf802a0f3a259c015096500b600a802c80fb005403e455184020834761454b8402083469e45498a2a191c15188328a8b18ec318863726ad150656291288a7f416c0ca818d1b8901ee024807a8a730cac88f43e58b860f9201dc2a5007514ce10186f48953193494f438b8c860e2a078c22d01e1129e27b8f7687b3049c8e441f987b207e2208c07521290ede27d858681430114050438b8d0a440a186c68922350bce3238c0a85b7191497240978b4a025a01ec0370e0500061f480050db2027c000800b00790a7e93a8f4c84870b6c84b407b819601ea0ddce951e2e06346b140f78d863d9415291db0b060c4a055c2f305d603dc97d40898096014421980ab0a5e13fc1eb843525b617842f38089108626e4197830d0fba1b0c4a8906d125a129c84688e48113012c02884d3015610cc29784ff07ae4b6c21a85cf0376090c81087e10f321f7436180890c964a6c0a688c710964e741528878811316d48448089105e22a49a3885c811316d4325840b06de477c2538809011222d2121c0ab037614bc028804b086613fc1eb84350bce173c47c864d1282204404484e0837702ac2978051009610cc27f83d7086a179c30d81bb20161f8c36289410c860a7c49384a711bd06ee028804b086602ac29784ff07ae4b6c0dd861b20161f8c36282430c8a217414fc43f09da12a2121c84b0c3e186c94d814d273a231a0ddc61b00a2012c21980ab20161f843c787150a5e13fc1eb84350b9e4b6c269841101360a7c425881b0b7208ac14382430bf206ec2ab85590a6624c214fc64325360534800861f0c3620ec9ce88b483ab385c6b081891d2507460c18e168223054499e913b22120eda087c461097e120a055c0ab1ed6248408784e912c1043e29c85e112b217bc428804b00c201340328821053e0a1c6a18ddb1dce06540c48ed7069a398a055c5390096014405588ed0bde214421984ff12c2129c8088821126a053446683250f6d02ae29c85e7129217844ac85ef10a21fc421f853f1ed6241c05584ed12c102ae028804f0082012c0268e0b1d963c8c6ac810f022207540e88389071602b4055453f8a7217844ac85b7087e179c4a485ef10a2173c0258051009e248434484e707963b2c7918d590a7a094c96485f68a73012c0288433086a0f5c29ac4ff0a5f0144026865b097e144e23084b089a7164c2cc8434898706340ca8dba8953012c0268e0b1ab2062428644a787a24002250c65b096110e60c6818b1a2110de2808e8887cb08b487c906684d3403439e84490b920f342f0851d0a3618bc00192a506de10c421a933924361c0492e8269179245c21f0c015201a1cf411184490bc20f346db8431259a034c7cf863b0c5e130c71084ae811706ac04543c1885e4dba1ddc49f21c50ede19486210c52450435143b5802a3e1a1d7c3a9006e032c09a86ca86e30d94947434b806202ec36442fb8186032c67642bf8cba19fa147c4610cb61e8a112c0150c6219e413f822521250a16174913705d9099632d855084b316e411582870481088611682a5037e191c2df87d30fa21f2c3cc87150e4e0c147ae824115a20afc1608319075a0834098812483f308dc05a809882eb1d1481b87790fae134c2c0869882cb005403e82210446))))) (q (q (q (ReplayFast.packedGroup 6 0xb6e4c682db136a0bac4db83291e2614a453386bf136514a63ee80f712e911d619481511ef50b6e27289b505b6448c4da82eb136e1a644c6838b86ea1f2a16dc4e5136a0bac4db838b02ee25d406c898d12d20c9c16d438b936a260c17589b7131a0e2c4f142eb8d760baa1c5c64512e90bae1758f9112d10bae896898306560bac4d881d9071626a482389a308b2263415590ff02a211d2249d1691bed0e2e27d838a85d7197c4c682eb070e124c7e889a8892744b44c182ab04620cac3e487410ece411c4d186551fa50bae8968983131a0aac11885e50cbe0cac2aa81cf1fa226a417587c888ef464c69d438b8d5e26c44c6838b22ca26a223ad1430e550e36286879b0d310e2e35d86b512d21acc199898303b20aac89a82eb8e821cb487f90471345057e0af8e6685b31904240836f00050ae62ac9146855323b421f8958842f16dc21f85fc83e707cc10b8754851b0f2c27384d08503023c140425180f2439a0eec44f053202cc055c4d30c29020e321908480230a34041801109e23dcc23a863108ae13d427282a903ba2bb456185c114921914152869b0fa61f443c78251220e417458f8b250b0a159c594843f0bee155c7ba85370b2602aa0eec2b905520a34041801109e23dcc237845709ea13940ee8a350b8242643bb87790f1e1f548928fb30d7e155c8758a5b14a210fc2b485f70ba2295a0eec64505b22ab40ee82a50afe16049d042d98c8a421215cc2a90106004422b84f509e2139415c8aed14f22ab451a82ab0c8a0c3434b42b985520a3400884f10572191416c908515850b662788011051a0aa415c86450b82020c22b84e5054a3d8434d87cb1ffe42641908a8c85730aa4146801109e213941538a488553004452e828d002213c459584f515fa42643bb878f0eea2b5c0418f7308de11d422b82a504a22cdc1548fb304ba15a415c42a980220a342788b2b09ea2bf484c8ad70ef640dc15442b9967a2cfc2ab85b7087e4e62154ca9f16560c840a890f2854f17048f99098851b0044278846108ae13d45718b07162e28fc322920b2121077632282a5061a1a6a055d2810a9d020e008846109ea13c40418ae3160e3f7c58b40838ca21954041801108de13d427880ab15fa2cac54f8b3d21321ddc3cc8fb30aae15a459b9147138502ae041801108de13d427884e50ca2195430d80ab15da2a3459290891f6615a43e98557163e1e648a389ae8157194432a8fdf14f22bdc7d985690aae2bcc9d581bf1341020e00884f114ba292427a80111fbe28d2008c46109ea13c40558011010619345148fdf146d020e00880ab08ea118422b84f509e213940418a3714560774520864321d60a9c3e887cb148a1d9c7a790210dce290a0eec5c104ba29140ee93be8107115c23084750156004430c8643051a1f3c0418a3b04ba28e2146c45709ca2b3c3e5847509ea28b412e82151461020e22b80ab0c32190c23a8011051a1f3c7e787850bae176c3b28083149a1b9c525408384ba272c4dc92c5144640ec50a4011815613c47b9846f08ea118422b84f50022020c327864b0c9a0ae47ef8a6f15ba0aa456d42b994f62c0457f82a98ad23eca041c64509ca186404182a7055242243e887cb1e9e408434f85850bb6417415182a509c20ae458d89f9258a2a2215cc25d0ad62a1c1fe89f685532b9412e8ae8854f0e349df40838c8a186456c8aff211209743e58b031e9e402a008c0ab0c8a118422b84f109ca43ac3e58f4f00224efc041861907160a9455740838156139487587cb1e9e00449df8fff0fa61e3c2dd846f08c2115c27a84f10c9e020c15386f515b10a9e27884f508ae118405584e521d61f2c7ff8f4f00224efc3278083055211bc318863f0d4a133418e83c90bce17c47d9830905d6151c27f86bc810729ec8488a6e802302ac27290eb0f963ffc278846f08c2119423b863108ae13d4008864f0c96193404182a6855319343258b0121222b72041c0830ad61afc8928a7e854f2c0c8488ade810719e47d986bf1501004627286450c320e2c1528011155e139487587cb1e9e40842dd8645223a0e2c15287d10ece05dc0b583ff0b9e13842a68387093206440c584ff1c490046272838b05520a9415390eb0fa61e642948557275622948a382b9056a05fc0bb816b157e15ac95282d91b3233046bf8d7700920d9406192590106004216cc6730c0e35e46c585071b1102ae278846109ea115c2378f7308ea02ac570864d05b209742498af10fba1afc8928a330a9229da16cc4f508c213c40558ae109ca2bac57c85d30de61ee2055c4f108ae18c4230846f05b21bac84887770ef21e3c3f186c920420c7437887010c6218fc90193bf0bb626e450381f101551c0658985b70deb10fc9f393868de31bc47fa93bf15051bc61968a9a8dd72c14593864d0b6e10fc80587e10fbe1e3c39693870aae19fc17a8309148e2a2c089832d22a90b6627884570c62118423782d90ef2424458284930fc21e6423a825d163a1afc33c8557148e451c4d642d988de118431887e305b2124e32690d509250b663f1902105b22c3a249d02108de18c4278849316460b662b582d889271934810845709ca1ed43ba87670d7e124c99e84e08dcf1afc24945678ace4bd2372d37709051b8e07491848dc3031c95044a788d23da427b84ab094d1a9636a86a30d4a) (q (ReplayFast.packedGroup 6 0x340a3fccd23031e36ca0b2c0d302c907460e89038811739c47138f331cb23e6c0458d7e882b36ec695818f1c450ec61d8835c82e311640b842dd8ff238ca0e8c1d11c950b4e32082d305ba0ac433d8065082922f60c88d4a917715bc03e48af9f3a399a207c8af08de11e42078640915f015445742a789d20a9a448cdbf032a34ba1e9c3cd200102661e98098881716542d2840a8edf16542d28412879f0f3c3b78890916710fc50d47f3808a1fca420c049008a36e2079c14101e50276420809d1d3a082c769470d826a00f2111c2230e19227e1638fb0904b12cc44f481390262092457d1a9081922ae1df8384914f06bc0e548a185d24a0445048a3836a1902450c6f327e201f244fc37d0059226617682b106f2077a414d28b1051225615290f08d9b28cc2748a2a8b03160475746b58d9a1ad2449c3a70d9d11c623888530709224601684b306d9223e5e6818727f90496097812490f7191c95f46cd8a321b3243ac87b10e9222e0c581891a951fce02487f291131084407482d87460ea46fc4825905a35a40958d78903f207c72d8e4f199636cc72f8e7f04122092442c36f00060da486b4841813a2102002c3ed0009220607d93c690f7032440f4875903e03340628cce806300cc01a8031197d21c60da82dd056521b6a018abd05b5218e69988631b8521a61e6843490c7065473d485f9ad235ec0ca8cf890b3062c6f148578cc60a12100c20d0402395a429c51d20ad213668c81891b4d211e0da802c8987342c2618dec9077011441d48438306062c71e4813825e204a36ccd0b0bea344a366d2890c8100160028843001502761078207041a06b47554081826a002c0408d0f08f633d4092816b19fd002e01b86cd0db20fb48c8800b2185020604080310d9a0d2c36c82870139210e36c91c2908306b442046b58d6a072c28f8640835b07f40d68204908308241088ea4907f396c2fa8e6e907b082415d87fa8dbf1bac0ab4377806a148c1d6837686971b7c1a5483b8092011c6e748399a8e062c682483588b24e52419c8331c5e06546d148338326063c6eb47f99cce060c6ef4561a06214fe29f8d531cfa06246fb400187d24a8c00086d90ac2431a0edc1db0ff120c6011802702ad20b6098812f024e36d2414c01302ad209e6268c4b0c8120960958000900f34d46698081100d1c36025870c814f004c05346df8dbe461a0edc1db030a060c67a41db9ad2063c67c41ab8356076a411c32113b10bfe16482fe87630ec479d83a71e490ec61d883a31e5d207e40f80c30196336240fcccb018e3982407c80f1a4602ec6654819903234aa40ece271a6a063c6e24819898639ca40acd5b0312383a409c135025235aa067c04b019e01f2408cf130a0a3c2a08fc11f1afd203e06180bd197120367ed8f968f2b361c6ef8cdf0f2a02046a2480b8a0a3b8a404cd451cce06246ef480799a635fc3ca8dc4900b0d1487d4803a70a1152400d06d0c8645e23ffc0b301c51f9e6c68deb19c21f9c6a447fd841a1fea3fbce470fee3a2a3fdc131238a0c0a3fcccf71ae606246b347f78306383a3fac1891b511fce0218d088fe302fc0628cb6822b039c08a436b86d6121a3f6ce1d031235923f3c0810f291f163f387c519e91f9e0c4818d1ad91f660c58d128f9f06240c68df4823f35c40c48cfc80b7012402d40f381e6047a3e6d2ab02391f160c58cfa8f73036c22a46e98dd20eba341c683052e12923dbc3a925511ed6346868f09fd103e2ca85a5081d1ebe77c86a91df508163d78205041e080476242058f5e3af41028ed28f5f080c108820d1d7d1e9e76382011da9136e2d784db1b39128e25185448b1f19342c747a38cca12c2078c2a501e24d4417945ed879617b20f0c7a103c2060c68847a19c4a0784698479b840208346e647959abe0272367c1310d9d1e4e3c9879519e20f9c674479587d20fac78f47939e3a33b41f68f368f0f08241068ea68ee30ea4000476f86f200b23b2c22d0b8645dc18945318d7214c23adc6450959003e0a8800e8d4308b435042218fa61e6411091468eb3170c98946038096180a3aac021016d1d3e047809504f91d2e01992508e9317a498541e1830a078203bc07726b11d1e68b8e1f0312368a375c0230dd507de0da81f68e6f41cc2fe839c8e2f37647018dfb1ade032438b47239a1233d4683871780920e840924711854a0aac50c448584fe1212387ca0f0556286a386c0d300f91c0e6e58d3b03123952380cd7f1aee060c6b846f580da13fa379c04d009e0ba2378c1b704721bae01082b28dcf155c1f746c99ece299a1c3c38717d10866027821900f91b067a78a668d7b3de453346b58362072a01cc2a500711ace7a18f388d5f0c8453c4691887e2b52339c32b064a0cbc536465f93d20cb44e84291a502073414882788c3316fc854460781d2039c6d245fd805200ac15945859b56062468e45819b260aec77845658a460eb42b2457f94be0a8c50d4567943a0a8c531455594da0a8c5134419835614ca138c271083216ba1f0c5810c3a1a44266426987c209a498d42db85b626322a7c6d50ef242422a4c64513c5151e0a6853789e20bae1eb929a85b70b6c18e82eb136e25d44da88a301ee1f744f189830a6e0cc44b4453785d644e44db42db931a26d417589b705b613b4274899b13524044294c14d0d81) (ReplayFast.packedGroup 6 0x10444f584e913dd201e2e182a5045a132a21dc43b031606246a6443b9be20634687424f9a2a093c6e940c98bc210ea061c0c901863372400c3c70786185a3fbc003075a0e846454435a59610d23f9d03725851fc60258051086507be0f7802c8fdb3cac7a38ece8fcf17844344299845a2082149c293053201f23eccabf13f21eec54447c19ece3fb21f0c69907c21a5a3d7c64b09c11e8615582a514211e562dd82da8f270cbc4f240398b7e00e23b8cad3064e281a0b2c04b02c909ae0c38f1684c3098413585ae8e8f16d47eb82148e6f1cdc3a38191032634523a3cd21032a36ba39bcd531bee063c72046c990661b222c2c0d524f50f561ea931c87bb06140c18d0883c307842c287a087b70f741ed46b58d6a3002388d3c11d290bb615882ec8e0b39140c38f088d6f031c3b845418ba615020f0c14d03c1003e191800e8aab1c442aa447589d211d2332c32126fd07762f181dc88cb16e435b437187420dc208ac12702290df6232837c80df0f0c03745978cca165a36fc8591dd91b266a08d030322345a35acc67030e2f8a2f6c4e10ab22b222eece591ba6062469f406b9cba01ac681818b1a45148619485208aeb0cbc194865e8a971f04785452d90c61f3c3ec45218d920c52269d289044d06ce0d981af044d06d62ba867a835b367c2698efc813b06b404e41b1836a06c411344db9b3e467c70d44d385763aea239cf39235e3ba2238c2e904320fba175c2eb09fd11be3828367039106061ac8180883304d40948de6881f0ac4998440d907e39aa052c3cd01490f06019907a868701449438397108d0b4e7ea85fa84e316cc2dc82da83e73a5472681831c3506de0b088c8820f03040668d44817b09c4048408d818a031c771408b8fe2203a009d1130026058c04540818fda3a5a03fc1c921f5004e04581670025016605e80c31979004e27d85f10116195c04686bb081a19dc1e190fb0d5a0ccc7c892d10aae1084941868d020e106c207805501f646a46ce81570b62008c03f90cf03e6004c8fc85cd0af60f7c0fe841b06663e4419f88130fee01647998809068600f475a8cea80b3204c3c982db036e1f9c1e0803d05923822009cf910666195c01181f300fe19dc26385210aea172c2968013067e02e418e805910120a1c1698081082313b427389fa8103276c4f789eb112a271a02cc79310261fcc3f388070f2a1e1c1e08343059202046b88cc91b960164005440f88de13d48e984110b41103632b86bb0cf60cec03643c18062204c3f988070fce0d0c3c38fc106020e8439a923119d50db611885ec868735540c48e00811b022c0b3808c85a73b3c75c82d31c2d023632b808b0d1a01b4199808d081e13ec08342d388321eba0dbc7931002261c4b581d91375041e07c86de811b01b419986ad011a195c045868d0be20f1c08384d909ae015424380fb23a611c4159852b036e136a083c10702d601542e68d9c820f14642b480fb278e4c546ce83b909a5025e81e904b0d69023635d86570cf6025c045808d0d1a43f41a18b3101f6041a04bc2d309f61aec32b867b061e022c34690fb0bd60d0c04b8b311102038a04bc67b012e05242ee843500ba4f1c59880fa85e3205474542d380da1aec32b81db868a19ea052d30f0869022e04582d3014a0f342f586bb0d1a195c26284c721f63e44896925f21c60db421a85f12456029405184f502e605e419d833d00aa19ec1788219047206bc3a381db1026207484e80c9107a152c715436d80a2177439b83b51fc90b4e04584f5079a17ac35d83df0d1a17c432b84c5098e43ec40f847d08e6042409d840d08261dbc320841b0842112c2cd85cb06da026416982b3003a01bc03e83b503fa05bc3fb83c1213a207409a803d1186060c704481f89ea0cfc0c0455f8c7a18ec2af47f791121fc606487f08feb38746ef85f51c1d1f062fa8f188f370b2c1648ef28f273a6c6c1883d1d8d0b166fb8dd3058a37aa20ac4150f2606143fa47939a36060c68547918f2236a468d81951c751e463c888bd1a151e460c9818f1bd91c8e47484e712391c5e27389ac8e0321c415981b704f51bc66ad8e47031e383a375c6531c4e37140c88e7c8d6b1f0442b46538ca639040c58dae8ca7061c86844298ca6361a131c42904c5194e6d085f51b3508060c28d528117022c35d817d0402195c19e90fa8403022c10084210d7617c493d80df02762322040c7f31c0a33146fe8de50f360e840404551849e14ca100c08b0d7605bc100813b0fed0806045813b0cae1aec87d816f03a21aec045847d02f205bc08484730276232428286bb180a195c34686410d7610ac43a88af108239fc33b912d25120acc40f81b50402334c7388dc50f263ccc8d943c18f2221340c281831a0d022e32b86bb21f60cf432b86bb21f61a347c4912d067e0cec871867b0e46108421591a5030211bc23c82dd01160f042a893dd114607ca2a8c81310ea194c2a886b51aea38d441e8e288d6b060c38b46538e02194c71c883d1c55194e41d818301d237ac3cd882d0d9d0f0635a821f0ca5022e32b867b0d1a453421585eb0d1a17c431e86f10dd6432c1e080b727b201cc29681f70115233e10f90da8e471aec89690e30cae43ec19f88c88a9706140c1854b0e45232640e87f9118734840c48dae8ff306140c18d148e8f1d1c3fc81850306))) (q (q (ReplayFast.packedGroup 6 0x58c389901f0e4613a44694043a39a19ea00ac00d00060dbc024809d00de014c25f80490a3614741dc86710fee19d4021800302f224a400a8c5918062d846248135041a001200ac00d0086012403781791252014c25f80150cea146c28e83b90a32046c0b1901f019a01340208ba90e4604a42768376819b058c38984210276060c5ff406f80a60054006800306de16742ca806f0c22015404e858505961c4a037c00d00060dbc024806f013b05e43b7406f809248e4021817900de4f8438b406f801a04ca024c00d00a9010e00a800d0a36147402984bf0772000c01b8bfd190a31140d18049074201bc33a8c57026a411416190e3177e0624653842116f90056097800d00060dbc20580530086005402a817907da19d4066851b0a3a12fc1dc85190a3e04cc04e81cb0f3a21b49ff870d260904ce0b1901e825f010c00180cd001a146c28e8053097e0ee401b85190a3e2ff4642924719520124037867518ae04d410581cb183901be0068caa802b16542ce80430c260034001836f081618bc28c867b166232ac922805502f20fb400a8aee808700340298671195630142828c98801b05f4317800d008601bc003812e80df1694099851b0a3a014c02184bf077201bc1e1859d0d7e13d48ea413382fe05ac0378053008612fc006862f0b3a169c31a851b02661ae4354842104fa131c27a927b059601cc48c855e826713c427f406f801a18bc33d923900dd049627a845480870034092862f008604be1ab867a824b000c1b785a50b2a42ec0bf816b019a010c28d851d00a618bc006867b097e0ee428c851f068202740e5886d024a012464593e52812235a092c12500060dbc92980370da21cec44783030d26314c61d85f518b1049609781351729010e0298671024a05ac02141258b3a14642ca851b24ae087c30a9156808700340298671024a146c28e84bf0772010c0018c051932308c5d38be718b608243748248824b0034029867100df18bc31d863d104e2e9c62d93df0ff900360b5800c802b000c62e8c22801b014c33b9245029219d4317851b0a3a09341e18015097e30e41dc81330fee05fc16c806f009a00340928c0485b330e4001836f0a3224a44368125974e04945f3424d80a619dc92286750a36147425f83b9026605fc126870b1872000c01b8c0519322e9c5f38b63025e1eda126c0530cee19d42ce85950c1e000c28c851b1662308c65a8523165a149ca02404380862a6412640538c6a0b640be80529253068c5f780c5169103360d18bf9019a2fba021c04900862dda385c62f0c6a013c54c870b0abd1a4e00180370da21cec1818c3b27fe1a4a165c06700c21152094c12917e204ac5d64129825204d45d942c79e16141c78742c5858a0b1c16549238f6a248a493c2110406082474c49258966120a472c68f1f4d1e9e47287a691bb23740c681871a41248e7f984fe8f373b243cd8df68f9f35443e78e7a91bf237c787491f897e004a48cc11d0242009c07a91fc8f470e6c3d142cb85963b1a489c59b191d243e6c28ed105763a7a486c3a507563c6a45dc65b1409134e17384d28adb15b445d4909a3f2087c2e5919c848f06fc2df8246920b40844dc40f181e24d323a3c2870e8d0c3622c830c83730e8c0dc4901891a1422316c5c70c59199e18484b7057d15be32a839083df199c8f39287072e07ba078c31d01e10e562f383950ada4ca20f4c1e90ade4c223cbc7970d8643aa47ec5cb07064bf247dc2a509510b6631782d891f3178c14b88f78d7e4a5a479d06d20ce170c16d48ef8caa0aac82e4573870615ca475c4c7098a161a1a5c0430695239e319867a912b078c13b46318c6219ea2a5c54b1db50dae1dc8fe706d5210e44a88431cf1060e5f0818317810bb637982ec91cb080c1068ec08177016405d8d348d67390c0c38f0485b318f431d82d886171acc74a426b84d63a5209fc04d027e0c2c0904099846e026244ac8431129238e6a78e3d031e37ca470c2af241d237e78585011e2505161748145057d208e4118d2c91b7236c0c392e291b738f40c68d1c9087236c4218daa8b43038430585a091bb389c69a81931cf9236e0c381831be5235678b818b1c3523462598a7500590da66a78df3031239e2064c3690191224613382e88acf1e842b3443b8876224499d48c38d7e484a45ec6bf22491ee61e287b88997191415284ca91473cfc70b848d1e55225671281911b81222669c8dc90312394a38bd3830e2e1e72440c63109010c9e19390288193040c0644859910221621adc35b14cd2166886850a909b1974142479f83e20ba23c9c7932491021e42c884d0a02140c7394085810e02143cf4881865a142a411c18b031a343232fc8230cbd218e0b084888f2b170c3ca4859909a3c142828e7490af0ca41968a6a909b3c3478385071ced211e194832f13cd20ee2cd827a886f10dc41d45798af23ada419c8331e8921067b286c30ec920fe3188678907720ec7484565896a19e2105c20b0ac920ee79a85071e79137e23182eb09bd15e62bc8e8f0a023a2a21bc83b086e3a3241dc5030a0a3cc2419ce950a063d02416d0990ef21b52410cd31032a37021bbc00306ee00f460b44358bc2112421a873c8f270ca43c9481f8b964bf21f6c00307da0f9c5ac481d9eba496c16048159c2a4c9c724480f9c12387429e8dd28823) (ReplayFast.packedGroup 6 0x80c68a812b05ea01446ab885510c20ba43348461096211f423d8d551ac20e840248cbd000a031404d8349008d0126026816d036d00de00e80650092013415d8cfd02de058c464400b809e013469f82031a2a04ac0288d5717062e1c170848d0922123c6ae8053006e10f40658cfd08fa11ec6aa8d610742034469d82b5057a41743c18179197a002c02c850e81a3007403281c48197014c00e8065057601260e28d3a806f00dc06886ed009a3454024919f19f901266ad804d1a2a01446ab848d1aba013c69f820302560b8423e847b1aaa0dc43a686b7075e32f40b68d34806f0124029804d1a2a01446ab848d1aba0bd400e865d0cf600dc6aa847d080e11da029c053019503460288d571ab60e8c027804d073a1fac68a8d3f040604ac1708faf088a110444b87e7110d032e027804d073a2152029c0491ab601446ab83a3009a013c17a82e91a2a34fc101812b05c2014c39c87e901a23eba01bcd5b009a013c17a82e91a2a01446ab8d3f040604ac17080370196014c39c92b101a301ec08383491a69032e6ad804d05ea013c17780cb119e34ea065c04d1a2a01446ab848d1aba0aec67e847b02de35842828d348093013468a80511aae12346ae82f5009e197433d8d63073a34fc0308019003a2e24024841724f6168428e85ff252e2ea469d80cb0e1246840d540cb840604ac3998300809301446ab804d1a2a12346ae804f1a7e0f7c0248d490256080c1ce80cb1aaa0e841b2837320ee1d42065c04f1a7e013468a847d070633f48cf86ef0e76014c15d8ba91a75023655381148093123433b8d5c808f011c73380491bbe02347198191093d023677480471cce01246ef80cb1dc2037c0738ee701d2351402580d102b6108466f8ee3011a05641d183eb1b0e049c8d8835d0a023b7c0fe8ee5028e4a62074c0471cce01246ef8195093d037e02380df1ccd032e0238e6701ce037c06540e7808e057a065c0471cce032c77380471cce10ac6a281591b0e011c73380491bbe049c16e841b1dc5015e16f805681bf01246ef80ed01ce0e94719404982ba05bc6c380490262037a024c04901bf0d4476a404982de361c71980e907763b8c21286ef0e7601241cf83c3078a3b9477592d9058645a4245876a809304f402683bb1dc6037c03e8e33084a1bbc39d816f1b0e0ea477282e302420b0c02492d91d4e087c77542e39dd238cc1d4848b1dca0eec771816f1b0e03a4171876a893f0cfc76d43a9827a01341dd8ee301be01f46268ee9093e0ea2212c16f231a361a1ddc16f1b0e057471980e906a23b54098817302ee337c77383eb231e1b821d2c1591b0d0b768c792b48197056c66f4047833e011c16e88091dd2108440583a4808f3ba40658ee30842011c7728d45030a38cc28183a582d63b9a171c3a508363b82065c0470a0e3b92023c4250d2a3ba476d8ed5250649e41dd8e3301ca03bc17181851b0e3b043d38d45008e032c210842b1dc63b841d186ce8197032c2108ee28d2b109476d916f093e3ba2212c1871c664a0c77443719ac235541b88d5a873b34fc1648d1485ff195441a42618cae411c009867c8057416485e855a804b1ae490985df0c2a1a5482892cf0d1a10941ce82ff04c20094015823883b719240ed46e39c42102a368c5c30c6e4ba412046a186f6048a134c4490b920f4435f88c304d2103c7af84f71fcd1a4e37385f88ce70e0c27a90d283df479c02881ee8ca328a4570865115c62a8432fc32901ef0dd407b87cb0fba3d6a328c65114522b8495c866306662b7c55092bb0f963ffc18281f521da2b620fac4e903e919465378ae1145219145509153132d190628285fa8c7b196c23082d88c7708c432881d922cd18de2e190668c6b18dc24144018fbe45121fdc40107f60bfa317c91304f509ae1358e4c8c4f08c483c46138ce6197a307c1cf20c22c8a2ecc5c10b762b922d7c14d0995169e18486808b4b17543a3459d8eea195c8f7455f8baa157a2cad37d1fd915d628b85d90da5157e11891350c4e100a293c20d0e3e0c02291d3410e21147e0a88f8e8007000c472451d80061bda28dc00312451466001890888e3000c948443580064ed2207c0030869098600182608817000c94a40bd800602f2131c00304c5102600187cc853f000c14f40578006015a1f6c00326f10f6e00193b087ab000c80e43b980063e821d4c00324fd03ee00180fa86f7000c8e543778006474a048c00301210d0e00187c28607000c7d642ff800616ba16cc0030c810a462e185c1134109f6118908e84bf174c2eb8b38849b186c9ad4249831a3782111cff70a7d082e2e98ac5042907a634e85748397072c46d8e25032634c20e5c8db1cf1060e18e88dc819336dc064417f8c7e0f6a05dc7f107a9026e04d80ba82930aac9cf40538256014a0a1c5e903d104ce2758fcf2016186c1e58621221e1332097c30908e100061d480008253195412f411b86be2012070c8a705210336204837a813b1bcc207406f8c660d0a02ac5c30d41014e10182fe809308243714043a65e0dca00ac4f5059500360a48602800f1c8c27484ed11a5000e001800702de0152003c1770007000c1b7800d0092027400a8357002a01240bc8053001a000c1b7862f0b2a01bc1e1800701c2010c401406f802a18bc8278053001a0054024817902860f1c1118cab07da)) (q (ReplayFast.packedGroup 6 0x3854794848d1e79005600a86bf0032006c08a806100ce11544b0801b12b214ec00c843d0b6a007c8158935144249a43d8401f803a019403388fd0af5006e35d8015806a029400a801900361124028804b076e411c272868d000a10f432b900920a2105c05584b70cf2155c305851d008e08a400f890311ea23c432887851f721e04840401f8096001405f8051003e019c1c29047076e02ac48693d30be212ec0208689007a250449888e90b7a42641e587790aea029a01ec31d007a236484c90850ef6187c81b87c9116900f6028804b009a190c87593ab114a42143e587d5040e3ffc362803d246a0f7428640418096001405f806300c2013c020804d00ca019c3f7891d1216234c19b93ab0faa081c362850d0312093c85340ab80c601840328067015614243c08fe10d8602bc84c81ab123902be47490eb11b102ae48188f1093a1942052c0150036029423c825c814b005432b8fb6802b005400dd3d30d1a0064030806500ce02942f59047015611544a089511206004c073801b126102ae028804b076e411c0528019087a11240258005009a23a4481891d000e426470b8fff03124092053c1071095006e2bd85590035029682380a5014e194427685c10085029e32b80a527a61a340328067203223fc2f580e7002642aa052c01900a2012c05283b7009a385c0288f2b087a123428487810d8643ac7f080630112247c9e9804b000a0184027806500ce02ac0538911121615c43f640a78a121e047f080a681572454053c18f2469029627480a5123e402427d800720322452052c04d014e384c28180a51b89029e27480a7091a3d049e9868d00a2013c03280670bd613ec003891120323b34073857a814f01440268f270a061ca4052c65702361832044c051009a228a01ac089003200d44908961014a029c27480511e56013470b8cad087a12347a2849d11da107c07340a789d20144795804d1c2e10f449a90eb0faa1b142978901120d029643f801900c2019c09289610c8a029401a8921014e006421e84f525ea23b41b7880d2111029e2b880a4802b005400c40a5806a24844b084e9003210f449a85bb21d61f4c3c780a511da40644ac8a21022902964b081b7124102262978906806b258400c8035089223b427685c109e2010e0258005003210f40268e1703120e3201ac01907ae0184033845512b2258401a8299119900d627985b5253621fc2d788cc8033029400c80890fe200d40bb8088806b012c026813d1191006600c80a500a2012c219803500c60184027804b009a019403385eb09f613f410d815b10521cdc378833d066a011c21f8651110e20bc089824e806b018c030804d00ca019c45f87f10bd613ec27e821b122a23fc41491f1112d006e028804f009a3cbc766848d101d006605280ab006a010c7fd84fb003600640ab804b009a1cda021c04b00a24e2c0578043119a0cbc4154043809601449c580af040100d60559051014e029401a804b00a24e2c1eb8921203223b42f0862d036d00d605580a51e160144781804b000a03040278ec9009a37dc05385f100820074032803523c6010c6ca8033024e04b40dc81ff038a3ac2096c04d1bee012c0028f17031e39042768f8b1e26135c488875b10cd010e05580a51e16014478183a3009600140268df70be2010c0bd8eff08fa11fc46f40438182111c3b086d7031e4acc720816119c900d60288f030746012c00280c1009e3b240268df70082007c0338ba91d6200d40ff80431dfe0e141ef81b906ba04b46ca847d1e1d010e0278ec903fe014478183a300960014060804d1bee0d941018d9502f6010c223417b87ce0fa4789817b19c9080e1d180c106b9029e05580a500960014028804f009a4e2c057884b014e09540ca8dd2814f012c028938b07ae247434480af10960f2480c88e9000a018c030804f009a01940338df71e1631ac764825704a6206c05385c519ca1b4c1f58779031e1342100c329064a21420f6c4eb0a3d06de49a852f0c86421448340ab8096014405285e1067a02aa0d5d0eb121505b6280882282b701440258868814b1aec3f886bf014a14d4044804b009a13cc26b82a9082a0d343c840a5814a1afc0b6815b09ea02220bcd2bb10cd056e0ad85d30a5e05e43ee93bf0d3e19447ef88f082f3001c7f086c326b6005c30e885d2122219a0b6c6bb12b2022445f847509e224520afc8b1111a1f1c41b413d803600643b140a5827a1aec4a8896100a2012c297890310f24efc3f087dd0f323f840af88e909ea02941e9836f12623d7440d415f8a5e240c84c891d02b713c4044413d80a2012c35c842d12c2250481087dd1fc214bc481901911d2426448e83d727150456028804f1292179c8884107a572177c9e9804b00ca0a5c19a90b081db0d647a040e9a0fe1a62073c3cd205614647b140df8caa13a418640258b921ae434683cd0892009420740d78e861f8455940d18eee1f8413684cc80af0b9402b40cb9032222c261409b83d2184a04ccdf5031e3542046c2c71cf9016673e82011c81014e81f87a4809319a481681f11d0617a40f682370732165c158811922b900de05a80a30131002e26286e5091220fc06b827e800b00146a483511a6a00146a4804d1a2a0cec0c58d52800b013c0268d15073a002c01b8005011a33f2002c0370016013c026839d1a7e) (ReplayFast.packedGroup 6 0x4dc7c683f921e6274a0eec105024e414418e92b900a23e4435f85d9029629ec57f89f30556190c9b141378b820f2c0f641059f22014495c9051063a049c10081050c520aac09b81dd06da275a09bc1050c3e3e4402892b920a20c740938201210a1e82082c1270cae1afc828831d257201447c8817103ba176409b89f70c8604144b3413782e208c49c9935f0e82190c09b8a8683bb4ae47c889fb1516044c32b86bf20a20c7411887bb042607743a081cf23de418417f8b228403080453b89ef21922baa100c20113a6189c5384201840227b44f5864305fd08060898231042641e40ee81ff86c22b9a0a5c65709fa401a093c6bf0e7a00ae01584f50401048e75489271de100ae35f829d05360d3c015812704061a02015c079043207fc1aa86bf053a00ac14d834f04061214340814b0ae20e14014812284331afc14e829b069e080c340810b024d01d634588ee801701d40054213865618ea104c42f041102462d58090818f12fc9024001818e0002094c68902510826069826284030a7414d820104071314263801c84031afc14e834f0d02017c13f810b090507fe35f829d03fe006c2bb826483ff1afc7bf402b86121afc32e802a83d30ca4197802483c30b143cd41dd8caa0b420edc3331e95024e35d8092817b108c05e41d3878e08620e8c3c50896007206dc5cb0706487481583cd09ea104c80b80db078a007426393ca838b17c412841c38f8a35ea0dcc3db0b5106de32c86bf0ad619ea0d7c7d30fc209348054009808a082415d874b07b21c1c3768009042506ae6648cbd0312334a0c7c32900a906160c286a0830f0dbc7ae4185a1c642e48db417f887e001a0bdd34f06521fca0bccad3259e13ec560868915a60144564865702f22f2495c833d14d6411c39e8ab71556116484c87750ade28920bcc6b915a5045e02f844f01660774740862e81cf05340cf81850ca6061c6a990e30842023201fc663131d00d627483e0804b279c01289e9006a27940738a670fba1b0c01f40e793ce16d401289e903d200fc3e987cb0f321e3c7a7900b277e408430d89dd09c24c8c25f84610956129c7f5839b0aae15a43d189df23da278408c811709d2276c292829f09ea46d4643403f938a294c4b24035804a039c01a833913ce4b844f086430612197435f802513d200ac900873d09c212b44ed403581ce178435f80dd13ce00944f48f17010627448a287dd0d8600d44f083372772276c13489de806b1afc2e3803f04ba15c49dd8381252e146c0d780350fb64282073c02513d20c740f480838612197435f80dd1efe1b8c9008c9b0509009686f86bb0106276c32b85eb0d6200944f2801322ca277c4ee868d0cfa1b8c4f384e901ce1f2c7ff9235029a13d41a281d081cf45944ef89e70bd61a349dc80e713c1020e01289e522ca277c4ee85b709ce42643bc87d513ce2714322869a804b277401289db22ca277c02889e10106279a06ac32914cd02f606a80bc82c337bc8418e1082bf08b4368415b8c8a0ffa09ec3751f4904b60618e65018a3342048c5a30b3603540484127853a017a024c14108110016002804880170014005402b800a00aa092c00503b5046e00283f6822b00144924107800a15b2066c00511d503060028572817f001446840af800a1592055c0050525029e002817e8113001444c407d800a2092033c005079d0196002864880c700140664061800a089202fc005096901460028530809f0014158404d800a1372025c0050b2101060028586806b00142ad402d800a12ca00fc00500590076002807c803700141da40198796194200ac8111cf9001e2e982d2800b0014025804d0a5e007400a869d09fe006c194806500c6019c030882911c607841a28349009e11d40a889031a3a12a47168dab1c6238dc1568550800b005400e8019008210f4031806100960194033891d122240843ee87e30d861b140bc89150d7e406400288d3000e0cdc286890b030a4b8447c815e8037007429780150d3a006403084ff003e00d445888c700be220c27480a70036197418484f5038500d629788ac803f14bc4568015065a193c297801d0d3a13fc00c8041087a012c02681131a22007c48889410daa442c27486c52101007e00e88b1002a0cb47f687dd1fc21f7c3b3804d0a5e007434e84ff00a2044c7038389009e37440ec81d30096344400c806300c2019403390f5213212ec1a58cc7118e20a445484e9080a205200ec0af015613c401a80150032010405580af0892010c3f0878f087a007447e80890b6a007c2708a211169007e2da80150032010421e865f003e28844354089917e197c43940438d3a4efc4824035802a006416586bf008613b401a865f10b9010e00a864d003210f40448043096e15f405240af802a00640208941015640843f0878f07ae1a3c21e806100ce4294278929d083e053446380af0d7e11544a880e7126216cc51040af802a013405791250112227495e81130a06384a057c04b000a005419490210fc61b143ee8f650fbe1d9c3268019087a0144027804d096e143c0cf81890bba382440784950a7a18a418d82290b0608b428e835b102d02ae00a852f1206218432f88ac814f01440268f4126ce3cb2052cf790d3d01062f38051009e444201ec1bf111100d646384ed1151007e00a89410cbe21ba00dc051009a)))) (q (q (q (ReplayFast.packedGroup 6 0x406a15ec077057a0b120c4ce511b8e062469b42c58ac20162158c35905610af61ab807725ae034c63686ea856b0cf41a0804683eb1f2c7ff830503e900d67f086c300690ac61aa8046855b148c0f9422384460162154c6450c86287a14ed06720da191450f413f800a2aa409f802f14bd001606f8aad1556286c32285d30b6a04fc52f906707fe3d642a087d30ca2192c18e81e90f1e001209fc0df155a451409f8aa5155649a43ee413f827e2aa42f0802b805623da09fcaab1436191406f8aad0c9e07b409f8aa283db13a41c7413f827e4d54328413f81be2ab42e98aab0b6a056c50d41198586084a06fc0df00322aa206fc6bb09f22a8c55584e91436191400b9047225a194452f857f01bd001600284e081eb0474090813f01ea1d540f3917c804300a4010811905d902e627480b883232b4c1558a9a81331e4436485f5013207b468f81910db107b60ca81931b59026636487910bea02640f6429b818a41a214cc68f08da214a14bcff70a8a138a08dc4c10235098e14c8297053a0a6c4c28f6b04c6260214ec29d0536261214ec4f113020a6414b82638cc213f47fc826285370a649ae8296853326244c3896f0cbe25f214bc98712fe00644c29165130213a414b8987002e25ba14bc98709d21f2c7ff923502a225f2131c963130e098c4be42938bc6017c0558610850b0dec980427f837e191c1f2426f8d222ab2136d1470305093e27f8e94828305041274269a83a170457d84ef00750946128934c84c713a40a888b90f964d6c30e861f2266133a12ec517128d09660df87990e2a451c12c855707fa009212bc64b05723fbc8054255809e0fb2129c2a506520c52128c1bf0b7e191c11682a50e861d043cc87150e4e3d747ca8ad103820b041d6820d078105b62308238810f032c043816d087504f62db813c847306fc3a98727103903ce0aa84d901e608e210cc2191b6a34940ca8e68844b1a24112424fa1c61974205406f80de1532126c3290493054447d404d8c7e0abc07c804c848f0784285423791aa3a520bac6970d32187430f858302ea0c62114cf9100490896155832108b2162c26a84590b19086e206821b0dbe17d4778818b1bd1086e6ea818b1da1086641c81890491084e196832914bd080638a87990a2a08b47ae91471f2a091c2f983e326f507fe38c909883db38fc71d85f51c5d07ae2cf936883a307448004183952207ac0c18a9283d7077400c8a8e83bb077454986bb03ba2a4c0f5833513aa0cf4023828705b507ae0ee806d1525077654882db0ba6063c532418394ca077453981830c8a284a0eec475150e0ca497b8a7d0c9a1a8c3ee8f650d861d9416d4183871642220bcc7051d11052e02f861680b3060c02c413d8796139c21f933301a104de15781ea8253164c41d405d9c2e3a4c0ea818b00ba3c4a093d3ef0a862bf2092c02b27e904160a993b7000503ce15782d881b332ec6618189199903061918594817308b40a88f8d03ea0c643bc861f0faa4452058cf8d0f963ffc0fa408389fe3d1203dce1b01e63d0201dc3d10182131c84f402f8d7e00ba018c3bd110100be01785e301b20cc4970802b06120c1c03280e10c2e169c34193f10c0500be00c802f24020374970802b0be20c2432e82c3117a44c4263867b217a020c64d81250dc6017c08291f901721664300803b019e00c494e84ff03e500c6023816302d6204c0188ef706d60bf429387870ff6366439c8f3300f61e3201dc0e302ce2322017c309036e00bc09392e100320c2432e82c30076211c0588ac913261384325913f0fc21e64a0b914681631efc11887430e8240dc3cc8715206a1f9409480b11fda2cba058c7271fda191c15280b1137616fc0df932d269904a645b893e80772b5c59b89c3064a00e2017c12725c20064184865d0f2a191490088bd098e19ec0418c9b0aae0c7408285c9005e04a401d87bf054a13b418289a10c322bca094cacb132a2ab4276826e805f176c01787af21b9049e18481b7024e4b8400c8129004a27fc42288491406282c4b585d70c96211c7df8fca8253049c01292e1003204a432f8a008253049c01280190cba197c4b68083063a00e2093c02525c200644e689cf027a2722082c6bf00562004363801c80a304c411e80088033195c35f900709f6049c00c8137020a2a8c0288abb2572298c2f881791f22009404981dd09da1e5a082c5f1003205e435f92b900a204a40828a650296190c8428a60820b17c400c81790d7e04a409b8f91004a041463f87d3206a024c0eec5570ad64f0a094c019024e4ae42bf812700321afc09b898b0be205e40288aa50c86145495c8a5f1f22009450d81dd0d0212dc25f812883bb155c2b5914709c21e2c3ab871a825304a4328413786764142082c051143e052c32290851561006609b81050032049c828831d25723e4435f814b0822159c9c987410e5a0774276865083bb13b4538821303fe43fa09bc10509d20062082c10500323fa409392b900a23e4435f814b08223d443a087450ef204dc2738650826f135422c83cb15e229dc2b786cc820b4ae47c886bf13f62a2c3dd87410e5a052c58282130c1e43fa00cc6570d7e401c0828137003213f45824019826e041409386bf02a207747a887450ef213440a5801883bb1afc7c8814b13e904de0939051063a4ae47c881dd02a2) (ReplayFast.packedGroup 6 0x3c2348f69018e053459c8ad306523fb43ee8f6504a62962007c00f153602141728b3e810b2c4c0428a0714b22b4c3b8864d054a4e740a682490a6e2c9a042cb1314b23e4459f864d15a60ca44df8d27269d003e0078b3f0d760b0c0078085167d003e1968b130d3a044c32a894b129e2964151808d1672097c7f687df0fba1cb43b38f65059e406c17c82f703ae003c2318ad305c20bf40a684b7029247842c784970466068c22d845d07123ef2046cb1314b20cb434e86550122281c89f808d0fba11647b28b2705c22b4c0a6827c81232c4c52c85e901224c243a48557166610043a99147137d024652c82a3065a073c80d872d08010236151868702261954161913f0fbe1cb43b3856f0a72126459983871671003e5898b27001e2b4a042cb1321fa195c569850b064206447e88b2702a20b1419a9029140d01fe0b4886280ef428c0ab405f864e4dd418d405d8c9a2a0a02bc05721710166637908b0cf500a60008362802b04d409c8e8c800f1e5434d4005966e270c0df8a5c8003001403f805f06ae0d3c19e83550506049400a8ad715aa265451385b525761f4c3e887990e2a1e3c39380070aaa00a48218acb1f2a06fc8a381c11eba1624117823f1caa04d400085fa80532b5c56a85b505061b6c2708f7f0ba21ed411185fb0412172c137400780fe001400a8ad7144e0d5419e834f024a2b5495d87d30e2a0d5c141808500ee001c05d401586aa0cf41a78125000a01fc1ab8283002a2cfc4af89c314ba16e401482c3010a01dc5058007064a1efc1288b36805308b454f832120663bcc3a1871504820aec6ca90b902c61baa00ac355067a0d3c092800500fe017c1ab8283002a021402e80590a7e099c01481e103ba098c0498a1880b301fc0028355067a0d3c092835700be0054042805d0946024402c84f71fed0166046805881233dfc37a408d8d1e43bc2e6820880bb00547bf84ff0f6a088c1eb820904ce172c02e8ff72539017637581e102d601742768a78810b017c1ab834f067a0d5432e8f7f224a1ed40488285112100561418077057a001c82180b7064a39f4758922904620c9404b87d30f9617547da830520260c5a003c65d0db606d44268f7f123100161aa833d069e0494042807f00be0d5c14180a1000a2b4c4c88a23016a4bb40128295013d00162e98a670fc21e3c00285410c36001a002c993271216e400285fb087a023400a84bf22e102861aa833d069e0494042807f06ae0a0c0f4832d052a027c2e980c51326215c2dc80a109c240843f0878f0d2503167bf80070c9a192c53080a109c1001e2da85d3000e3d6432282a901b622ca04fcad31322288c5348a5301421f2c8ff89b8810b0d5c1a7833d06aa031402f8125010a26fc04f82a512f1027e19480d70f1e0a0c06a85d30a421f740a68f650dd6016418980d30b0617ec2fc843d0aae023447384bf24f2438c8be82670ea902161aa833d069e049419480d706ae31ac73e8ef3018a01fc141822d26e2027c0d18084813f08b419480d70e2a4d3c0bd8f95206e174c3f280e0810b1e3c38a868724de1cd436b8a590ba616e49c48245010a027a070c2ff0db62cca062c0c50652035c3c780f7069e0cf41aa8125067a0d5c1aa8e7d050625dc2e9820b0b6a1902062c32910820b2a05dc995144e2b2c9788024816f273c4b68093140100ee31b90b3211a23cc272803b133902d632780b51322288c2e18a530c8a1f4c7ac87150b12175c7ca89b90db62b1a05ad3710a9225da050c65d07fa1e7c7108106812f41b495d8a508127190c0df815e812314fc941805880ff0cf4036405f86ae0cf41aa826b046e06ec85293c880530ba41234027958613a456b402380fe0d640bb815d05d632cc03f8147098a05740bb816f06a2069c1ac82d306d60bac0b9801d03fa0cfc1aa8141014204bc011805f004e3bbc6c88ed919c63c543038f01018a224a013c09b0bc623e407083590051008e0a384c506b2069c19f8141025e01fc0ae817702de0d44169836b05d6008c00e835524f6009c10f80298562367c77e81ad0ff9009e473867b0c6203f40e4802703664b5403380b50121009e1fd85ef0051008e0bb81a7028e131400e8027004605bc0a1836b012610ca011c023028e069c1a8809703a60d641f781fa812f009c03f8093067e0d4404b8351028245a431c917c812f0ba404b402780fe05bc2628147034e0074049833f01ea009c90c925f030204bc014c09b1e2d009e19f84c5034e051c00e802302de024c1aa814306d602ec2f78431084e00a423385ad090e09e47e488aa8047069c0a384c5003a0cfc1aa8023004e02dc0f182352605009e0d38147098a007419f8355112a0d44013811d11c201fc049809782ba026c471409380fe0574175407f80fe1a3419f81a702de0d440a3801d222e1aec32b8093036a1bd41dc809702ba077a03fc3bf067e05bc1ac817700fd077e1a1829909e240448fb81de85ff26e47f68b3e83f707ec32c867a811721d4210808a85fb13c4241816324e50bb60d281a700390b9635d912c85c741b416d42e189e2137a16fc4ed0d990b760598202814b174c8f6843f0aae199c05242d38cb2041c33d42d18916044c24942cb8fba2acc8178f5a858f18943108f54858b1d1437e87790e821d9c87a92350a063db2029c0530f91066e19581130336)) (q (ReplayFast.packedGroup 6 0x10fc5459373160a1a3432b86a101ce38343548e0e80a7437c02a806115062adc155808d063e014a046c6bb21be01844fa8ab700aa0cd481e81d9161d018635d80550b6e023453590990eee1dec81b90fd0abe0182046c05521be0f2c00980b10452426419587750e5a195c51282a3011902c61908655022608942ce84d480c30cd44eb40538462014a02ac05500c22bf4172806114ee02c432880b915d60154030916515f902e602a806115fa04fc19081db04623e444f740b180aa018457e86bb00aa01848238afc80c304fc02a80f700c202c451a92bb0f960c1408c89a08163015457681270161018602a813f01722bb40178061146a075c0ab89f10522485a0abc055146a19140178a7903662bcc4d09361220a13943a08463047104662a38e848173015409f80b9134103de09f80f703ba006207bd165027e1aec8968a71145619148a9899881cf0c840898dec80cb034c0154055827e0ca4032813f01ee039c51785d700aa25c2073c0e70ca2019409f80f700ca129c16f81111455039e032813f01ee193435187dd108225c2032c06503c600ba032c0e700c903c633c83470cfd039e53b81191466193c7e687dd1eca078409f40659466039c57580df027e0794328826502ae155c0328af101e2267a073c1e30002037c5198169018b031407381b682d32bc406f800114ee05a403780e115ea175c0f5416995e2037c0b4855700ca267c078813e82d3000406f816914ee267c053809f003618c40fa41f7a692008a0fac0df0002428c09f809501822bd20f5c06f0aae3e143f08799228e267a0f2c24d027d078e51985d3027e05ec4cf41e1a3d2267a030c13f04261aba005cf7f0016008c030848283bf219442d8877026621f208bc263065a270a04ac0e1012a057a05dc117017602aa058c151016107760a884e90161076e0a882c5029107662e8851702a216dc1e5843f051a1ddc3ae878f08064dec9d193890bee08c4119855d0e39075e09f82a50e1d070e15481ec81b31f1442f405181b2070c0288188826b19ac16c413189fe04ae09583688197032c03585f500b1005600a84191cd904ae21c882080af29542ac8a4e802b04d40958015026230046e080571af9035e214806e817b035c05e4045808a227a046c08d229502c60588214831b06240c6818b1a0103be077824283a7270c1438a0a812b106c037404184da098a00ec04125fe0794059801c809f1ef402780950501074623182fc80c7018c0fc41bb8be209ba007c293001d06de5b2800e824b0494007414b8296003a017c02f001d006600c800e836b06dc0074117822e003a0d9c8f9001d06b62f887b8805700ac00741458be20512064c0c9001d02be057800e815702ac007419b9002003a0c8c5f10b0906062f893ec82ff17c444241758be23e8a032c065001d05ce355800e82d34db4007415f885a003a0aec5f12799055e9dd800e828f48ec0074139a52e003a097c5f124f50476913800e8097012c00741078d4e003a07ed061001d03d639e800e81bb037400740e78ae2003a070c56b001d037e35f800e81af180400740d58bc6003a069c5e1001d031e2e4800e818b171c00740bb8aee003a05bc5f108a902d6229800e814f113c007409f889a003a049c451001d01e630a800e80df185c007406989d21a9202cc52d0f9d01361a280230cf900fe319806e807716dc0bf400b80f2002a010c669004100d602680a6801304ac004400f806a00ec0078059007e07d456a4059801e02d405d809f0c86145404980b70f9600ec3428059156a1164172850b0f12288a02cd343272e02d402c85e5219a01a205dc093016e1f2c7ff803b001e13ac7c882a720de2ad422b85eb09fa076c0638058816f00ec007906d0d3213ac04f40b58076003c274803b02a2003c050c1f502e9024e00785bb0b82024c06f40598a16009434684e103b2028424581130cae1aec37180591ba5028686f8ab4806b00ec00780b50142288c322920d05861a744c892ed006a1b2c3ee8904816b4bbc01d40a18076142c8a287dd0d86003c7e784752772027a01fc03b001e41b49e2803e813f2b1c06d813e812f09dc0f581f70c79024e06d8ac6807f2bec06d8b34807700ec8b2803e80870b0c08982d11bee3c5c73e8ff701ce390201dc04315aa00ec8a287dd0d86003c5118a531321010e01d82c310b200fc02182e1029a43cc01f800f012609a481b87d723b6296a049c03b0586216401f8043001e0b840a6873e807f00fc0218b0300760b0c3e887cb0e5a3d3c18286f9228a2ca434686570d4201b47c886bb157e0cf44fc9005055643fc3d480470a721ab40cd81cf0ff245ac5904043a6aa010c01d82c3007e1f2c18293970fb1010e9aa8abf26aa024a01dc03b26aa010a049cb29001e197c522403b8076010e5448a45001e0b94594865f157d00fe007906d211a2c6c06d8ae88077142c01f80430076003c3c9809315aa282413492168127003c32f802525da2642021c03b001e296c4e585db1446063c4bb403b801e00ec52d82e10a52288a01dc00f00762c5432f8ab48077003c32282e1029a055401d8ad5100e270201dc00f0c8a00ec3e58f4f00863a0c1cb825481230f347b1902b043e13d408581d0811b0bd433e4085897e19ca007c00f010a437c59f408595a602149778b26810b003c27b9165167e) (ReplayFast.packedGroup 6 0x4c2077c01302b903a600981ba81cf004c170400580260012013c013004d020e009808281b3004c09340118026004206bc0131329033e0098b36819b004c19c40cb8026213a061c013157102fe0098a3e8173004c27f40b78026273a05ac013158502c600988ca815b004c52440ab802627f204dc0131649022e0098a8c8113004c54f408180262c5a03ec01315ad01ee0098b3c80f3004c4e1407780262caa039c01314b901b60098a5680d7004c5134067802625ea02dc01312d9016600989ae80af004c4d3405180262b2a024c0131401011e0098b1e808b004c528400f818e0354055800f016a01e201fcf3502d605dc0bc4035a6aa000e00181d080671b0c42082e280334ea48b0401380260062016c00101e900a627680e8802b1acc74340138d7601b419d8260801b068414d40098026000c27f8009004600341a0812b22f6072a006c00d00064f1c07c8009011e20c4016917b0682008c09a8c671802062c5e1400d80120d0401188430d6a0122004c0090046003400a90e322f60b5c1354015801a0024011833b046d00360048023001a1c4400680230012000c00984c50052000400a81f31dfa0ad41278cb302d6058c0b393c701f6083406184db1b3e19b423786ed00663d2402d8f2c801b0024980846722f6438c0118cb308e209aa004c003002613fa001c68f0046004c23182e102a60034338867706ee00a400080030012014419c40098006118c278801305c2003433b80230ce2058c243802902ce1a3c1bb866d02aa0504262833104aa00d4079837d06f201540bf841f03aa06ac1f582f08007118c278801305c2003433b80230ce2058c243815300521a3c1bb887102aa000c1988255006a42fc1be8367085e01cc0c040038152118c278801305c2003433b80230ce2058c243868f00520c740b3800102a60ddc43888cf0542053419c93b70566092c13a81a90012000c0458421016616c4295820303fa00fc0ce86fb0dfe3d9436187e5062a0a745338ad6807f00fc6c685331b0500fe023835d233e1bb4390828b08861e32004c02302ce058c00084b71b3e01ec6798fc3025a3aec0048efc801b004c17081530d1e118c262800d019a00fc337830900360b64173933f0166014201fc00d019a004c170815502a61a3c0a084c5098e13c4231802300ae0d8c09a90a50bde058c01f836b008a02cc10188a109a5011640984a504ee086402c80d9020a4a040f3883d031a01146d84057801a033400982e102aa054c0a6868f0282118c011833100d60f5c03b841f083610849948701026a058c02b9281213a047c41e870280af008c2788013025210d403e806700aa07542768081213a047c02b82b7015901ae0068331019a004c170815308c61314263868f004601ac1398205011204d494482270406033c3ff4089801a0334347814100260b8401184730fea22bc0b1816708560bec1d880d680d7003419880cd00260b840a984f108c61a3c0288f7d02c60f5c1b592da80a317bc380400d80260b840aa81530d1e0504011800d00a201ac0f783410cd60554278884d00e60d5c0b190bf011204bc065406b88c6004c3478023001a014409a82e102a6050419c809b05ce4a240918357214a058c0358421043602c46c98d850bea363a058c7fb107a160448785f51d5901ae0c48219107a0362028c3ef067200a2006c0130d1e050426284c7004619bc18483530672026c00681650a7d00361a9830f004614fc006854a808b084406c80330002059c86d806b011601440ca8045074e34a2056c5ed0a422c4202fc05f05420a94177897926222732050c45f08b21daa046d203156d018605f8109022901360a884e90141010e0268ad700c202340218b1703a2015459590990eee1dec81b8a5d054a0b0c0ec9135258e08044e1408d80aa013456b806126aa049c32d8b2b0796122c21f895b12be16dc3d281d90eee3ffc59e875d0f1e1dfc8a4839b1fd60fc4284850d0aae15a41b783ab0342068c10b927122c20a3c289810b0212083410381c7053e03bc608406180aa10fc0268ad7096e01840cf808d1656049c28887811fc21e92046c1f700c312fc0268055087e12dc58b80ad00862b5c0308675068202344e140ad80aa2cac09381fe811b297432e868f09e20d0c1708303055e05340aa81631d0a01f43a18201166d0186021804d061200a415a833103a5014e892811a8087013458b8a9f15ae0c841558043096e07440294043809a297458b8a9f02262b5c190865500aa10fc4ad895f0b6e010c397872b0e621e3c7f08f650d8a1da43d291e90a1e125c59581a303420b840a681490f5216249c485f7041e0e9c8574043809a2c5c54f8ad706420aac02180539656049c0b84043809a2c5c54f811315ae0c8487f81cf00aa10fc34782e109e2118c17e8185098a008c029804300f6383c19c833d1386059c15a8191083e02dc0d5823d04f601cc8cd8dca80a7118c17e84c505c2054c3478b17153e044c32a8ad706420aac16782f521fe073c33881350cd617f415993b72346154c59e853914160f54066812903620b72026c2e522ca437c009805315822a2c5829373064201840e28121011a12ec25c86571f2201b435d804d055a108420d8657122e246c7c8806d067a1aec07889fb008e34540d680ad05120a1c14d8608811b004c0b0406180aa))) (q (q (ReplayFast.packedGroup 6 0x1a040118363063a47a403e40098006001c04480730c8e0a8c03c85bf0a2a1a2422c87890f161c947ae836f01be0b047c080ff0cb2072403d84f504ba0152003c02f000700340018007006a01da003c003001a01cc03c8003001a01f4003800d0006002c04084590c8e145415280130ea61c9c03a9147038202242ab82f500120afa009c22d054a44aa005c00700060034005807d00e60a9427a84bf08c245b403c90d301fe0dbc13f400b8006003402140078006003402180db019d000e0068015000e16d400180f8800f001c00b92eb0015001e009800d002a006427480070f963ffc3e98fb5002e175400180fb00ce01147ec822b0aae15640368659250e179c8a481cf0f5a02fc12d81932469006632186450089005e006800300b60054024921f016e032c00984e9000e088401240158026077400680130006035c01284e90b4a036c07440138006003401a80ab016a0874056400b8006003402d821d01ad000e005800d002e000c00a8055087e16d4006800b01b21a643e5838d034606843ea86c50a123ffc3e887270fa61d74302848b002602c403580b50c8a42449d48629014200640de82c08027005402a843f0b6a003400580d90d321f2c182838d24ee004a00ac00b001a005400bc0d7009a016200ac003001612fc00685b5002a009c03586990fa61e6400b80510572118427a8483009e138200bc08500050056001800b0cb600342da822d009a02b432292bb0996454c3e9814d01161e641848331004204dc7fe809b0572011c990881f00c6007a009c04d0159002e9aa8003802a002c21f80550026002400184f50172020c1ac84368027002c00a800909ca140400180b901da10da005c0150012002c00b84e5002610da00bc00b002a002400180b906160d0401f4015801a16d421e800b002e015427686990f963ffc7a78305003a0a9c1c6800301de0054056401d8d321f2c1828057018602fc93b838c8017069c0b7835906a205dc00540178012005c00180b909ea20cc1a080f31086023c4188060802f000c09d8009017213d4419834106a6122424191b70c6a1a841c191dd081600dc0ba4015a4ee0162009c0030171003600a803b001a174c0098a670fba1b0c00b92bb031e25ca00bc01314ce1f74361800d002a00ec95d8a1c80270054009803b0b6a00342e98329155e056c50e40158006004e01d865b00260c7400a91fb0fc21e3c00b805509da10fc8f6855701e212dc35e4017a5ee004c18e801523f61f843c787990586196c00684bf08c203c42ab91ed00aa13d48b6867321a60dbc23084bf0cb642e428985a907362c644d58f5d14850056009831d0cb6003453387e10f321e3c9aa84bf01e2155c8f680550ce600540208a10802b0d04892401389164d5400a801d00aa10fc01d84ed0b6a174c0f48f6f035e1af41ad8a670342068c3ae878f076612f43ee83f327121db4361820f1f5e005c009401d802a12fc339803b03d2299c2a087dd00660aa200ac65b0bde000400a84bf08c213d48b6848102160dfc02e801d00c2028c3a781f880bb12fc230804f0bde196c85c84af0a26106c21580872696056404c404f9ffa42e43d14015800200ec02a84ed087e06bc3c791ed0aae452432d848b097e118413288bb1f660c44187835f012e02cc00d839f072611ac2588421212e42dc1ed90b901ca00543b58b9c8077013c01d848b000500ee01d804f801a174c07b89ac80774d542e98a3d134a05ec55b400d809e00ec00685d300ba017c02a83cb0c56034455b878f23da155c8a484e10c96029202fc05f009e00ec006865d0612036c25f8105144a19fc4c98ac90ea6155c12b87b308ca13847fe802480bf013c01d800d0cba0c24004808d0f32036c512867f13264ef4564405d809e00ec00684e700aa036c51289931592095c270805d04b2023202ec03b009e289427380551326036c564825709c200340828ffd0f16211c360403b822200ec27380548077003401d85571f6612fc004403b8652299c3ee8f650fc23ed408886d50dfa0544006865d0612013c26483cd01b609c41ad843d0a0a065c0cc810d0152017c8fa92db066202e424d8144801b0174027885714ce1f747b287e10f1e1e6436a875f0ef2174c34380690c9e027446288c10122041402a85b7079610fc09e854f051a47b401d83f51ede1af41d582c7029e083c11d800c820b289425f867309ea2b248698187132502465128461097e1394273810f21a6015485c809106de1e8c564887b09c10276027885714ce1f747b2806900ba118425f87e10f321b543bc81110f4a1994272805512f2043c869867321720dbc16d87a310f626ea034c77314d50176027805d013a013c0348a6a813b174c8564069809e215c53387df0d0e2adc5128459105a15bc02a80db1591013e027832f049601a2027c04f0c960272027c04f020a193c04ed2ef026601540f680db0551013e09980550612197497784e1004a0cc401bc1f11d0617a47fe8397013a013c01b4105826601542e98263031e138450690e509ea191452981c3030648343e8862302da298202ec64f00b901a62748f8b00d201543ee80db0d864d6c875921f05521d6416d408d8ba61f8404684e9035d03ee0338287016d03e60248045268e014207bca4702f62b02030c4f500c1004e00981de81eb004c08b40f38026) (ReplayFast.packedGroup 4 0x1419190a50a6e02540a68a550f820522004c003005e0014000800910ae002c44d8a6b269e40dc12887e503063fb40a38a968017000c002802f10ae0004327800b0e821f7c8f4913f1fda009427081b30286129c1ca809501c2057c56481cd05da0a5c037841d0079002e0018005005e215c000800b0fba3d948f480c500061d9c39687530546001401788571592451c2ab800f04ca2adc80d81cf001a03f4270400d8aae0bd434084b7000a193c164853d092e0032007c2a3229600361328ab68017000c396872705460014327802f10ae3e147f685cf0056002c16681cf01fa0704597400b800600147c285cf005600bc42b8fed0c9e1c9c3a982a30d0e0bd417c82f70016191c0df8391228e3d7416083ad01d6158c3be81008017000c0da8b2e8013000c0178001001226ec00180952149002613180f5000a3fb43ee8f6513260024073814d04a500260028fed0fbe1cb415186dc800b000c0328004800f000c06a80c7001e024c08e40058006001404080df2202000c06f80050102033c1328007011201cc15180790aae0bca002c0cf000a002403b807300f20034005868b00f90036323800701120a8c22b84f1047201f43a091048017000c06f8001000e022432a848b0c8e0a8c28a87ab20ba1e243cc87410e4a451c0e0855705ea)) (q (ReplayFast.packedGroup 3 0x69c788814b077a012a005c0030012004427a802f01ba0004005807107b600340b9830b01721284215810301c601fc464400d8006029a005c00900a602e4185800301ba0004069809f027205f400d8485024a1a0405e80c88013000c00488330af202e405380528013000c00081a5034e052c0578031009500160018009005e037400288570daa1de400580550a9e20b43d28457156e196c25f81071efe099427083110aae06e2004c003005e00240028a4715160cb4560800d03662c744d6803901821964591400d800627ec002802f1516193c16a8ac08017000c016400980060004004802f142e28944bc822d0006) (ReplayFast.packedGroup 2 0x6037c0028003000200340378009097e008c0cd800b06c500160018001001a01bc21e8009005e131c25b8005019a06cc003879500520152006c003001200bc25f8023098e19dc09280cd01aa02ea005c0a7003500260e8800300020024008800b034a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27626 : (runProg 6 (evenMask 217) (s27626,get4 s27626 0) p27626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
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
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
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
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27626 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4154 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z5302,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,(R Z6340 u47 47),Z1962,Z1962⟩,⟨Z2897,(R Z7271 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z176 1),(R Z4314 u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5477,Z1181,Z1181⟩,⟨(R (R u106 Z2183 106) u122 122),Z6630,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7462,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4614 u126 126),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5791,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u48 Z2465 48),Z6903,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,(R Z7779 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z700 78),(R Z5094 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u106 Z1752 106),Z6094,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2724 53),(R Z7092 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4188 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R Z5335 u90 90) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),Z6394,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2921 57),Z7299,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4366,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R Z5523 u93 93),Z1235,Z1235⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4648,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u15 Z1565 15),Z5828,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2560,(R Z6931 u64 64),Z2560,Z2560⟩,⟨Z3548,(R (R Z7816 u47 47) u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5137 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u4 Z1822 4),Z6154,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7172 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3801⟩⟩,⟨⟨⟨Z88,Z4239,Z88,Z88⟩,⟨(R Z1098 u30 30),(R Z5391 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2045 48),Z6470,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7369 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4413 u93 93) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R (R Z5564 u93 93) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2276 124),(R Z6747 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,(R Z7577 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),(R Z4704 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1636 94) 96),Z5954,(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨Z2635,Z6973,Z2635,Z2635⟩,⟨Z3593,(R (R Z7847 u47 47) u64 64),Z3593,Z3593⟩⟩,⟨⟨Z885,(R Z5189 u86 86),Z885,Z885⟩,⟨(R u68 Z1860 68),(R Z6222 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z7199 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4280 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1157,(R Z5422 u93 93),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6574,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3037 121),Z7428,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4498,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1381,(R Z5678 u126 126),Z1381,Z1381⟩,⟨Z2346,(R Z6838 u64 64),Z2346,Z2346⟩,⟨Z3384,(R Z7672 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),(R Z4732 u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1652 96),Z6022,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2679,(R Z7033 u64 64),Z2679,Z2679⟩,Z3690⟩,⟨⟨Z942,(R Z5229 u93 93),Z942,Z942⟩,⟨Z1929,(R Z6282 u47 47),Z1929,Z1929⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7239,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4168 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5309,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨Z2903,(R Z7277 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z186 1),Z4334,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1189,Z5484,Z1189,Z1189⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6642 u47 47),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7476 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4626,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5802,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6910,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3498,(R Z7784 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z710 15),(R Z5101 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R Z6100 u64 64),Z1773,Z1773⟩,⟨(R u53 Z2729 53),Z7122,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4198 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5354 u90 90),Z1023,Z1023⟩,⟨(R u103 Z2018 103),Z6406,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2928 57),Z7314,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z281,(R Z4376 u93 93),Z281,Z281⟩,⟨(R u57 Z1245 57),(R Z5528 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2235,Z6694,Z2235,Z2235⟩,⟨Z3247,Z7513,Z3247,Z3247⟩⟩,⟨⟨(R u4 Z551 4),Z4678,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1569 15),Z5834,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2585,Z6939,Z2585,Z2585⟩,⟨Z3568,(R Z7827 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z5166 u86 86),Z811,Z811⟩,⟨(R u4 Z1831 4),(R Z6168 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z7182,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4247 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u30 30),(R Z5396 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u103 Z2059 103),Z6486,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2999,(R Z7392 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4418 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R (R Z5575 u93 93) u126 126),Z1349,Z1349⟩,⟨Z2295,(R Z6763 u64 64),Z2295,Z2295⟩,⟨Z3351,(R Z7604 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1640 96),Z5970,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2658,(R Z6991 u64 64),Z2658,Z2658⟩,⟨Z3613,(R (R Z7852 u47 47) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z914 u90 90),(R Z5202 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1871,(R Z6232 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2782 117),(R Z7212 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4290 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R Z5427 u93 93),Z1163,Z1163⟩,⟨(R u121 Z2121 121),Z6594,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3041 121),Z7435,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4508 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5683,Z1388,Z1388⟩,⟨(R u48 Z2351 48),(R Z6862 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3413,(R (R Z7686 u47 47) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z687 78),(R Z5067 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z6034,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),Z7038,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3722⟩,⟨⟨Z950,(R Z5234 u93 93),Z950,Z950⟩,⟨Z1937,(R Z6292 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2845 117),Z7246,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z5319 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,Z6360,Z1974,Z1974⟩,⟨Z2907,(R Z7284 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z213 65),Z4350,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R Z5497 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨Z3175,(R Z7483 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z506 15),Z4632,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5810,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6914 u47 47),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3527,(R Z7791 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5111 u86 86) u93 93),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1790 u39 39),Z6118,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2736 53),(R Z7142 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4218,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5359 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2024 103),Z6426,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2937 121),(R Z7340 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z310,(R Z4392 u93 93),Z310,Z310⟩,⟨(R u121 Z1277 121),(R Z5553 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R (R Z6706 u47 47) u64 64),Z2239,Z2239⟩,⟨Z3259,(R Z7538 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z560 4),(R Z4688 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1584 96),Z5856,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2607 u122 122),(R Z6943 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3578,(R Z7834 u47 47),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z845 65),(R Z5178 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z6182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7188,Z2753,Z2753⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4252,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z5407 u90 90),Z1137,Z1137⟩,⟨Z2068,Z6502,Z2068,Z2068⟩,⟨(R u57 Z3013 57),Z7402,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4482,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1367,(R Z5580 u93 93),Z1367,Z1367⟩,⟨(R Z2319 u47 47),(R Z6790 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z615 15),(R Z4716 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5986,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2662,Z7007,Z2662,Z2662⟩,Z3639⟩,⟨⟨Z924,(R Z5208 u93 93),Z924,Z924⟩,⟨(R u117 Z1905 117),Z6246,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),(R Z7224 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4298 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1169,Z5446,Z1169,Z1169⟩,⟨(R u106 Z2164 106),Z6602,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3095 124),(R Z7443 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4592,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5696 u126 126),Z1392,Z1392⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6880 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3420,Z7703,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5076 u86 86) u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1724,Z6054,Z1724,Z1724⟩,⟨(R u124 Z2703 124),(R Z7052 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3733⟩,⟨⟨Z961,Z5257,Z961,Z961⟩,⟨Z1945,Z6306,Z1945,Z1945⟩,⟨Z2859,Z7261,Z2859,Z2859⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4182 u86 86) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z5326 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2007 103),Z6378,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2911,(R Z7290 u47 47),Z2911,Z2911⟩⟩,⟨⟨Z225,(R Z4362 u126 126),Z225,Z225⟩,⟨Z1218,Z5502,Z1218,Z1218⟩,⟨(R Z2215 u47 47),(R Z6670 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7499,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z535,(R Z4642 u126 126),Z535,Z535⟩,⟨(R Z1472 u30 30),Z5823,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6924,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3538,(R Z7796 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z5130 u86 86),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z7157 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4230,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5384 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2028 103),(R Z6448 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2941 121),(R Z7352 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z334,(R Z4404 u93 93),Z334,Z334⟩,⟨Z1296,(R Z5558 u93 93),Z1296,Z1296⟩,⟨(R u48 Z2247 48),Z6719,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 Z3295 124),(R Z7563 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4694,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5864 u126 126),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R Z2611 u122 122),(R Z6956 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3585,(R (R Z7841 u47 47) u64 64),Z3585,Z3585⟩⟩,⟨⟨Z859,(R Z5183 u86 86),Z859,Z859⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z7195,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4266 u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1151,(R (R Z5413 u90 90) u126 126),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7422 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4492,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1374,Z5672,Z1374,Z1374⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3375,(R Z7657 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z679 78),Z4720,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z6006,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2667,Z7023,Z2667,Z2667⟩,Z3649⟩,⟨⟨Z935,Z5221,Z935,Z935⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6266,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2819 53),Z7232,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4308 u90 90) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1177,Z5453,Z1177,Z1177⟩,⟨(R u106 Z2173 106),(R Z6618 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7458 u47 47),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4604,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R Z5703 u126 126),Z1397,Z1397⟩,⟨Z2439,Z6886,Z2439,Z2439⟩,⟨Z3460,(R Z7727 u47 47),Z3460,Z3460⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u106 Z1743 106),Z6078,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2710 124),Z7071,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3739⟩,⟨⟨Z968,Z5288,Z968,Z968⟩,⟨Z1950,Z6326,Z1950,Z1950⟩,⟨(R Z2881 u64 64),Z7265,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4130 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4158 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5305 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z6342,Z1963,Z1963⟩,⟨Z2898,Z7272,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z180 1),(R Z4316 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R Z5479 u126 126),Z1182,Z1182⟩,⟨(R (R u106 Z2185 106) u122 122),Z6634,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3105,Z7468,Z3105,Z3105⟩⟩,⟨⟨(R Z464 u42 42),(R Z4616 u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5792,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u48 Z2467 48),Z6905,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R Z7781 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z706 15),(R Z5096 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 Z1755 106),(R Z6097 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2725 53),(R Z7106 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4190 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5336 u90 90) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),(R Z6398 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2922 57),Z7301,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4367,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R Z5524 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z6686 u64 64),Z2228,Z2228⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7509 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4673,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1566,(R Z5830 u126 126),Z1566,Z1566⟩,⟨Z2576,Z6934,Z2576,Z2576⟩,⟨Z3550,Z7819,Z3550,Z3550⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5159 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u4 Z1825 4),(R Z6158 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7176,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4240,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R Z5392 u90 90),Z1099,Z1099⟩,⟨(R u48 Z2047 48),Z6474,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2951 57),Z7383,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4414 u93 93) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1341,(R Z5565 u93 93),Z1341,Z1341⟩,⟨(R u124 Z2278 124),Z6755,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3331,Z7582,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),Z4705,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),Z5958,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2636,Z6978,Z2636,Z2636⟩,⟨Z3594,(R Z7848 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z887,(R (R Z5192 u86 86) u126 126),Z887,Z887⟩,⟨(R u68 Z1862 68),(R Z6224 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z7200,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4282 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R Z5423 u93 93),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6578,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3038 121),Z7430,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z384,Z4499,Z384,Z384⟩,⟨Z1384,Z5679,Z1384,Z1384⟩,⟨Z2347,(R Z6853 u47 47),Z2347,Z2347⟩,⟨Z3385,(R Z7677 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5058 u86 86),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u96 Z1657 96),(R Z6026 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2691 u60 60),(R (R Z7035 u47 47) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3691⟩,⟨⟨Z944,(R Z5230 u93 93),Z944,Z944⟩,⟨Z1931,(R Z6284 u47 47),Z1931,Z1931⟩,⟨(R u117 Z2836 117),Z7242,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4169 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z5312 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z6351,Z1971,Z1971⟩,⟨Z2904,Z7279,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z202 65),Z4338,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R Z5486 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7478 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4628,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u124 Z1429 124),(R Z5805 u126 126),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6911,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3501,(R Z7786 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5103 u86 86) u93 93),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1779,Z6102,Z1779,Z1779⟩,⟨(R u53 Z2731 53),Z7123,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4200 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z5355 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2021 103),Z6414,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2929 57),(R Z7319 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4386 u93 93),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1248 57),(R (R Z5530 u93 93) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z6698 u64 64),Z2236,Z2236⟩,⟨Z3256,Z7520,Z3256,Z3256⟩⟩,⟨⟨(R u4 Z554 4),Z4679,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1570 15),(R Z5837 u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2598,Z6940,Z2598,Z2598⟩,⟨Z3574,(R Z7829 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z5167 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6170,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7185 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4248 u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z5403 u90 90),Z1129,Z1129⟩,⟨(R u103 Z2060 103),(R Z6490 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z3010 57),(R Z7394 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4419 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,(R Z5576 u93 93),Z1358,Z1358⟩,⟨Z2302,Z6781,Z2302,Z2302⟩,⟨Z3352,Z7619,Z3352,Z3352⟩⟩,⟨⟨Z595,(R Z4713 u126 126),Z595,Z595⟩,⟨(R u96 Z1641 96),Z5974,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3620⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5204 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u53 Z1879 53),Z6234,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7214 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4292 u90 90),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1164,(R (R Z5429 u93 93) u126 126),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R Z6597 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3084 124),Z7438,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z396 1),Z4510,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5685 u126 126),Z1389,Z1389⟩,⟨Z2356,(R Z6868 u64 64),Z2356,Z2356⟩,⟨Z3415,(R Z7687 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z5071 u86 86) u126 126),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u65 Z1700 65),Z6042,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2697 124),Z7042,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3726⟩,⟨⟨Z954,Z5250,Z954,Z954⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7247 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4174 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5321 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨Z2908,(R Z7286 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),Z4354,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1215,Z5498,Z1215,Z1215⟩,⟨(R Z2210 u47 47),Z6658,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3179 u64 64),(R Z7485 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4634,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1469 u30 30),(R Z5812 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6915,Z2507,Z2507⟩,⟨Z3530,(R Z7793 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5113 u86 86) u93 93) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1796 103),Z6122,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2737 117),Z7143,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4220,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5361 u90 90) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),Z6430,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2938 121),(R Z7342 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4398 u93 93),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5554 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2240,(R (R Z6708 u47 47) u64 64),Z2240,Z2240⟩,⟨Z3260,(R Z7545 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z561 4),Z4690,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1586 96),(R Z5858 u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2608 u122 122),Z6944,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3581,(R Z7836 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z849 65),(R Z5179 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z6190,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7190,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4254 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1141,(R Z5408 u90 90),Z1141,Z1141⟩,⟨Z2072,Z6510,Z2072,Z2072⟩,⟨(R u57 Z3014 57),(R Z7408 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4484,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1368,(R (R Z5582 u93 93) u126 126),Z1368,Z1368⟩,⟨Z2320,(R Z6792 u64 64),Z2320,Z2320⟩,⟨Z3359,Z7641,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z632 78),Z4717,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5994,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2663,(R Z7008 u64 64),Z2663,Z2663⟩,Z3641⟩,⟨⟨Z926,Z5210,Z926,Z926⟩,⟨(R u117 Z1907 117),Z6250,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R Z7226 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4300 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1172,Z5448,Z1172,Z1172⟩,⟨(R u106 Z2166 106),Z6606,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3096 124),Z7455,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4598,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5697,Z1393,Z1393⟩,⟨(R u78 Z2383 78),(R (R Z6882 u47 47) u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3422,(R Z7704 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z5080 u86 86) u90 90),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R Z1734 u42 42),Z6058,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2706 124),Z7053,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3735⟩,⟨⟨Z964,Z5277,Z964,Z964⟩,⟨Z1946,Z6314,Z1946,Z1946⟩,⟨Z2866,(R Z7262 u47 47),Z2866,Z2866⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4184 u86 86) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z5328 u90 90) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2008 103),Z6382,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2914 57),(R (R Z7291 u47 47) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,(R Z4363 u126 126),Z228,Z228⟩,⟨(R u96 Z1226 96),(R Z5504 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,(R Z6672 u64 64),Z2220,Z2220⟩,⟨(R Z3183 u30 30),(R Z7500 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4643 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1473,Z5824,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R Z7802 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z5132 u86 86),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u103 Z1808 103),Z6146,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2741 117),(R Z7162 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4232,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z5386 u90 90),Z1079,Z1079⟩,⟨(R u103 Z2029 103),Z6450,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2942 121),Z7364,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4406 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5560 u93 93),Z1302,Z1302⟩,⟨(R u48 Z2249 48),Z6722,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R (R Z7565 u47 47) u64 64),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4701 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5865,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2613,(R Z6958 u64 64),Z2613,Z2613⟩,⟨Z3586,(R Z7842 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z864,(R (R Z5185 u86 86) u126 126),Z864,Z864⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7196,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4267 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1152,(R Z5414 u90 90),Z1152,Z1152⟩,⟨(R u57 Z2097 57),(R Z6530 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7423,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4493,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1375,Z5674,Z1375,Z1375⟩,⟨Z2336,Z6825,Z2336,Z2336⟩,⟨Z3376,(R Z7659 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z680 78),(R Z4729 u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1649 96),Z6010,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2669,(R Z7026 u64 64),Z2669,Z2669⟩,Z3651⟩,⟨⟨Z938,(R Z5223 u93 93),Z938,Z938⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),Z7234,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4310 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1178,Z5473,Z1178,Z1178⟩,⟨(R u106 Z2175 106),Z6622,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7459,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4606,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z5704,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 Z2441 103),Z6892,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3462,(R Z7729 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5087 u86 86) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1744,Z6082,Z1744,Z1744⟩,⟨Z2715,Z7073,Z2715,Z2715⟩,Z3741⟩,⟨⟨Z969,(R Z5290 u126 126),Z969,Z969⟩,⟨Z1951,Z6330,Z1951,Z1951⟩,⟨(R Z2883 u64 64),Z7266,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4134 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4166 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z5306,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z6346 u64 64),Z1965,Z1965⟩,⟨Z2901,Z7274,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z181 1),Z4322,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1185,Z5480,Z1185,Z1185⟩,⟨(R (R u106 Z2186 106) u122 122),Z6638,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7473 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4618,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1425 96),(R Z5794 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2469 48),Z6906,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3493,Z7782,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z707 15),(R Z5098 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1761,(R Z6098 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2726 53),Z7109,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4194,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2014 103),(R Z6400 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2926 57),(R Z7304 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4368,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R Z5526 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z6688 u64 64),Z2230,Z2230⟩,⟨(R (R Z3235 u47 47) u64 64),Z7510,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R u15 Z1567 15),Z5831,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2581,Z6935,Z2581,Z2581⟩,⟨Z3563,(R Z7822 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5163 u86 86) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1827 4),Z6162,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),Z7179,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4245 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5393 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2050 48),Z6478,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2953 57),(R Z7385 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4415 u93 93) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1346,(R Z5572 u93 93),Z1346,Z1346⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6760,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),Z4706,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),Z5962,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2639,(R Z6981 u64 64),Z2639,Z2639⟩,⟨Z3595,(R (R Z7850 u47 47) u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),Z6226,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R Z7201 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4283 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,(R Z5425 u93 93),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6582,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3039 121),(R Z7431 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,Z4500,Z387,Z387⟩,⟨Z1386,Z5681,Z1386,Z1386⟩,⟨Z2348,(R Z6855 u64 64),Z2348,Z2348⟩,⟨Z3388,(R Z7681 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5059 u86 86) u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),(R Z6028 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u60 60),(R Z7036 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3718⟩,⟨⟨Z945,(R Z5231 u93 93),Z945,Z945⟩,⟨Z1933,Z6286,Z1933,Z1933⟩,⟨(R u117 Z2843 117),Z7244,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4170 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z5313 u90 90) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,Z6354,Z1972,Z1972⟩,⟨Z2905,(R Z7280 u47 47),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z206 65),Z4340,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),Z5487,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R Z6650 u64 64),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7480 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4629,Z493,Z493⟩,⟨(R u124 Z1430 124),Z5806,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6912,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3503,Z7787,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5109 u86 86) u93 93),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1787 u39 39),Z6106,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2732 53),(R Z7127 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4206,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5357 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2022 103),Z6418,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2935 121),(R Z7329 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4388 u93 93),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u57 Z1253 57),(R Z5531 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2237,(R Z6700 u64 64),Z2237,Z2237⟩,⟨Z3257,Z7533,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z555 4),Z4680,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1572 15),Z5853,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2599,Z6941,Z2599,Z2599⟩,⟨Z3575,(R (R Z7831 u47 47) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5170 u86 86) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z6174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7186,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z5404 u90 90),Z1134,Z1134⟩,⟨(R u103 Z2062 103),(R Z6492 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z3011 57),(R (R Z7396 u47 47) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4420 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,(R Z5577 u93 93),Z1363,Z1363⟩,⟨(R Z2316 u47 47),Z6784,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3353,(R Z7626 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4714 u126 126),Z599,Z599⟩,⟨(R u96 Z1642 96),Z5978,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2660,Z7005,Z2660,Z2660⟩,Z3633⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z5206 u90 90) u126 126),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6238,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R Z2805 u86 86) u126 126),Z7216,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4294 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,(R Z5430 u93 93),Z1165,Z1165⟩,⟨(R u121 Z2126 121),(R Z6598 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3086 124),(R Z7441 u47 47),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5686,Z1390,Z1390⟩,⟨(R u48 Z2362 48),(R Z6873 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,Z7699,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z689 78),(R Z5072 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨(R u124 Z2700 124),Z7044,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3729⟩,⟨⟨Z956,Z5252,Z956,Z956⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨(R u117 Z2847 117),Z7259,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4175 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z5323 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,Z6370,Z1976,Z1976⟩,⟨Z2909,(R Z7287 u47 47),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z218 65),Z4355,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1216 96),Z5499,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2212 u47 47),(R Z6662 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7487 u47 47) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z517,Z4636,Z517,Z517⟩,⟨(R Z1470 u30 30),Z5813,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z7794 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5114 u86 86) u93 93),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1797 103),Z6126,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2738 117),(R Z7144 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4222,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5362 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2026 103),Z6442,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2939 121),Z7347,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4400 u93 93),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1290,(R Z5555 u93 93),Z1290,Z1290⟩,⟨Z2241,(R Z6710 u64 64),Z2241,Z2241⟩,⟨Z3261,(R Z7551 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z563 4),Z4692,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1588 96),Z5859,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2609,(R Z6945 u64 64),Z2609,Z2609⟩,⟨Z3582,(R Z7837 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5181 u86 86) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),Z6198,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7191,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4256 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R (R Z5410 u90 90) u126 126),Z1146,Z1146⟩,⟨(R Z2082 u112 112),Z6514,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3015 57),(R Z7410 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4490,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1372,(R Z5583 u93 93),Z1372,Z1372⟩,⟨(R Z2321 u47 47),(R Z6803 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3372,(R Z7642 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z634 78),Z4718,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5998,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2665,(R Z7015 u64 64),Z2665,Z2665⟩,Z3644⟩,⟨⟨Z930,Z5216,Z930,Z930⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6258,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2810 53),Z7227,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4306 u90 90) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1175,Z5450,Z1175,Z1175⟩,⟨(R u106 Z2167 106),Z6610,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 Z3097 124),Z7456,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4600,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5700 u126 126),Z1394,Z1394⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6884,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3424,(R Z7709 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5082 u86 86) u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1736 u42 42),Z6070,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2707 124),Z7062,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3737⟩,⟨⟨Z966,(R Z5283 u126 126),Z966,Z966⟩,⟨Z1948,Z6318,Z1948,Z1948⟩,⟨Z2878,Z7263,Z2878,Z2878⟩,(R (R Z4126 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4186 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z5332 u90 90) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),Z6386,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2917 57),(R Z7292 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4364 u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),Z5505,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z6674,Z2221,Z2221⟩,⟨Z3211,Z7501,Z3211,Z3211⟩⟩,⟨⟨(R Z541 u79 79),(R Z4644 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1553,(R Z5826 u126 126),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6929 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,(R Z7807 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5134 u86 86),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R Z7169 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4234,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z5388 u90 90) u126 126),Z1088,Z1088⟩,⟨Z2030,Z6458,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7367 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4407 u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1303,(R Z5561 u93 93),Z1303,Z1303⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6730 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u96 Z3299 96),Z7567,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4702 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5868 u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2623,Z6960,Z2623,Z2623⟩,⟨Z3589,(R Z7843 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z875,(R Z5186 u86 86),Z875,Z875⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7197,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4268 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,(R (R Z5417 u90 90) u126 126),Z1153,Z1153⟩,⟨(R u57 Z2099 57),(R Z6532 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7425,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4494,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1378,Z5675,Z1378,Z1378⟩,⟨Z2342,(R Z6826 u47 47),Z2342,Z2342⟩,⟨Z3378,(R Z7664 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4730 u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u96 Z1650 96),Z6014,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2673,(R Z7030 u64 64),Z2673,Z2673⟩,Z3675⟩,⟨⟨Z940,(R Z5226 u93 93),Z940,Z940⟩,⟨(R u117 Z1917 117),Z6274,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z7235 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4311 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1179,Z5475,Z1179,Z1179⟩,⟨(R u106 Z2177 106),(R Z6626 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7460 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z436,Z4607,Z436,Z436⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z5707 u126 126),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R u103 Z2444 103),(R Z6900 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3465,(R (R Z7731 u47 47) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z5088 u86 86) u93 93),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u106 Z1746 106),Z6086,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2721 53),(R Z7079 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨Z970,Z5291,Z970,Z970⟩,⟨Z1954,Z6334,Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z7268,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4142 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4167 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z5308 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,(R Z6348 u64 64),Z1966,Z1966⟩,⟨Z2902,(R Z7275 u47 47),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z182 1),Z4324,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1186,Z5482,Z1186,Z1186⟩,⟨(R (R u106 Z2187 106) u122 122),Z6640,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7474,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4620,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1426 96),Z5795,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 Z2472 48),Z6909,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3495,Z7783,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5100 u86 86) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1765,(R Z6099 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z7117 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z5339 u90 90) u93 93),Z1018,Z1018⟩,⟨(R u103 Z2016 103),Z6402,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2927 57),(R Z7306 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4374 u93 93),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1244 57),(R Z5527 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2233,(R Z6690 u47 47),Z2233,Z2233⟩,⟨(R Z3237 u47 47),(R Z7511 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z5833 u126 126),Z1568,Z1568⟩,⟨Z2582,Z6938,Z2582,Z2582⟩,⟨Z3566,(R Z7826 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5164 u86 86),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1828 4),(R Z6166 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z7180,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4246 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),(R (R Z5395 u90 90) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u39 39),(R Z6482 u47 47),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2955 57),(R Z7387 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4416 u93 93) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,(R Z5573 u93 93),Z1347,Z1347⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6761 u47 47),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3341,(R Z7587 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z590 68),Z4707,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1639 96),Z5966,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2649,Z6983,Z2649,Z2649⟩,⟨Z3596,(R Z7851 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z913 u86 86),(R Z5196 u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),(R Z6230 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),Z7206,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4284 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5426 u93 93),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6592 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3040 121),(R Z7433 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5682,Z1387,Z1387⟩,⟨(R u48 Z2350 48),(R Z6860 u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,(R Z7684 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z5065 u86 86),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z7037,Z2693,Z2693⟩,Z3719⟩,⟨⟨Z948,(R (R Z5233 u93 93) u126 126),Z948,Z948⟩,⟨Z1935,(R Z6290 u64 64),Z1935,Z1935⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7245 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4171 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z5315 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,Z6358,Z1973,Z1973⟩,⟨Z2906,(R Z7282 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z212 65),Z4346,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),Z5495,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2204,(R Z6652 u64 64),Z2204,Z2204⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7482 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4630,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5809 u126 126),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6913,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3505,(R Z7790 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5110 u86 86) u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z7139,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨Z35,Z4208,Z35,Z35⟩,⟨(R u53 Z1033 53),(R Z5358 u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u103 Z2023 103),Z6422,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2936 121),Z7334,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4390 u93 93),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1276 121),(R Z5551 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R Z6702 u47 47),Z2238,Z2238⟩,⟨Z3258,Z7537,Z3258,Z3258⟩⟩,⟨⟨(R u4 Z557 4),(R Z4686 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1573 15),(R Z5855 u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2602,Z6942,Z2602,Z2602⟩,⟨Z3577,(R Z7832 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z843 65),(R Z5171 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z6178,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z7187 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4251,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5406 u90 90) u126 126),Z1135,Z1135⟩,⟨(R u103 Z2066 103),Z6498,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z3012 57),Z7399,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4478,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,(R (R Z5579 u93 93) u126 126),Z1364,Z1364⟩,⟨(R Z2318 u47 47),Z6787,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3355,(R Z7629 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z614 15),(R Z4715 u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5982,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2661,(R Z7006 u47 47),Z2661,Z2661⟩,Z3635⟩,⟨⟨Z917,(R Z5207 u90 90),Z917,Z917⟩,⟨(R u117 Z1903 117),Z6242,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z7220,Z2806,Z2806⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4296 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1167,Z5445,Z1167,Z1167⟩,⟨(R u106 Z2163 106),(R Z6600 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u124 Z3088 124),Z7442,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z5694,Z1391,Z1391⟩,⟨(R u106 Z2379 106),(R Z6877 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3418,(R Z7702 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z5073 u86 86) u90 90),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R u124 Z2701 124),Z7047,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3732⟩,⟨⟨Z958,(R Z5256 u126 126),Z958,Z958⟩,⟨Z1943,Z6302,Z1943,Z1943⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7260,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4176 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5325 u90 90) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2005 103),Z6374,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2910,(R Z7289 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z219 65),Z4356,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1217 96),(R Z5501 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2214 u47 47),Z6666,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7488 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z529,(R Z4641 u126 126),Z529,Z529⟩,⟨(R Z1471 u30 30),(R Z5816 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6920,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R (R Z7795 u47 47) u64 64),Z3534,Z3534⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5129 u86 86),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u103 Z1803 103),Z6134,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2739 117),(R Z7149 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4224,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5382 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2027 103),(R Z6446 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2940 121),(R Z7350 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4402 u93 93),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1291,(R (R Z5557 u93 93) u126 126),Z1291,Z1291⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨Z3263,(R Z7556 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z564 4),Z4693,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1597,(R Z5862 u126 126),Z1597,Z1597⟩,⟨(R Z2610 u122 122),Z6950,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3583,(R Z7839 u64 64),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z854 65),(R Z5182 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),Z6202,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z7194,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4258 u90 90) u93 93),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1148,(R Z5411 u90 90),Z1148,Z1148⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7412,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z4491,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1373,(R (R Z5586 u93 93) u126 126),Z1373,Z1373⟩,⟨Z2325,(R Z6805 u64 64),Z2325,Z2325⟩,⟨Z3373,Z7656,Z3373,Z3373⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4719,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z6002,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2666,(R Z7021 u64 64),Z2666,Z2666⟩,Z3645⟩,⟨⟨Z932,(R Z5220 u126 126),Z932,Z932⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6262,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2817 53),Z7229,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4307 u90 90) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R Z5452 u126 126),Z1176,Z1176⟩,⟨(R u106 Z2169 106),Z6614,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 Z3098 124),Z7457,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4602,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,Z5701,Z1396,Z1396⟩,⟨(R u103 Z2438 103),Z6885,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3430,(R Z7722 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5084 u86 86) u90 90),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R Z1738 u42 42),Z6074,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2709 124),(R Z7067 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3738⟩,⟨⟨Z967,Z5286,Z967,Z967⟩,⟨Z1949,Z6322,Z1949,Z1949⟩,⟨(R Z2880 u64 64),(R Z7264 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4127 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4187 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z5334 u90 90) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),(R Z6390 u47 47),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2918 57),Z7295,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4365,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1231 u86 86),(R Z5508 u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2222,(R Z6678 u47 47),Z2222,Z2222⟩,⟨(R (R Z3232 u47 47) u64 64),Z7503,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z543,Z4646,Z543,Z543⟩,⟨Z1564,Z5827,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6930,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R Z7814 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z758,(R (R Z5136 u86 86) u126 126),Z758,Z758⟩,⟨Z1818,Z6150,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R (R Z7171 u47 47) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4238,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5389 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2044 48),Z6462,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),Z7368,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4408 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1310 u30 30),(R Z5562 u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6734,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7576,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4703 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5871 u126 126),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2634,(R Z6970 u64 64),Z2634,Z2634⟩,⟨Z3591,(R Z7845 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z882,(R (R Z5188 u86 86) u126 126),Z882,Z882⟩,⟨(R u68 Z1859 68),Z6218,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7198,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4278 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1155,(R Z5419 u93 93),Z1155,Z1155⟩,⟨(R u57 Z2102 57),Z6570,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3036 121),Z7426,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4496,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1379,Z5676,Z1379,Z1379⟩,⟨Z2344,(R Z6828 u64 64),Z2344,Z2344⟩,⟨Z3382,(R Z7666 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z682 78),(R Z4731 u126 126),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1651 96),(R Z6018 u47 47),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2678,(R Z7031 u47 47),Z2678,Z2678⟩,Z3677⟩,⟨⟨Z941,(R Z5227 u93 93),Z941,Z941⟩,⟨Z1924,Z6278,Z1924,Z1924⟩,⟨(R u117 Z2834 117),(R Z7237 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3883⟩⟩,⟨⟨⟨Z175,(R Z4312 u90 90),Z175,Z175⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R u106 Z2180 106),(R Z6628 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7461,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z440,Z4608,Z440,Z440⟩,⟨(R Z1418 u60 60),Z5790,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6901,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3467,(R Z7775 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z5093 u86 86),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u106 Z1749 106),(R Z6090 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2722 53),(R Z7081 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩,⟨⟨(R u4 Z973 4),(R Z5301 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,(R Z6338 u47 47),Z1961,Z1961⟩,⟨Z2891,(R Z7269 u47 47),Z2891,Z2891⟩,(R Z4143 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27626 ok27626)
