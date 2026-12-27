import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s21307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630821978) (lf 90117) (lf 90117)) (node (lf 95668988559498) (lf 1044959918186889238) (lf 95668988559498) (lf 95668988559498)) (node (lf 66526963769429) (lf 891795194289324054) (lf 66526963769429) (lf 66526963769429)) (lf 16712130743)) (node (node (lf 7379454317793767374980) (lf 139649654702126) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104751532957909034) (lf 124807723647032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690051105) (lf 7674737332057157451802) (lf 53332690051105) (lf 53332690051105)) (lf 3277077)) (node (node (lf 83572884127876) (lf 1117004865827668044) (lf 83572884127876) (lf 83572884127876)) (node (lf 14564335817) (lf 7969732107153134878732) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 90164114685988) (lf 66527500738633) (lf 66527500738633)) (lf 3408215)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078755400) (lf 999877188910563342) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 972886377069330494) (lf 16175194287) (lf 16175194287)) (lf 3539327))) (node (node (node (lf 1204363) (lf 1080990363466727526) (lf 1204363) (lf 1204363)) (node (lf 130853629149326) (lf 124805575901216) (lf 130853629149326) (lf 130853629149326)) (node (lf 1117015867454455960) (lf 82467533291542) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16712114409)) (node (node (lf 9887652990688889487364) (lf 1144039658134208564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4765294659) (lf 1022425980218163268) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 999889283538255904) (lf 15101321425) (lf 15101321425)) (lf 3375405)) (node (node (lf 2214797333) (lf 1117012562409111636) (lf 2214797333) (lf 2214797333)) (node (lf 14698504331) (lf 8117540246923703418892) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579047833768) (lf 8191291207615796346916) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 1022398488668962828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 7674539170375017906196) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 8560262135479863541828) (lf 132507057856721) (lf 132507057856721)) (lf 1089588))) (node (node (node (lf 1105927) (lf 426028) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 124809468690464) (lf 12282388643) (lf 12282388643)) (node (lf 53332555817045) (lf 8191291199919214952470) (lf 53332555817045) (lf 53332555817045)) (lf 17114783967)) (node (node (lf 5435957263) (lf 123157516910646) (lf 5435957263) (lf 5435957263)) (node (lf 918844288368394372) (lf 1022439175700070488) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 122052099375136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227961)) (node (node (lf 119857170497674) (lf 16643981396) (lf 119857170497674) (lf 119857170497674)) (node (lf 130306960662733) (lf 8559964868217642598414) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 4161208368) (lf 2056429) (lf 2056429)) (lf 3359083)) (node (node (lf 127005875314855) (lf 124804099604494) (lf 127005875314855) (lf 127005875314855)) (node (lf 102762974726248130400632852) (lf 81367618945044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023651) (lf 112159246417996))) (node (node (node (lf 598057) (lf 819750793585803310) (lf 598057) (lf 598057)) (node (lf 34638307581975) (lf 124805710331942) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8191093043734633545754) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 10134659219) (lf 15033172026) (lf 10134659219) (lf 10134659219)) (node (lf 5436416071) (lf 7231799293808627335180) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 999907975236206624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293509)) (node (node (lf 4228128783) (lf 9150666042126304673878) (lf 4228128783) (lf 4228128783)) (node (lf 14966988943) (lf 1044913185855111182) (lf 14966988943) (lf 14966988943)) (node (lf 7584194605) (lf 114354578505784) (lf 7584194605) (lf 7584194605)) (lf 3309943)) (node (node (lf 7046766629) (lf 1022435872601735188) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415303) (lf 8560262109091584475156) (lf 135804250415303) (lf 135804250415303)) (lf 7852433461) (lf 136348368306260)))) (node (node (node (node (lf 155659) (lf 15033171973) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 1022407285701640218) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103972048106303450790821912) (lf 999881586956828694) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16577781975)) (node (node (lf 9597722763) (lf 475188) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124557991190806554) (lf 124809065988152) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800657) (lf 8191291202118238208026) (lf 53332555800657) (lf 53332555800657)) (lf 3227927)) (node (node (lf 118209782161559) (lf 119860458373196) (lf 118209782161559) (lf 118209782161559)) (node (lf 1663051) (lf 882782497342357516) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 936838887815757860) (lf 132506789404901) (lf 132506789404901)) (lf 3211609)) (node (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (node (lf 12396716473473078722576) (lf 7969885230639977381902) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2089199) (lf 1044949469739221054) (lf 2089199) (lf 2089199)) (lf 125353251864620))) (node (node (node (lf 1597587) (lf 1144040757645852679) (lf 1597587) (lf 1597587)) (node (lf 62125695672337) (lf 15234170912) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608357357895706) (lf 1044917583901818902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1121531563521933528)) (node (node (lf 13758472331) (lf 1117024657037197364) (lf 13758472331) (lf 13758472331)) (node (lf 14161584323) (lf 1130524465903140932) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 999890383049900064) (lf 15101272273) (lf 15101272273)) (lf 3359023)) (node (node (lf 5972959257) (lf 15033172052) (lf 5972959257) (lf 5972959257)) (node (lf 44535388872717) (lf 666610812324053006) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 8560280132286187012132) (lf 893003) (lf 893003)) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 124803965452300) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698602707) (lf 81367618813972) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8191291226307494019142) (lf 974931) (lf 974931)) (lf 12214902838))) (node (node (node (lf 581639) (lf 13690830892) (lf 581639) (lf 581639)) (node (lf 31339638579221) (lf 1022408385884373028) (lf 31339638579221) (lf 31339638579221)) (node (lf 1567305453124878412) (lf 8560280124589605617686) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 2089209)) (node (node (lf 3288604689) (lf 131953610063926) (lf 3288604689) (lf 3288604689)) (node (lf 1026932878649892996) (lf 1044959923018727518) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 114354578505760) (lf 130307766132933) (lf 130307766132933)) (lf 3391803)) (node (node (lf 1810587) (lf 9150566962934502342742) (lf 1810587) (lf 1810587)) (node (lf 8707854109071898132676) (lf 7674539167076483022862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 127550328602672) (lf 2056431) (lf 2056431)) (lf 3285391)) (node (node (lf 127005875364007) (lf 1022435872199081998) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587159) (lf 936830091722686484) (lf 48934106587159) (lf 48934106587159)) (lf 2056403) (lf 1035940073541779532))) (node (node (node (lf 1384583) (lf 11677417518) (lf 1384583) (lf 1384583)) (node (lf 100617260679318) (lf 1022438072832983078) (lf 100617260679318) (lf 100617260679318)) (node (lf 123710025195735) (lf 972862187813339162) (lf 123710025195735) (lf 123710025195735)) (lf 3326217)) (node (node (lf 10403111059) (lf 1144039658134208570) (lf 10403111059) (lf 10403111059)) (node (lf 5973286981) (lf 7969687071156861091852) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 999913472794427424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)) (node (node (lf 4228079639) (lf 139652339056726) (lf 4228079639) (lf 4228079639)) (node (lf 14966907023) (lf 7305658328797149446158) (lf 14966907023) (lf 14966907023)) (node (lf 16175177957) (lf 972885277557686328) (lf 16175177957) (lf 16175177957)) (lf 3449251)) (node (node (lf 11342766245) (lf 1022401787874983958) (lf 11342766245) (lf 11342766245)) (node (lf 122609976533143) (lf 693636809745448982) (lf 122609976533143) (lf 122609976533143)) (lf 8121147495) (lf 1106004)))) (node (node (node (node (lf 548883) (lf 1144037459580928096) (lf 548883) (lf 548883)) (node (lf 91277957943850287122169894) (lf 137999044558874) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709622509721) (lf 8191093041535610290198) (lf 123709622509721) (lf 123709622509721)) (lf 66528440295481)) (node (node (lf 10403045515) (lf 14362001460) (lf 10403045515) (lf 10403045515)) (node (lf 4228341807) (lf 124808529051710) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600517712) (lf 8560262112390119358490) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 7896026202252887867526) (lf 126457528238156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1679563) (lf 972854491232059404) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 1044925280483262500) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 12013887651) (lf 131956831289446) (lf 12013887651) (lf 12013887651)) (node (lf 15101206729) (lf 8560262105793049591822) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913457) (lf 999920069864292414) (lf 62129856913457) (lf 62129856913457)) (lf 95666572001326))) (node (node (node (lf 106501) (lf 16644087928) (lf 106501) (lf 106501)) (node (lf 11216124826914660876304) (lf 138001863180320) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510733373595) (lf 972859988790198294) (lf 121510733373595) (lf 121510733373595)) (lf 2089211)) (node (node (lf 9961448974183116652550) (lf 1008906378532044854) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 55530505183301) (lf 1022435875957178438) (lf 55530505183301) (lf 55530505183301)) (node (lf 843875) (lf 118753161773088) (lf 843875) (lf 843875)) (lf 3309873)) (node (node (lf 14563877013) (lf 1117018059967332436) (lf 14563877013) (lf 14563877013)) (node (lf 100344827939109294114947084) (lf 675618011578810382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 936839987327336486) (lf 909387) (lf 909387)) (lf 3457381)) (node (node (lf 1368103) (lf 1022431474018287628) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 972858889278324756) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8191327260602071187536) (lf 811059) (lf 811059)) (lf 9060384826))) (node (node (node (lf 1630343) (lf 15033172012) (lf 1630343) (lf 1630343)) (node (lf 11363716797751741530132) (lf 1022424878559035428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123160135155916) (lf 84666556350490) (lf 123160135155916) (lf 123160135155916)) (lf 2040033)) (node (node (lf 14026940559) (lf 13690830906) (lf 14026940559) (lf 14026940559)) (node (lf 12027736550504451858438) (lf 7305550241306580729868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003074085041039229124) (lf 127550328651808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522875)) (node (node (lf 120956615032972) (lf 9371954913417183887446) (lf 120956615032972) (lf 120956615032972)) (node (lf 8707854107422429315212) (lf 78068547059726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 122052099424304) (lf 1859755) (lf 1859755)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 124804502126612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151174) (lf 936830091722735636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1728691) (lf 13691314252))) (node (node (node (lf 1384581) (lf 117659421818926) (lf 1384581) (lf 1384581)) (node (lf 135252212498582) (lf 107758783856688) (lf 135252212498582) (lf 135252212498582)) (node (lf 14967070935) (lf 972862187813404698) (lf 14967070935) (lf 14967070935)) (lf 3260685)) (node (node (lf 14161240211) (lf 16107044922) (lf 14161240211) (lf 14161240211)) (node (lf 7047159881) (lf 76969974956044) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 1044953867785797664) (lf 62129454243941) (lf 62129454243941)) (lf 3211601)) (node (node (lf 6375858203) (lf 125358956118106) (lf 6375858203) (lf 6375858203)) (node (lf 1071971074081079438) (lf 999877188910448654) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584211047) (lf 990906273405468728) (lf 7584211047) (lf 7584211047)) (lf 3219847)) (node (node (lf 1400875) (lf 1022424877619511318) (lf 1400875) (lf 1400875)) (node (lf 9076770979996205891734) (lf 8117261029244364079126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800663) (lf 1080981567373705302)))) (node (node (node (node (lf 1204357) (lf 1117018059967332359) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 1022438072027676698) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008925627905540248) (lf 82467533226006) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466164280)) (node (node (lf 13624369291) (lf 1035953265466703924) (lf 13624369291) (lf 13624369291)) (node (lf 69823216672815) (lf 124809334456382) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212113) (lf 90164114522144) (lf 123710025212113) (lf 123710025212113)) (lf 3162407)) (node (node (lf 1677910037) (lf 981902372551442516) (lf 1677910037) (lf 1677910037)) (node (lf 1663171) (lf 8191237151226128269324) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 8191237164420267802660) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539291)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948497) (lf 675621311724306452) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 8117504248913009967172) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 11678048302))) (node (node (node (lf 1155205) (lf 17046757502) (lf 1155205) (lf 1155205)) (node (lf 3557187619) (lf 138002668584992) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029609626) (lf 7674728322658879438870) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093884496544902529086)) (node (node (lf 1187857) (lf 8043744286519220420662) (lf 1187857) (lf 1187857)) (node (lf 97926681079912863791333380) (lf 1022438075651555408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 4161208352) (lf 1859779) (lf 1859779)) (lf 3359031)) (node (node (lf 6107389979) (lf 15435874388) (lf 6107389979) (lf 6107389979)) (node (lf 114912724082829) (lf 7305586271203111387150) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 936839987327385638) (lf 614443) (lf 614443)) (lf 3408231)) (node (node (lf 88859811120682653817520134) (lf 1044959917515800588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076821) (lf 7231862348601457147924) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 8191345279398627213400) (lf 2007267) (lf 2007267)) (lf 475141))) (node (node (node (lf 204817) (lf 16643981356) (lf 204817) (lf 204817)) (node (lf 34638441930791) (lf 1022435873675477028) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510338139) (lf 999883785980084250) (lf 6510338139) (lf 6510338139)) (lf 3416479)) (node (node (lf 1543675923) (lf 981902372551442490) (lf 1543675923) (lf 1543675923)) (node (lf 15503909063) (lf 7969660049559096819724) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 999906875724562464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)) (node (node (lf 6375612443) (lf 125358687682646) (lf 6375612443) (lf 6375612443)) (node (lf 14966988999) (lf 936826793187606542) (lf 14966988999) (lf 14966988999)) (node (lf 9224444023323630321834) (lf 990906273405468720) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627)) (node (node (lf 3825541159) (lf 124804502372372) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748119) (lf 1044916484390240276) (lf 119311441748119) (lf 119311441748119)) (lf 8121131093) (lf 123151745449991))) (node (node (node (lf 1646737) (lf 126455514972206) (lf 1646737) (lf 1646737)) (node (lf 66524279119897) (lf 124809334456368) (lf 66524279119897) (lf 66524279119897)) (node (lf 1144037465621479638) (lf 990876586591371290) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211535)) (node (node (lf 10182836929063844724740) (lf 17046683706) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15638012103) (lf 990868890009731084) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 90163711967268) (lf 62129454243881) (lf 62129454243881)) (lf 3424597)) (node (node (lf 6375858191) (lf 139652607492186) (lf 6375858191) (lf 6375858191)) (node (lf 1712209) (lf 891790796243058702) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1044957166320730168) (lf 7449927727) (lf 7449927727)) (lf 3408255)) (node (node (lf 3959808043) (lf 1022438071759241238) (lf 3959808043) (lf 3959808043)) (node (lf 53332287348821) (lf 747680004065984534) (lf 53332287348821) (lf 53332287348821)) (lf 7986667575) (lf 1144031962022789206))))) (node (node (node (node (node (lf 90119) (lf 14630838362) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 1130531059885998102) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 936831191234117654) (lf 66526426865737) (lf 66526426865737)) (lf 17114783975)) (node (node (lf 1138699) (lf 1008906378532012084) (lf 1138699) (lf 1138699)) (node (lf 11585104751532957909018) (lf 124807857881144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018385) (lf 7969885237237047148570) (lf 53332690018385) (lf 53332690018385)) (lf 3293461)) (node (node (lf 1237015) (lf 13690896460) (lf 1237015) (lf 1237015)) (node (lf 15638077641) (lf 8117306059743079727116) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 972867685371543588) (lf 66528037642313) (lf 66528037642313)) (lf 3424599)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632368042000) (lf 1044913185855356942) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 972891874627551294) (lf 17114718439) (lf 17114718439)) (lf 1089543))) (node (node (node (lf 1335435) (lf 1117019160485757030) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 124805710135328) (lf 130853629116558) (lf 130853629116558)) (node (lf 1794139) (lf 936831191234314262) (lf 1794139) (lf 1794139)) (lf 16712114393)) (node (node (lf 9887797105876965343236) (lf 1080990361923141684) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97322144410151951708749891) (lf 1022431477776384068) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961617) (lf 91263223513120) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)) (node (node (lf 3825410069) (lf 14630469716) (lf 3825410069) (lf 3825410069)) (node (lf 1679437) (lf 8191327223218675843084) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 8117540260117842952228) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 124803965255692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839167571) (lf 7969687075554907602964) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 8191345268403510935620) (lf 16175145169) (lf 16175145169)) (lf 425991))) (node (node (node (lf 122887) (lf 12214255660) (lf 122887) (lf 122887)) (node (lf 12282388627) (lf 138003608223776) (lf 12282388627) (lf 12282388627)) (node (lf 53332555817037) (lf 8560226081394077073430) (lf 53332555817037) (lf 53332555817037)) (lf 17114718431)) (node (node (lf 2214731789) (lf 9371954895824997842998) (lf 2214731789) (lf 2214731789)) (node (lf 8412634141899923931268) (lf 1044959922616074328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 127550328602656) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113)) (node (node (lf 1269909) (lf 1144050653250650196) (lf 1269909) (lf 1269909)) (node (lf 121510062301325) (lf 693632410088325134) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 114354578456624) (lf 1941707) (lf 1941707)) (lf 3391851)) (node (node (lf 100617059360931) (lf 1022424877082640398) (lf 100617059360931) (lf 100617059360931)) (node (lf 102762974726246480931749908) (lf 81368021598228) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023635) (lf 963882479503720524))) (node (node (node (lf 79791760605869320014184452) (lf 8264961095818015064110) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 93696104730989123407855654) (lf 1022424878693253158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087639) (lf 84666153828378) (lf 6376087639) (lf 6376087639)) (lf 3227913)) (node (node (lf 10403094675) (lf 1144037459110920250) (lf 10403094675) (lf 10403094675)) (node (lf 5973286983) (lf 7674521151578461880332) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1044943972181000224) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 6375612431) (lf 131955757547606) (lf 6375612431) (lf 6375612431)) (node (lf 16040730767) (lf 738668407435853838) (lf 16040730767) (lf 16040730767)) (node (lf 7315693645) (lf 120952453578808) (lf 7315693645) (lf 7315693645)) (lf 3375481)) (node (node (lf 3825606697) (lf 1022438071625023508) (lf 3825606697) (lf 3825606697)) (node (lf 119311441649815) (lf 8191345242015231868948) (lf 119311441649815) (lf 119311441649815)) (lf 16712114405) (lf 136348502523988)))) (node (node (node (node (lf 286731) (lf 15033475168) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 124804904910874) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103972048137830297584074776) (lf 1044917583901622294) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16577781943)) (node (node (lf 10403029131) (lf 139646432919604) (lf 10403029131) (lf 10403029131)) (node (lf 34638576148527) (lf 124809334456376) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800609) (lf 8560226083593100328986) (lf 53332555800609) (lf 53332555800609)) (lf 3211553)) (node (node (lf 118209782145171) (lf 123158993305676) (lf 118209782145171) (lf 118209782145171)) (node (lf 6107537483) (lf 936825693676109836) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 972867685371592740) (lf 136904835916005) (lf 136904835916005)) (lf 3277145)) (node (node (lf 12013838499) (lf 131956697071716) (lf 12013838499) (lf 12013838499)) (node (lf 15101206733) (lf 8560181040999756775438) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 990910671452045374) (lf 17114718383) (lf 17114718383)) (lf 360453))) (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 15234220064) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584816600607743361050) (lf 882787994900611094) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1040507)) (node (node (lf 13758505101) (lf 16107044916) (lf 13758505101) (lf 13758505101)) (node (lf 8338874188302428700867) (lf 1022439174357893188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 3758489632) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457327)) (node (node (lf 5973155865) (lf 1144037459110920276) (lf 5973155865) (lf 5973155865)) (node (lf 51132727140365) (lf 666610813397794830) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 91263223595046) (lf 892971) (lf 892971)) (lf 3375461)) (node (node (lf 1026913085091496068) (lf 124803965501452) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430134467) (lf 81368021467156) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 8560226107782356140102) (lf 974899) (lf 974899)) (lf 12214919222))) (node (node (node (lf 1171591) (lf 688172) (lf 1171591) (lf 1171591)) (node (lf 29140480991253) (lf 124805575999524) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 8560289131788860375062) (lf 15101305051) (lf 15101305051)) (lf 2089201)) (node (node (lf 5436088337) (lf 136351656640566) (lf 5436088337) (lf 5436088337)) (node (lf 1630279) (lf 639588115048153100) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 118753161887776) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)) (node (node (lf 1220749) (lf 119861129461846) (lf 1220749) (lf 1220749)) (node (lf 8117504253868195217548) (lf 7969687072256372719630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 114354578505776) (lf 1958091) (lf 1958091)) (lf 3375473)) (node (node (lf 6715398561535624495238) (lf 1022438071222370318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 52232775721031) (lf 972858889278521364) (lf 52232775721031) (lf 52232775721031)) (lf 2056371) (lf 1117004866834595916))) (node (node (node (lf 1646727) (lf 1144009971319914542) (lf 1646727) (lf 1646727)) (node (lf 135252212596902) (lf 1044959919260631078) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101321435) (lf 990876586591256602) (lf 15101321435) (lf 15101321435)) (lf 3178765)) (node (node (lf 12013723795) (lf 1117019159478976570) (lf 12013723795) (lf 12013723795)) (node (lf 7047028805) (lf 738667307118886924) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 1044949469739221024) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 6375563287) (lf 8412724223781565628506) (lf 6375563287) (lf 6375563287)) (node (lf 16040845455) (lf 78069084061710) (lf 16040845455) (lf 16040845455)) (node (lf 16175177933) (lf 990899676335603768) (lf 16175177933) (lf 16175177933)) (lf 3473785)) (node (node (lf 15637749927) (lf 124804636344342) (lf 15637749927) (lf 15637749927)) (node (lf 9076798002144061571270) (lf 693636810148102166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147479) (lf 981902375571374166)))) (node (node (node (node (lf 548899) (lf 1144037459110920199) (lf 548899) (lf 548899)) (node (lf 91277957943850287122169870) (lf 1022424877887946778) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136903762043081) (lf 7674593214670058078230) (lf 136903762043081) (lf 136903762043081)) (lf 66528305946681)) (node (node (lf 11476787339) (lf 1008926169741606964) (lf 11476787339) (lf 11476787339)) (node (lf 69823216705583) (lf 138002668585022) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517664) (lf 8560280126788628873242) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227941)) (node (node (lf 963870386017198214) (lf 9150666036628746534988) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13758980291) (lf 990868890009976844) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 7674728330355460833316) (lf 132506789388489) (lf 132506789388489)) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948553) (lf 8191345238716696985614) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 1044956066809086014) (lf 62129454063665) (lf 62129454063665)) (lf 1035923580867362862))) (node (node (node (lf 172037) (lf 16644104312) (lf 172037) (lf 172037)) (node (lf 1466419) (lf 124807857881120) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 990874387568115734) (lf 122610245066907) (lf 122610245066907)) (lf 2056411)) (node (node (lf 11745239183) (lf 12214288438) (lf 11745239183) (lf 11745239183)) (node (lf 55531042054213) (lf 1022438074980466758) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 120952453464096) (lf 811075) (lf 811075)) (lf 3375413)) (node (node (lf 118757524684948) (lf 1144039658134208596) (lf 118757524684948) (lf 118757524684948)) (node (lf 100344827939107644646129676) (lf 675618012652552206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 972868784883171366) (lf 909355) (lf 909355)) (lf 3506533)) (node (node (lf 56628540203047) (lf 1022435872064864268) (lf 56628540203047) (lf 56628540203047)) (node (lf 981902380672499858) (lf 990873288056242196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 8560262142076933308496) (lf 679987) (lf 679987)) (lf 126452897726522))) (node (node (node (lf 335879) (lf 15301640236) (lf 335879) (lf 335879)) (node (lf 11363716796102272647188) (lf 1022425978070679588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 936833390257373210) (lf 1826911) (lf 1826911)) (lf 1974497)) (node (node (lf 14026940557) (lf 131948912214074) (lf 14026940557) (lf 14026940557)) (node (lf 12027736550504384708614) (lf 666609712812425228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229092) (lf 936856480001851424) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)) (node (node (lf 2214813719) (lf 8486529212276024311894) (lf 2214813719) (lf 2214813719)) (node (lf 8707854109071898083468) (lf 78069083930638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 972885277557686320) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 1384489) (lf 137998641659924) (lf 1384489) (lf 1384489)) (node (lf 103367511432038939215151126) (lf 972858889278570516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9224480056518695862450) (lf 117656670355540))) (node (node (node (lf 1646725) (lf 119858445107246) (lf 1646725) (lf 1646725)) (node (lf 31339772813353) (lf 124807723647024) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612375) (lf 999883785980280858) (lf 140202699612375) (lf 140202699612375)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 1144046255204073530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13490512069) (lf 882782497342226444) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 999920069864292384) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 4228046863) (lf 126458467762266) (lf 4228046863) (lf 4228046863)) (node (lf 1071978771065159822) (lf 78069486780430) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523751535) (lf 999913472794427448) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 3154485291) (lf 1022425977131155478) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061472918) (lf 8191048005539336503318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800631) (lf 1117010364392734806)))) (node (node (node (node (lf 1138823) (lf 15301640197) (lf 1138823) (lf 1138823)) (node (lf 96218677297294) (lf 1022439171539320858) (lf 96218677297294) (lf 96218677297294)) (node (lf 1117015867454570648) (lf 936831191234248726) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 13872496543863466033208)) (node (node (lf 7453250302387237781643) (lf 1080989262411497524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8523341879) (lf 138003473989694) (lf 8523341879) (lf 8523341879)) (node (lf 15101321437) (lf 882795691481792544) (lf 15101321437) (lf 15101321437)) (lf 3211559)) (node (node (lf 2214797335) (lf 14362001492) (lf 2214797335) (lf 2214797335)) (node (lf 1794251) (lf 8560172032700990390284) (lf 1794251) (lf 1794251)) (node (lf 9150666052579048063144) (lf 7674737337554715590692) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195229)) (node (node (lf 55528894308389) (lf 139654083887216) (lf 55528894308389) (lf 55528894308389)) (node (lf 132506252353741) (lf 675621312126959636) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 8191291225207982391364) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1144009971319816199))) (node (node (node (lf 1220741) (lf 11677319212) (lf 1220741) (lf 1220741)) (node (lf 3557187603) (lf 124809065988128) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 8117450180428713984022) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544902398014)) (node (node (lf 1140973581) (lf 117659958689846) (lf 1140973581) (lf 1140973581)) (node (lf 97926681115941660810297348) (lf 1044959922079203408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859747) (lf 114354578456608) (lf 1859747) (lf 1859747)) (lf 3408183)) (node (node (lf 50031738707979) (lf 1144040757645852756) (lf 50031738707979) (lf 50031738707979)) (node (lf 121510062301381) (lf 7674521152677973508110) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 990883183661137958) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615)) (node (node (lf 88859811120685952419553286) (lf 1022399588314824718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 7674584206371291693076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 8560280160873489334360) (lf 2007251) (lf 2007251)) (lf 1089594))) (node (node (node (lf 335889) (lf 17046683692) (lf 335889) (lf 335889)) (node (lf 34638441930775) (lf 1022438072698765348) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701911) (lf 1044919782924877850) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 1812111379) (lf 14362001466) (lf 1812111379) (lf 1812111379)) (node (lf 8486466154191170060422) (lf 8191020978444014092300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 936857579513495584) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 2214780943) (lf 8855473100950141190230) (lf 2214780943) (lf 2214780943)) (node (lf 16040730823) (lf 972855590743441422) (lf 16040730823) (lf 16040730823)) (node (lf 1941613) (lf 999913472794427440) (lf 1941613) (lf 1941613)) (lf 3506547)) (node (node (lf 7046766631) (lf 1022424877485293588) (lf 7046766631) (lf 7046766631)) (node (lf 122610110881991) (lf 8191237155624174780436) (lf 122610110881991) (lf 122610110881991)) (lf 8121131061) (lf 123154362794068))) (node (node (node (lf 1384601) (lf 131953073193006) (lf 1384601) (lf 1384601)) (node (lf 11511025036863824265240) (lf 124809468690480) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 999883785980330010) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 10182981044251920580612) (lf 963882476215369804) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14027399365) (lf 999876089398689804) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 90164114620452) (lf 66528037642341) (lf 66528037642341)) (lf 3473749)) (node (node (lf 6509830169) (lf 125359358771296) (lf 6509830169) (lf 6509830169)) (node (lf 62127843418185) (lf 936826793187852302) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 891820483057057854) (lf 8523735087) (lf 8523735087)) (lf 3441023)) (node (node (lf 3959775243) (lf 1130524462816133142) (lf 3959775243) (lf 3959775243)) (node (lf 66526426882133) (lf 82466593570838) (lf 66526426882133) (lf 66526426882133)) (lf 113039213253971785714155574) (lf 1144031961552699399))))) (node (node (node (node (node (lf 155655) (lf 1026943869403299936) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 124804904779802) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 972859988789952534) (lf 66526426865689) (lf 66526426865689)) (lf 17114783959)) (node (node (lf 1006739467) (lf 12214255668) (lf 1006739467) (lf 1006739467)) (node (lf 11585104751532957843482) (lf 124808529051704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690018337) (lf 7969930273233320935450) (lf 53332690018337) (lf 53332690018337)) (lf 3326229)) (node (node (lf 5838921751) (lf 9150548943038434689100) (lf 5838921751) (lf 5838921751)) (node (lf 15638143177) (lf 8191093036038052151308) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 990882084149461028) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 3422871587) (lf 8855473108646722584676) (lf 3422871587) (lf 3422871587)) (node (lf 12396716465226405969936) (lf 7305793436785970806798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958119) (lf 990906273405468734) (lf 1958119) (lf 1958119)) (lf 9060384812))) (node (node (node (lf 1597579) (lf 15436128358) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 15234105376) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357961290) (lf 990874387568066582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 136905641238745)) (node (node (lf 81000834017446539126980612) (lf 1117019159478976564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13356277955) (lf 1022435875822960708) (lf 13356277955) (lf 13356277955)) (node (lf 15101305049) (lf 91263626166304) (lf 15101305049) (lf 15101305049)) (lf 3457325)) (node (node (lf 5972893717) (lf 1026943867054456916) (lf 5972893717) (lf 5972893717)) (node (lf 44535388921869) (lf 8191345237617185357836) (lf 44535388921869) (lf 44535388921869)) (node (lf 909421) (lf 8191327236412815376420) (lf 909421) (lf 909421)) (lf 3473761)) (node (node (lf 125905424130211) (lf 1022407284762116108) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107603027) (lf 8191048004439824875540) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 8560280149878373056580) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 100064484294710))) (node (node (node (lf 188423) (lf 475180) (lf 188423) (lf 188423)) (node (lf 100067571941522) (lf 127558583386144) (lf 100067571941522) (lf 100067571941522)) (node (lf 51133398294605) (lf 8117540252421261557782) (lf 51133398294605) (lf 51133398294605)) (lf 1148555360443678942)) (node (node (lf 3288473613) (lf 125356540198966) (lf 3288473613) (lf 3288473613)) (node (lf 1026930679425286276) (lf 1022439175968505948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598382910851810972958756) (lf 107756703432736) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309881)) (node (node (lf 14832328853) (lf 17046683732) (lf 14832328853) (lf 14832328853)) (node (lf 130306155323533) (lf 693632411162066958) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 118753161838640) (lf 1941675) (lf 1941675)) (lf 3457387)) (node (node (lf 127005338427555) (lf 1022425976594284558) (lf 127005338427555) (lf 127005338427555)) (node (lf 1761367) (lf 936830091722620948) (lf 1761367) (lf 1761367)) (lf 2023603) (lf 1008918475777507404))) (node (node (node (lf 1187975) (lf 100067235512366) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855638) (lf 1022431475763118118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604059) (lf 84666556481562) (lf 8523604059) (lf 8523604059)) (lf 3260681)) (node (node (lf 12013707411) (lf 1117018059967332410) (lf 12013707411) (lf 12013707411)) (node (lf 7047028807) (lf 8117243009348296425484) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 972891874627551264) (lf 128108608413863) (lf 128108608413863)) (lf 3162439)) (node (node (lf 6375858209) (lf 136353804124246) (lf 6375858209) (lf 6375858209)) (node (lf 13624729743) (lf 738668408375377934) (lf 13624729743) (lf 13624729743)) (node (lf 7315693613) (lf 122052099424312) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 7046832169) (lf 1022439171136667668) (lf 7046832169) (lf 7046832169)) (node (lf 135804250415255) (lf 693636808134836246) (lf 135804250415255) (lf 135804250415255)) (lf 16645005540) (lf 688133)))) (node (node (node (node (lf 548875) (lf 15033171975) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 124804904976410) (lf 1433647) (lf 1433647)) (node (lf 103972048137830297449857048) (lf 738672806421889046) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16577650871)) (node (node (lf 11476770955) (lf 13690830900) (lf 11476770955) (lf 11476770955)) (node (lf 4228341815) (lf 127558583386168) (lf 4228341815) (lf 4228341815)) (node (lf 53332555735073) (lf 8117540254620284813338) (lf 53332555735073) (lf 53332555735073)) (lf 3244321)) (node (node (lf 819738705199775878) (lf 8855473095452583051340) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6107521091) (lf 999876089398820876) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803303) (lf 990882084149510180) (lf 136905372803303) (lf 136905372803303)) (lf 3293529)) (node (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (node (lf 16174948557) (lf 8117504219226196017166) (lf 16174948557) (lf 16174948557)) (node (lf 1958063) (lf 999917870841004094) (lf 1958063) (lf 1958063)) (lf 1089580))) (node (node (node (lf 7158066364012550996100) (lf 16107217008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91882494582086001678942224) (lf 16844832800) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 104576584825607806998102042) (lf 891795194289569814) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007707)) (node (node (lf 918813498284261508) (lf 16643981364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1613893) (lf 1044959921273897028) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 4161142816) (lf 1859683) (lf 1859683)) (lf 3211569)) (node (node (lf 10268893333) (lf 1035953265466703956) (lf 10268893333) (lf 10268893333)) (node (lf 51132458639373) (lf 666610814337318926) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 891803990382477350) (lf 909411) (lf 909411)) (lf 3391845)) (node (node (lf 125355399856260) (lf 1022424876948422668) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134419) (lf 882786895388737556) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 8560262136579375169606) (lf 1007667) (lf 1007667)) (lf 1144014369366392839))) (node (node (node (lf 1237127) (lf 14362001452) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 124805576065060) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853197) (lf 84665616826394) (lf 14832853197) (lf 14832853197)) (lf 2089185)) (node (node (lf 5436219409) (lf 9372062982216054931510) (lf 5436219409) (lf 5436219409)) (node (lf 12027664485213765386246) (lf 639588116121894924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705812644037) (lf 120952453578784) (lf 134705812644037) (lf 134705812644037)) (lf 3473723)) (node (node (lf 1810581) (lf 9371927891819419615318) (lf 1810581) (lf 1810581)) (node (lf 8707800064226900869260) (lf 8191048001141289992206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 118753161887792) (lf 1958059) (lf 1958059)) (lf 3408241)) (node (node (lf 8486285992611741450374) (lf 1044959917650018318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65427317923927) (lf 990873288056438804) (lf 65427317923927) (lf 65427317923927)) (lf 1859795) (lf 13690830853))) (node (node (node (lf 1187973) (lf 112161863598126) (lf 1187973) (lf 1187973)) (node (lf 135252212596886) (lf 15234170928) (lf 135252212596886) (lf 135252212596886)) (node (lf 15101321431) (lf 999883785980215322) (lf 15101321431) (lf 15101321431)) (lf 3195149)) (node (node (lf 14161207443) (lf 15435874362) (lf 14161207443) (lf 14161207443)) (node (lf 5973352521) (lf 76969035431948) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 990910671452045344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 4228079631) (lf 123159932829786) (lf 4228079631) (lf 4228079631)) (node (lf 1071978771065159878) (lf 78069486714894) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906676941) (lf 936857579513495608) (lf 15906676941) (lf 15906676941)) (lf 3506553)) (node (node (lf 15637749925) (lf 124804636475414) (lf 15637749925) (lf 15637749925)) (node (lf 8191327264458147414166) (lf 7674539171474529533974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147447) (lf 1026938371845161046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267681312868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 1022431474957811738) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136903762043033) (lf 8117315072439892623382) (lf 136903762043033) (lf 136903762043033)) (lf 66527500640313)) (node (node (lf 13624270987) (lf 14630469684) (lf 13624270987) (lf 13624270987)) (node (lf 8523341883) (lf 118753900298302) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738332016672) (lf 8560289133987883630618) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260709)) (node (node (lf 963870385950048390) (lf 136353133035596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14698520779) (lf 7674728317161321299980) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388457) (lf 7969876235535350530084) (lf 132506789388457) (lf 132506789388457)) (lf 3473755)) (node (node (lf 1351717) (lf 9372063008604333998182) (lf 1351717) (lf 1351717)) (node (lf 16175079633) (lf 8560280120191559106574) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 1044957166320730174) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1080959577141149742))) (node (node (node (lf 303109) (lf 17046741118) (lf 303109) (lf 303109)) (node (lf 3691421747) (lf 138001997414432) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 999881586957074454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2089087)) (node (node (lf 11745222795) (lf 112162400469046) (lf 11745222795) (lf 11745222795)) (node (lf 55531042086981) (lf 1044959921408114758) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876195) (lf 122052099309600) (lf 1876195) (lf 1876195)) (lf 3424565)) (node (node (lf 1269787) (lf 1080990361923141716) (lf 1269787) (lf 1269787)) (node (lf 114912724082885) (lf 675618013189423118) (lf 114912724082885) (lf 114912724082885)) (node (lf 811083) (lf 990883183661088806) (lf 811083) (lf 811083)) (lf 3539301)) (node (node (lf 88858040197222780681601030) (lf 1022438071088152588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972369429) (lf 999880487445200916) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 8191345275000580702288) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 131950455947322))) (node (node (node (lf 598023) (lf 15435874348) (lf 598023) (lf 598023)) (node (lf 1499191) (lf 1022431475628900388) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 972862187813208090) (lf 53332690034775) (lf 53332690034775)) (lf 139654621692128)) (node (node (lf 114358941237388) (lf 136347495596090) (lf 114358941237388) (lf 114358941237388)) (node (lf 14430036163) (lf 6051198665889813790732) (lf 14430036163) (lf 14430036163)) (node (lf 8707908163813707907236) (lf 972885277557686304) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3547567)) (node (node (lf 2214813711) (lf 8855464093750886432854) (lf 2214813711) (lf 2214813711)) (node (lf 14027415751) (lf 78069486583822) (lf 14027415751) (lf 14027415751)) (node (lf 2056363) (lf 990900775847247920) (lf 2056363) (lf 2056363)) (lf 3359091)) (node (node (lf 2751782949) (lf 124804502257684) (lf 2751782949) (lf 2751782949)) (node (lf 122610110882003) (lf 990873288056487956) (lf 122610110882003) (lf 122610110882003)) (lf 2007157) (lf 117656804573268))) (node (node (node (lf 1253521) (lf 123156980039726) (lf 1253521) (lf 1253521)) (node (lf 66524279136309) (lf 124808529051696) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587355) (lf 936833390257618970) (lf 17114587355) (lf 17114587355)) (lf 3326221)) (node (node (lf 46732801122323) (lf 16643981370) (lf 46732801122323) (lf 46732801122323)) (node (lf 14027399367) (lf 936825693675978764) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642343) (lf 1044956066809085984) (lf 66528037642343) (lf 66528037642343)) (lf 3342673)) (node (node (lf 6375530511) (lf 131956025983066) (lf 6375530511) (lf 6375530511)) (node (lf 1071978771065127054) (lf 891790796243009550) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584210991) (lf 990910671452045368) (lf 7584210991) (lf 7584210991)) (lf 3359103)) (node (node (lf 3020251171) (lf 1022431474689376278) (lf 3020251171) (lf 3020251171)) (node (lf 9076798001593970114710) (lf 8559982887014198624278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798679) (lf 14362386518)))) (node (node (node (node (lf 1204359) (lf 15301910628) (lf 1204359) (lf 1204359)) (node (lf 130853629149350) (lf 1130525562596212762) (lf 130853629149350) (lf 130853629149350)) (node (lf 1117012018962432152) (lf 990874387568001046) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16712130777)) (node (node (lf 1155085) (lf 1117018059967332404) (lf 1155085) (lf 1155085)) (node (lf 8523341871) (lf 124809468690494) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 936838887815544864) (lf 123710025179345) (lf 123710025179345)) (lf 3260711)) (node (node (lf 3825410071) (lf 1144031961552699476) (lf 3825410071) (lf 3825410071)) (node (lf 1663115) (lf 7674737324360576057356) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 7969930278730879074340) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 55528894341157) (lf 139654620758136) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709085556881) (lf 7674521155976508391444) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312604388730732592) (lf 8117540277710028996676) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 5637570567))) (node (node (node (lf 1351813) (lf 5637570604) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 124809334456352) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 7674737329858134196246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544365527102)) (node (node (lf 2214731791) (lf 9371909859828724056118) (lf 2214731791) (lf 2214731791)) (node (lf 125907571876035) (lf 1022438076188426328) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 118753161838624) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 14698111123) (lf 1117024657037197396) (lf 14698111123) (lf 14698111123)) (node (lf 130306155323589) (lf 7969669057857863204878) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 8560181054193896308774) (lf 1958125) (lf 1958125)) (lf 3457383)) (node (node (lf 96218610196643) (lf 1022401787338113038) (lf 96218610196643) (lf 96218610196643)) (node (lf 51132995510293) (lf 8117306064141126238228) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 8560289170271767347292) (lf 2007219) (lf 2007219)) (lf 475143))) (node (node (node (lf 598033) (lf 95663149187118) (lf 598033) (lf 598033)) (node (lf 65425170178103) (lf 1044959919126413348) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510338135) (lf 7674584209669826576410) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 3422724115) (lf 1144031961552699450) (lf 3422724115) (lf 3422724115)) (node (lf 1646665) (lf 675616912067182604) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 972886377069330464) (lf 57731273252903) (lf 57731273252903)) (lf 3227973)) (node (node (lf 4228128791) (lf 9150621006130030886998) (lf 4228128791) (lf 4228128791)) (node (lf 14027382927) (lf 990869989521358862) (lf 14027382927) (lf 14027382927)) (node (lf 7584194661) (lf 990910671452045360) (lf 7584194661) (lf 7584194661)) (lf 3539315)) (node (node (lf 3288670245) (lf 1022431474555158548) (lf 3288670245) (lf 3288670245)) (node (lf 135804653084887) (lf 7674737328758622568468) (lf 135804653084887) (lf 135804653084887)) (lf 7852564565) (lf 125353386082388))) (node (node (node (lf 1646745) (lf 136351119769646) (lf 1646745) (lf 1646745)) (node (lf 11511308765289750265880) (lf 127558583386160) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690051161) (lf 1044919782925123610) (lf 53332690051161) (lf 53332690051161)) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 1026932871938080844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14564270277) (lf 738667307924226060) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 936838887815643172) (lf 62129454227529) (lf 62129454227529)) (lf 3490133)) (node (node (lf 6509830161) (lf 126458870415456) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192781) (lf 972855590743687182) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 990899676335603774) (lf 16175194343) (lf 16175194343)) (lf 3473791)) (node (node (lf 11745452195) (lf 1022439171270885398) (lf 11745452195) (lf 11745452195)) (node (lf 66526963769431) (lf 82467130441750) (lf 66526963769431) (lf 66526963769431)) (lf 16712130791) (lf 1035947770123173978))))) (node (node (node (node (node (lf 548871) (lf 1035951068658057312) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 137999044313114) (lf 26941055082509) (lf 26941055082509)) (node (lf 103971162662587912732344344) (lf 990874387567869974) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114783927)) (node (node (lf 1812045835) (lf 136347495383092) (lf 1812045835) (lf 1812045835)) (node (lf 11585104749883086422042) (lf 138002668585016) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 8117504225823265783834) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 117661435084876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8560262142083443769540) (lf 76969572433932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 1044925280483213348) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178841)) (node (node (lf 11208532131) (lf 9150621013826612281444) (lf 11208532131) (lf 11208532131)) (node (lf 12396716473473078755344) (lf 8560172033800502018062) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040911023) (lf 999913472794427454) (lf 16040911023) (lf 16040911023)) (lf 123151745122311))) (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 16844718112) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961242) (lf 999881586957025302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712016089)) (node (node (lf 9887797121270329483268) (lf 15435874356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 13624713411) (lf 1022438074846249028) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 891803990382395424) (lf 15101305041) (lf 15101305041)) (lf 3522861)) (node (node (lf 3825475609) (lf 1035951066443415636) (lf 3825475609) (lf 3825475609)) (node (lf 51132727140421) (lf 5534689832924518449166) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 8191345250811324891172) (lf 893027) (lf 893027)) (lf 3490145)) (node (node (lf 92370051022980) (lf 124803965386764) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 81367081943060) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7969930297422576746566) (lf 974947) (lf 974947)) (lf 1035927976698888199))) (node (node (node (lf 319495) (lf 139646432919596) (lf 319495) (lf 319495)) (node (lf 31339638579237) (lf 138004279394336) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767885) (lf 8191327228716233981974) (lf 53332555767885) (lf 53332555767885)) (lf 17114800369)) (node (node (lf 5435957261) (lf 126456051843126) (lf 5435957261) (lf 5435957261)) (node (lf 1026932878448541828) (lf 1044959922884509788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 108856349278240) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 1269901) (lf 8265123247394833252438) (lf 1269901) (lf 1269901)) (node (lf 121509793800333) (lf 693632412101591054) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 122052099375152) (lf 1958115) (lf 1958115)) (lf 3539307)) (node (node (lf 127005875298467) (lf 1022431474152505358) (lf 127005875298467) (lf 127005875298467)) (node (lf 48934106587207) (lf 882786895388934164) (lf 48934106587207) (lf 48934106587207)) (lf 2056419) (lf 1026932871938015239))) (node (node (node (lf 1253511) (lf 1008901980485533742) (lf 1253511) (lf 1253511)) (node (lf 100617327796375) (lf 1022435873809694758) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604055) (lf 936833390257504282) (lf 8523604055) (lf 8523604055)) (lf 3293449)) (node (node (lf 14161191059) (lf 15301640250) (lf 14161191059) (lf 14161191059)) (node (lf 5436416069) (lf 7674539165976971395084) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 990906273405468704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211591)) (node (node (lf 1812127759) (lf 9372062999808240975958) (lf 1812127759) (lf 1812127759)) (node (lf 14966939791) (lf 7305649321597894688782) (lf 14966939791) (lf 14966939791)) (node (lf 7315497005) (lf 127550328651832) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 7046897705) (lf 1044959918052671508) (lf 7046897705) (lf 7046897705)) (node (lf 118211661586583) (lf 693636809208578070) (lf 118211661586583) (lf 118211661586583)) (lf 8523817079) (lf 1089620)))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 124804905025562) (lf 26941189316623) (lf 26941189316623)) (node (lf 136904298930391) (lf 7674584207470803320854) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)) (node (node (lf 13624254603) (lf 688180) (lf 13624254603) (lf 13624254603)) (node (lf 69823216705591) (lf 124807723647038) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 8191327230915257237530) (lf 53332287299617) (lf 53332287299617)) (lf 3178789)) (node (node (lf 963853893275631750) (lf 9150621000632472748108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6107521035) (lf 936825693676224524) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404841) (lf 999889283538468900) (lf 132506789404841) (lf 132506789404841)) (lf 3359067)) (node (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (node (lf 14027432081) (lf 8191327224318187470862) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1044953867785797694) (lf 1974385) (lf 1974385)) (lf 1105964))) (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795094032) (lf 124807723647008) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350171) (lf 936831191234363414) (lf 122610379350171) (lf 122610379350171)) (lf 1007675)) (node (node (lf 1171471) (lf 17046683700) (lf 1171471) (lf 1171471)) (node (lf 55530236715075) (lf 1022431477910601798) (lf 55530236715075) (lf 55530236715075)) (node (lf 827491) (lf 114354578391072) (lf 827491) (lf 827491)) (lf 3244337)) (node (node (lf 14563877015) (lf 1080989262411497556) (lf 14563877015) (lf 14563877015)) (node (lf 100344827939109294114947140) (lf 5682272792713718054926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007727) (lf 1044926379994775590) (lf 1007727) (lf 1007727)) (lf 3424613)) (node (node (lf 125355601207428) (lf 1022425976460066828) (lf 125355601207428) (lf 125355601207428)) (node (lf 14698569923) (lf 936830091722489876) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8117540284307098763344) (lf 811091) (lf 811091)) (lf 112159246352442))) (node (node (node (lf 1368199) (lf 14630469676) (lf 1368199) (lf 1368199)) (node (lf 11363716797751741530148) (lf 124805576114212) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101305037) (lf 84666153697306) (lf 15101305037) (lf 15101305037)) (lf 2040049)) (node (node (lf 9731956877) (lf 139650191573046) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821732469624815622) (lf 639588117061419020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 122052099424288) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)) (node (node (lf 1810573) (lf 123159664394326) (lf 1810573) (lf 1810573)) (node (lf 8707854109071898132620) (lf 738668406630514702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 120952453578800) (lf 1859787) (lf 1859787)) (lf 3441009)) (node (node (lf 8486322021408760414342) (lf 1022401787740766228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48934106488855) (lf 1044916484390191124) (lf 48934106488855) (lf 48934106488855)) (lf 1859763) (lf 13691297868))) (node (node (node (lf 1253509) (lf 11677630510) (lf 1253509) (lf 1253509)) (node (lf 1107986125593821334) (lf 15234220080) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603743) (lf 84666556547098) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 12013756563) (lf 1117024657037197370) (lf 12013756563) (lf 12013756563)) (node (lf 7047094345) (lf 76969572302860) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 999917870841004064) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 6375563279) (lf 9371954915616207143002) (lf 6375563279) (lf 6375563279)) (node (lf 999913480043151502) (lf 891790796242944014) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 1044943972181000248) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 127554691580068) (lf 137998776008726) (lf 127554691580068) (lf 127554691580068)) (node (lf 9076798002144061571222) (lf 7969687076654419230742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800679) (lf 1035945571099918422)))) (node (node (node (node (lf 1138821) (lf 1080989263955099748) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1022435873004388378) (lf 96218744414351) (lf 96218744414351)) (node (lf 1117015867454570696) (lf 82467130572822) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496543863466164312)) (node (node (lf 11476885643) (lf 15033172020) (lf 11476885643) (lf 11476885643)) (node (lf 4228309039) (lf 124809065988158) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212121) (lf 90163174998048) (lf 123710025212121) (lf 123710025212121)) (lf 3309861)) (node (node (lf 1253401) (lf 139651667968076) (lf 1253401) (lf 1253401)) (node (lf 13758980235) (lf 7969876222341210996748) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 8117450188125295378468) (lf 136904835899561) (lf 136904835899561)) (lf 3490139)) (node (node (lf 29140078338083) (lf 139653412798566) (lf 29140078338083) (lf 29140078338083)) (node (lf 15101206673) (lf 675621310113693716) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992432) (lf 7969930296323065118788) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 11678031918))) (node (node (node (lf 565253) (lf 17046683655) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 124808529051680) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1044917583901868054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902529118)) (node (node (lf 783705509597364358) (lf 12214501430) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97926090784102505085681668) (lf 1022435876628267088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 127550328537120) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 6107127819) (lf 1117019159478976596) (lf 6107127819) (lf 6107127819)) (node (lf 121510062301387) (lf 675618013592076302) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 1044926379994841126) (lf 811051) (lf 811051)) (lf 3359079)) (node (node (lf 88859811084653856798556166) (lf 1022439170599796748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133264076869) (lf 1044916484389994516) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 8560280156475442823248) (lf 2023669) (lf 2023669)) (lf 136348502523962))) (node (node (node (lf 598021) (lf 16107044908) (lf 598021) (lf 598021)) (node (lf 34638441930803) (lf 1130517866685792292) (lf 34638441930803) (lf 34638441930803)) (node (lf 69825498701915) (lf 990876586591125530) (lf 69825498701915) (lf 69825498701915)) (lf 3162371)) (node (node (lf 1204243) (lf 688186) (lf 1204243) (lf 1204243)) (node (lf 15503777987) (lf 666609713886167052) (lf 15503777987) (lf 15503777987)) (node (lf 9003056068993060733092) (lf 990899676335603744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490115)) (node (node (lf 4228128795) (lf 9150611998930776129622) (lf 4228128795) (lf 4228128795)) (node (lf 14027415695) (lf 891790796242812942) (lf 14027415695) (lf 14027415695)) (node (lf 1663147) (lf 972891874627551280) (lf 1663147) (lf 1663147)) (lf 3391859)) (node (node (lf 3288670247) (lf 124804502323220) (lf 3288670247) (lf 3288670247)) (node (lf 119311441748167) (lf 999880487445446676) (lf 119311441748167) (lf 119311441748167)) (lf 8121131109) (lf 123154228576340))) (node (node (node (lf 1384593) (lf 9371954891426951331886) (lf 1384593) (lf 1384593)) (node (lf 66524279119913) (lf 124809065988144) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 972862187813453850) (lf 17114587351) (lf 17114587351)) (lf 3162383)) (node (node (lf 46732801155093) (lf 1144050653250650170) (lf 46732801155093) (lf 46732801155093)) (node (lf 14564270279) (lf 972854491231813644) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 1044957166320730144) (lf 62129454243913) (lf 62129454243913)) (lf 3375445)) (node (node (lf 6375858199) (lf 136354072559706) (lf 6375858199) (lf 6375858199)) (node (lf 1071978770662473870) (lf 1044913185855307790) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523735143) (lf 1044956066809086008) (lf 8523735143) (lf 8523735143)) (lf 3383707)) (node (node (lf 3959791659) (lf 1130517865746268182) (lf 3959791659) (lf 3959791659)) (node (lf 1777753) (lf 738672804677025814) (lf 1777753) (lf 1777753)) (lf 7986798647) (lf 14362402902)))) (node (node (node (node (lf 1597575) (lf 15301927012) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 1044959918455324698) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9150593986187843141784) (lf 999881586956959766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905775456473)) (node (node (lf 42334217707533) (lf 15301640244) (lf 42334217707533) (lf 42334217707533)) (node (lf 1597507) (lf 138003608223806) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 990882084149297184) (lf 15101321433) (lf 15101321433)) (lf 3309863)) (node (node (lf 5972893719) (lf 1080983764853276756) (lf 5972893719) (lf 5972893719)) (node (lf 14698504387) (lf 8191291194421656813580) (lf 14698504387) (lf 14698504387)) (node (lf 9150634525732254580904) (lf 8117504231320823922724) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457)) (node (node (lf 88253503491431971867082756) (lf 124807724097604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8855446076609772716176) (lf 8191029990041315360788) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 8191327254005001420868) (lf 132507192074449) (lf 132507192074449)) (lf 425989))) (node (node (node (lf 1613957) (lf 126450682724396) (lf 1613957) (lf 1613957)) (node (lf 3959840787) (lf 138003473989664) (lf 3959840787) (lf 3959840787)) (node (lf 1810525) (lf 8117504223624242528278) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 3288473615) (lf 119858981978166) (lf 3288473615) (lf 3288473615)) (node (lf 125907840311491) (lf 999917871176597592) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 120952453529632) (lf 57731139018789) (lf 57731139018789)) (lf 3178809)) (node (node (lf 14698111115) (lf 16107044948) (lf 14698111115) (lf 14698111115)) (node (lf 114912724033677) (lf 8191029986742780477454) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 8560226090190170095654) (lf 1941731) (lf 1941731)) (lf 3309929)) (node (node (lf 100617059377319) (lf 124804099473422) (lf 100617059377319) (lf 100617059377319)) (node (lf 102762974726248130400632900) (lf 8191093040436098662420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056439) (lf 1105978))) (node (node (node (lf 598041) (lf 11677368366) (lf 598041) (lf 598041)) (node (lf 31339772698647) (lf 124805710217254) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 7969732114849716273178) (lf 8523620447) (lf 8523620447)) (lf 3178761)) (node (node (lf 5570207763) (lf 14630469690) (lf 5570207763) (lf 5570207763)) (node (lf 4899528773) (lf 675616914080448524) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 990900775847247904) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260741)) (node (node (lf 6375612439) (lf 126458199326806) (lf 6375612439) (lf 6375612439)) (node (lf 16040845521) (lf 999877188910317582) (lf 16040845521) (lf 16040845521)) (node (lf 7584194637) (lf 999920069864292400) (lf 7584194637) (lf 7584194637)) (lf 3252619)) (node (node (lf 3825541157) (lf 1130517865612050452) (lf 3825541157) (lf 3825541157)) (node (lf 122610110881943) (lf 8117504222524730900500) (lf 122610110881943) (lf 122610110881943)) (lf 7852564533) (lf 126452897726548))) (node (node (node (lf 1646761) (lf 9372062977818008420398) (lf 1646761) (lf 1646761)) (node (lf 11511308765289616048152) (lf 15234220088) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051153) (lf 8117450182627737239578) (lf 53332690051153) (lf 53332690051153)) (lf 3227925)) (node (node (lf 10182981059645284720644) (lf 1035940071327039564) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 15638012101) (lf 7231862344203410636812) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 1044925280483147812) (lf 62129454227497) (lf 62129454227497)) (lf 3359063)) (node (node (lf 1297089471455625232) (lf 131956428636256) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62128917192777) (lf 990869989521604622) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974511) (lf 936857579513495614) (lf 1974511) (lf 1974511)) (lf 3506559)) (node (node (lf 11745452171) (lf 1130525562327777302) (lf 11745452171) (lf 11745452171)) (node (lf 53332287332425) (lf 82467533094934) (lf 53332287332425) (lf 53332287332425)) (lf 16712130775) (lf 1080983766396960858))))))
set_option maxRecDepth 524288 in
private def p21307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfa358c71d0d611a7e38e869e8d2f1c7434b471b8ee21c6a36dc7710db500563b780148d331dbc34c45fb8ec217ea2dac75d0b691b5e3ad85b48cd31d542da453b8e8e14ea151c6d70545018e33480628ccf199c03146618cc2018a32fc65f00c51c462b884b11c450a16232829502720a0c2d9862b050a14e42d585330c7e1de43b9871108590a063178280851318bc14442838c5e0a0a143c62f050d18fe315863e885318b4214442d8c5a10b2212c62d0849109e3168426885718b421544c3895e130a262c4af0989131e25784c69ccf01347334e7b896e39ea729c38d1d29390e23a8e529c0301347004741896a1d02703c03b1c0d106e026841a8397013c0e541cd809e07320e7c04f039d074602781d085b7014416d46458c62191228dc6310a3510e63198438886f18cc21b443d8c6610f221ac633086910ee319843a832712ec0c942ab89720aaa276c4b709d9043e026810e822301340884115809a0452089c04d022502de02580b6815b00e4056410180760402086c04d0219134e25a84d289af12d426b44eb896e13aa274c4b709d1139e25b84e6834f00f40d341af807a06ba0d5c03d035506b601e81ac858700fc16142c1807e0b02163c03f058d0b1601f82c4859300fc16444d5896a135226cc4b509b113462b484d08caf18cc72140158cae005275ac0cd1c093ace1708e74812b02dc04980950ab13ac62e980f31d593abe1d583ad00593ab62a88eac9ce7049401b8e729d5b153c04d8e1e9d5700841d94ea98096013c10f4ea78c5a18bc46f4ea58aca06741044ea388be11944b64ea18c5a18ac4bc4e4d8bfe15fc25b850d1c993a7e02883ec9d3b15e42f7863e9d3717bc2f8895e9d3304247494e9799ae12fc64f4e958afe0c441b94e93882a0fb2748cca1176a09346604e8f8eea1caa2fbc4b10af217dc0d984e09d1b048c70246b78d6e1a963a986a49b9b07e46e64e8b88c218da739c3bb1ce53a2612285d29d0f18bc0fc828b05013a160fb8e0e9d07093c398c7310ea61ada740c72f0ed21a8a73fc6ab0d9939f65a9824d165137ae6f585b49cdb018c73680a69cf715f4274470f8e1e1ddc38f849089a312d42f1851109a139e63a987309cef15dc26f46638ebe198c0314e7587121bce37980628d0f1dbc34347578ee61d5c2da46658cca018a739c40d01f639c6384867d8ee219f2206c2e9081939be03180a11cdb19b43304e6b8d1a05fa734ce691cd6242c22289289cd7110422189029cd325b448484471245399e097810c9ccb1b0435746bd8ed21af2731c5df0eb31da43ac85b48cef1dbc33b4e618e7a1b3272fc28b119d397622289168cdb1dc43364e5b809601441b846658cca03ec3a486809c07018c701870a8de7198c3af86f28d271d7c3494e5981a2020272bc11d02560f4a72ac2850da210b2729c6330b120c6c32285c308691b4636886d50e313946317828f0e4d377e6ef870e8e071da43814e4f8daa1b4239ec7530e79383e317828f1c1d393616c84e68c7318ac31c85ab0501392e2c786549c930e9c22a84249c8f18bc09c8459085139162f785770c6d390e2a785cd0875390618d85589c7f0e341b84e3d85fe020271dce0300c538e634686c18ebe1b02362c71d0d8938de1d383d29c6b15cc31b47458e8a14ea719c581043938b671687029c631ddc387463d8c5618f2717c2d91b7d1c9e2f9863a8cb7196c393441b81d2045220bc3f907a50fce20b807d08350fb61f985c307d938b63b4877a9c570c7418c802c9c5318ac2f785770c71138e25884e29c4f12dc2c282d90c1213b23a0c1eb03d2134a32ec65d0e8214ea38bc65b0e2d38963b987108cb318dc32c87109c4713c42704e218e761dea70fc4b9097600b2375c7530dd534060f381e11a0138763ba874a8d53158470985970d521ddc3a54e1b874a11142124e198ae6385e31586389c2b15b42ac473b8ed21cea709c1f3044a08426e3cdc70a75382631f8e090421384629d87150ea61d12707c23d050138360fc823d0511382e1d183d08c6f18ac31b46ab8ea61aaa10ac62b03f20a4c10a863f1c131aac3a9877c9c0f03840804e0584fa018c3618e038e9219920d4c2430ba603b413640e7807a07a40d440e581ce03942e94e01821a18340874dbf8c1636fa6ffc5c50ba20faa1eec3d507ba174a65bcdff1956079c65b4dff83c6079466141a9830e06a26feccc705ca33426fdc56d0ad61472100c18d040137d60278df49bf3078c13d4df7862a15626fac1cf00560b6a6f9c49f1be3168c1cf474380a20be404045ad8b6216b42d5853b09c21d0c3b987388d231dc43484def83d2013c0c381ce80030034001800100c60b3432f86e58ede1b926f6c62b0be60a6c31f4deb8eb21da43654de980ea10626f3c3a307f20f426f2c58d06ed1b1e3bb86c69bc718ac11e85f30512373c31c4de19baa12426efc7770e3d196632c87789b83370421e4dcb895e177c2b28dca9bbb1c3c1d282b50cba1bdc1df4ddb896a13426ecc60d0ba5375e09c82889bab1dd438f4dd38c660ea4238831b0869374631983a908e20c6c21e4dcf8ef21b263b986c89b9b08dc1404dcb833a131a6e4c13903f2109c2d982889b8f1dcc3a14dc58c5a04e414247758eee1dd26e1c447077d37061d783b1005936fe25b8587039213b228dc6070c89146628c807f0a35) (ReplayFast.packedGroup 6 0xd541ac835b05820b1419f833d06763dc426685590bfe174c1f7819101d604b4016809702a10b4e1f38bff0026332c1718cc705da0b4c664468f86ba2d521f3c5c30ba2004c66582e9198a0b8c66382f119a20f9c0768dc909ca09ac08a4679873e142416143e18026332c1748cc505c6331c15282ed19920b741c582c08373017c03081a30cf203fa009c06105ba04bc0988bff19722eac00983e119920b8417382ef198e33146688dc905ae139426d8ca504be0b1425e84cf193209340c181a303721a6434746798d2e1a0a1f0c4a9025e2ffc1f080130c4e0fca1f0cdfd05a70d6416943d78cda19e2009c07508223dbc20a812f17fe04c45d580d9197201ec7b98cc507ae33240098dfd07b60b4e1ae8ccf02ea2d52009c38d078a017c03082dd1ee214842918cc709b612f42678c99049a03e433d86810dca1a54169801303450f5e1888f73198a10540978bff00ce01bc03d82dd145628b417082ef198e33441eb83e107b60a9416c8ccf1ed237ec29085d30afe394c2ac8093032200b40778f7582d631427b9c41500f60b7417582df05ce33446638cc91ee30b641c685209edf0b747b88f6f1be233227b7c2dd05c20b9c7b78cc69ee30b746688dfd05d63dbe16a82c1198902c604280b09edb05d45ff4f6b8c4e14827b4c4cd058909be2e785c104dd18e631785a70e8a1b343be86388b4f169c2d88f679c2e373c1404f658c0209aa71ec03f1c793d8e26782c89ec302240564f5f87520fba7aec3a70746248a7adc5eb07fa11541e84f598cd21d8a1c3c033006e00d45dc41bb83ae06ea1c0c38100ba0e1a533c2ed15751cfe5588a6709ba2b0a283c6670e7e141a7abccb31aba123c6ac4dc985e637227aac71d0ef53d4e1d183c09ea316140e384ec9e9f15ec31f4f4d82ce2d52577c24d15dd3c762b18f1c9e9719c43404f4986160cca204ce3b08113d1e2f3863a88131c2c2044f4587fa0fe449e4f438be218ea7a0c0e9021d3cfe2d4853108493cf611a82649b8b07e46e24f2f8e321c5c727877f1e5d1da62bd87689e77161430482d909cd3ce618285229e6f06742ef84c29e6b0a6c3934f338ef21b243ae4f3182723cbe14a863d0c7614cc2d582889e5b0a742bd863c8c4318842734f2b852231da794c5e90eb13c9e12081cc9e4b0a440fc875c9c6f054c71b4f2382720a1a790c19d049d3c7e1d284269e3b0ad42634f1b8d5e1b0413f4f1987160c44771c5851dc53b462f18ed09e2f14d42124f15811200b2789c58b0c893c462fe84ec9e1f0414786c3fb07a53c2e1fd83be9e1314e42144f0789de13a2782c139051214e47234f0383e61972780c15302ae30c277fc07f00f6108277ec1050bf2105e1d184169df704bc0894ef98a5a18da77bc5890c893bd603a839e9de70c6c21a4b8f988e056c5c74ec587463b12778c14908793bbe33e86609ddb01d42104eeb8ada0b12774c1f7046e0a1a773c61b0e3a1b2a379c315089a10ea124c6f90e3a1d641e082490c350e1617781e70de60e12772c7170efe18ea768c5fd1da13b8e16c836c9dc30aa41604edf9b9e18ea76ec157092538b671683d29db71dd421285310c6d1bee15a85630bba0e8c1df86fb0dee39e436f84c107a23b6627782cb09cd3b462858ed09daf1c5c2134ed189ce13ac29e85870e823b440e54ed589de0fdc30b4ed38316069a768c18709a53b3e37586fa9d9b1c1436b4ecb8b06180c27684e703d6148a764ce2508493b1e15b86d300c53b161fd83d09d8702541b846ff8dfe1d8a760c4ef0c2d3afe3158295046e18fc75ec7570ef13aee15a8e089d73024405b45d78bae13cc30c4eb78d62199a759c4f31baf158c6eb4e09888a38243964e9d8ef238943964dc3856a0fe41d185dd1b853a5608386870cbd39de1c5831106d91d26221830b0e91386e2218e1a9cdb08dc1444e55898239261df86fd0e65384e18d8e129c47100422084909c370c2c2124e13889610d2706c1e31c0938261df86f90e2537ce2ec84010c2d08c633386b10461378e23483a90869375e15a84c09b9b0ff430b436f8a960dba6e4c2a505b5370638b84248eef0fec30b472d86161cb23b9c0491d651dc60188e6c8edf18bc72a47698c5638223b3c2911b91025602580948d53089435447618c66370210ac57b04291d7e1808df28ebb18bc6eb475b851e378a3aac62b1d391d4e3178dcc8ea312c473b47498c5a39223a3c5751c251cde1458e0c8e4f18ac393472d8c5a386a260c4af098103e601980f889bf12c426f41a1806a06820d1c0350345067e01a819e857300dc15c42b7806e0ada15dc0370575029601880a4814300c405040a38062028a053c031014d041e022810681fb00cc07e40b1808602c20dbc047036d06e602381b8836b011c0da40ff806603fa0ddc047037503ee01980fa859f012416742cd80920b32169c04905a50b4602482d08c7718ac31d44e189621382394c7730e5919a63bb86688dff1ddc39b46df8eee1bfa35cc7770d711b763a486de8d3b1d2434e46958e921a52338c7490ce11b563af86dc8d131d7c344467f8ebe19fa353c6d50d4d0a8e39482a28e0b1ca438246fd8e521bf2376c7290dd91d163a987448e5f1d4c3a8471d8ed21d9a35ac7690d691be63b486f88dc71da439746d38da61b8a37ac6d30de91ba636986e88bf71c742fd473f8e3a)) (q (ReplayFast.packedGroup 6 0x2af27d4c6c70d6528265428a81065226a24e7ca0d141209344e74fa7897e28ba7d2c2e50ee127ce024804513e53e467d18a3d1f2228ea7d1cfa3091e123455e4fa39572122c55b4fa18a7210aa7cfc4b5097607b40d54e558ac60ad472a4f9d86fa0ad45514f9b945e0eec51d4f9988aa0e9c2134f97896a12e41624f95896e12e41ed82da9f270cec17d82c29f23122451b4f8780763e1a7c7ca5d13ce09345464f8d85f6034c19f839e855f034c1574f8b9d6e08aa7c4ca29144209344e84f8781c6022c70f4f85896a12dc03e807b0a393e0e09f813d00593e062b985e71c2d380e70184069eff199c3628df89efb14f42a282209ef7063c12248198c2a12fc40c4f79854a0b12700c0eb0229099e70082670219381e0968e069eef061c0d34f5b874e3d6a7bac4d903da376a28ac54d0a8a14542d246218bfa18842e944cf8802179c26784928e870ad43a14f73862a10d27b8c7630c353dbe300826c9edb0b6479d8f6307ea13b473381eb004e072a7b5c4730c8937566ea85949ed30ea41f54f6385b218241f54e8b8be23a2a735c6631cd5394e3bd871d0c2d37f672787811c2d1ab6062822b014219b43564dfb9c2e14cc14043b58d6a1c743ac8251076a186a6eac71d0e9d28ae7aa8e168ebf3b8416082a507d51d3673c87148e87130419786b18dda1cca34dc1ed035d1a4e68b83b91a291a3e381872309211a162b9855f0cf30df42ca467783ee0a02339c1870395187e394874c8b3f1ca43b244e58b8618a2267cdd50c6d0f9e428884b0882213a076c24d033d03ae07680eb0ba50f8628e8f110a450d4e1a9854306950f5e07c827b073b1b14341426985be0a8407d8269056d0e660618031024203fc34086711c76000c051437586060e7c2d0859f0ab10dbe1b7837486b7160c3224339856e1b4c33a42d380f6107a157c343073d09c629e854b069d09a63698684837313c44ae419185ca198a06ac60b0b0e072427440af86720d142ac405784e217141344013802632b202ac311069d004e06a8cc705c2332402a8af105be331419f80d300ae0b4c665875f015e035466382e11992015457882df198a0cfc069805705a6332c00982dd0322013471e82c90a2e02c20c8c2dd05a6332c02a8af100ae035466382df198a0b84664833f0322004c05841918c3e3b841fa40d585a6332c05783e307b60154578814717fe3dd466740af80aa2bc402b82d31996004c16e86270839017e0678f6080af0b746688dfd05de0bac6648cc5067e06e202ac2d31996004c16e805519a237f417782eb1992331415282c100ae017c347405580aa326401e82d31996004c16e81ed032233147b180d5003e0a9405780808323015464c81ed007a0b4c665801305be0b9c6638cc90e8603445aa862705be331c1698ccb00260b7402f841c81ab133c16240a581de174a030c0d901f5017e1698ccb07b60f8c7b68cce80af0e2c20c405586b6331402f8bab040e01741cc835b198a035410380a500be2eac0c881eb194a060c009805700aa0184337866b0d260684157810101ae038c00a808718a10e6605080a7010e0cb4628814519990d6e06a8207014a017c5d5819103d632940c1801306b600a4080435b80ba018416e835a832300ec00982dd0e860204663804f05be329466281830321017e103805f00ba0e74005800f014219bc33f839901f10e7610382b10733093465c42b180be0174030819f0d2e1a0c339822d81f20024050419180ba018416e804b003e2d541628085097a0f8206acdfd19a20bac66282a505de33240ca82d31996004c16e82c5058215b426985e3016312a421040a5832a0b4c665801305ba02946688dfd05de0bac6648cc5054a0b14160856d073a134c2f18420814b029466282e7199203445aa8085040e017406a8077014a33141738cc901a22d54058800f05be331c103806105ba068425e82b1045a136c2728191194908b603b83990a3902c604282df198e081c02e8061014219bc339866b0d261ac433b822d034206040c18ca509ca073410680b0845b0b7c663805d00ae015403082dd097a0abc00a81810306329427281cd0a3a08342c7822c87030f1420c40a5840e017403082dd014a002c0428b5501a233241708cc7054a0d6e16282c1097a0c8c0d086930cde029a052c0a505a6332c00982dd058a0b2415280af998e0b84664839d06b5029603b820705a6332c02e806105ba12f40578323014a19bc33a86930dea06840c18ca507ae11ec1ce8cc905c20e04663858f09ca3daa057c2dd05820a9466380af05c22d540688cc884cf099c2e943e183420356349866f014102be04e80af01aa0e5c1ebc2d31996004c16e835b8c4e10821aac0db01f50b4e1718cc700a20ba466282ed19920bc4668801300ba0d745aa82d306460cfc1c78af11c7a02140f581ed194a3264656820f040e02c41eb80a485a70b8c66382e9198a0b740dcc2a50581064602e8061041e02140db80a50cda1a6a009c2dd0026332c17182e9198e331415282c50026332c1768cc905c6331c1ac835d199e2d547b6801319960b8c66382f119a206442728ca505d233142678c99030612f41768cc905ba01d415283e10cf20cec666812d19722eac12683b903710646169801319960ba466282e3198e0a941768cc905e23344033806f00f60b745158a2d1b92) (q (ReplayFast.packedGroup 6 0xb2284fc03f007a13626efcddf0e5942762778f3a9d770e9475d4f0d87463c3284dc50901a93ca62588f28a133153c2e94439889610e284bc58509cd42561d19066a12714dc2d88280a12315b41a6508f821e09b2272c5bb09c924c64988a968bfb17f4273508d8b7a1714314508b8ada4052844c04f00a213b2827c571209d0ed62f682350769421e5e681590e5913862b884f50bd21382842c56d1bb5420e06d80f8a10300cc01b83c2a0ff13d42f48618a0fb15b426a507b89de18a2833c4b120cd10e618d846b08713a26014802b1d1107fe0ff81fd0059411e2ee855f208e375a83cc7050d9d3d261dd8cec8d631ac47a45077877e1bf436b50758752174a7a4c4451e913b2601582bf1d91090e121802c8eef17643bb4d758b1a0c6c235843703fa35d281dc5d920753c2e1d18f0aa0cb17648324e418b1a3902839c1c904d541c66d78329164141be2c6836c8eef17ac3bb506d80fa01ec291461f8c3e1652810d021179941ae365842b20d314d43ac50678bea1d62783c6ab0e5e08442cb81b11e0d419625885e92065418e2c1860309d1412e31787130e321d64727853705110ed62ec83b49ad30bf41604bcd888a412a5e3cd69178e2f32708c62f027211141858e10832707f40e28192a0c30db41a5c35305e60d2a81ad0350281417e2c5851aa0bb058c5b64f0d8bd63c3282dc0290281416605281409bef15ac6fb4e119c22412a82bc3fb12d14156602817516b535a65e683b9077a35a25aecb5d180e05d46794bc7978e0edc5e5505382a63082828c1631665318e6318caaa09f13d42cb4c6398c605646a3498b9332262c2798990a09b13ec4c9504b874a0c2c215504984ca1ae43b150478c3e165a822c6690e55152e29e854b06910a9e15382c6a08715d42cb50418a1617f4274503f854e0b0281ec5e30a163b44269c4d309ae0bcc152856d058140ee2f583fb0c3540e60988100a06f13c44cb50298b1a0872761c54d0aa2155c7614d75a05210d25e6cd75179a0eec6b54f759eea14846ed5035804a0eca819c62d074a1d5a764c4d91eea069a230ce8b074e11847648778a06313bc2cb502f889610de8168f83086e10e41d88321005940b61d7831f086940ae25b87df1c3d40a62e68558a04f07cc7524fd18b0e072410e476f88ca04e431e863b0a6614c42d4876e8cef08dc33b490d89f624327e3c2750bda1862344c1190d113f0e16f8fd08c4312dc31043d782460f5a787c5f91e1d1d9e31787669bfb17cc6fe4f6182363f0a2d3c52d0b4d38261d28e089d77177475d46a98aea1aa207fc12301fd175e0918fc681db077c07644b38bd2175a151c4b30545033e0678f609fb304b47ec4f518c163d423a8c5ef0ea11cde31787369f6b033c7da467383d219ca7bcc2f31ef1409617e8f9686b7180c1ad4dfd851e37f470740fb824a03ea811cfe509cd40863688286a03f182c276501d860a108280dc2c3004a02b280cc7570d76098a80bc2c11ff20b12275c60909d540562f184d2a02716341b846d5806e1b543318007056d40462a6855706ed03fe12680fe9d973b2c28c500f8bfe0fd204cc099012e1562111c57f062215ac2ac421b8446153410d42138aea084a806c4b10ae21972805c99d132e233c440898f2013142c06a50078f0218f2775ceeb069d0d2e1a5834f0ada3de2802c57d09cd018608c8060a00738ec385840aa0030b047f282a706d93ffe0658e6a9ffb0d5416d40a581e202927fdc0850176028a7fcc56d09a53fde0c181b49feb0bdc0404ff3809239aa7f8c32301453fbe311861d01d53fb60438fe28b4316842914feb849a09fa7f4c2a105993f9e17f82c49fcb0a9417982c09fc7031c19480a29fc3021c0514fdf8c0a11dc77b4fdd8a860dda7edc0eb021d3f66070810e832301240c84fd7803200740404fd5802e006c0404fd3873a03fa7e8c04905423b1a6f8c303094e37c21aac58509d1023e0908354811b023404785588d130364344810704aa09127e7c1e91eed199601986649f9b04bc7a04f61868a3d827e5c35706c61562373c30109520e7a36dc2df05420b3415b86db0dcd3f261b7831106da09c47dac58d1f69397672e89789f8f036c12680f89ce300ac16b81cc91ff076447f44078cce1b1413d40fb81f639c42034fc581d2399a7e1c1df04b609ea6f4c0791bd13f0618d843a9f7f008c05b4739879e2802394c7290e713ef64d8848f13652a4654b848f15213eee0488e1e942b285c2478a1484df0134027826e925b123c54449138b2628da487c9d1024a28ea486c4f5125923fe12c827a913b0c04210489b896e226c47f82b5122613c4487489b89f613cc48682b51269226625a84b71132227427a889a9f673ecc55682e715753ee6094812113c13ede0678fb5811202da4b0c0c312af021c05048a9826210820dcc4b5096e25840dc8956914b22a44524fb385de0bac5514fb19f621982116c6630cc219bc33e822c9f6319f407f4faf868e0b1a7d6c93712ae13d44aa4a7d8a8e153c1b64a6b9576123c5614a5f94be29f40eb8a6a94bf07940ed8a5e9f2b0bdc7ca49dd93c2123c4ee495b81b639ca4a9cab90b2629e249bc4b5096e254c4ae84fb12b524c64ec83bb151d23fe25a84b7127a23f649884f1126d23be48088ff09e623f2454c4f1115123ae47588e509e223ba7d5ca8b0c2a) (ReplayFast.packedGroup 6 0xcc235cc5651e6e067474144e78c06139a29bc3b510b511ce38987190eb2393c29b8286834311cc30787370c9a10ec1f98eb30876100423985d90bda08f4448828d04ea186c3b287630d921ae433b81a104c93ace317845d1d99394622e8883820a311a199cecf06650a2614682888e6f11cc07d8969051a041481d88ae88e73c648628eb30c963c6475984730c0a3c4c2ec85ed04aa193421d8401110639441be855f1eb240cc2f6823d114e21e413a828b0c361d943b1876d0d921ae432d873704ca05ac2484e519e323acc23983a91ee6095443686ff1ca1220e2f6887b115609d430d87650d92220a759d0e10ca610ec20085d901f617b4457885b04ea0a3477386768b3f13cc759859f1be53bb603c8eeca1c7111c48b50e1a1ca3c64870843b21c603ec2f68255122e157c1be8f592066265a872d0c91e31438e07d899aa1c3412478c4f598ae213d47ac50218ae2165237fc5ed09ea438c37f8df29e333f7c78c4fa18c9a10ea7accdd51be53c6607d8f1912f2194c21d85d90bda0e947ac4f1981f625e42ec85ed074a3c6421d8f5988820a347d04e87847a3a1a78cc0fb047a3c6448b885b03ee04e48104f1981f608f44cd88af04ea3d6478c8996a15f07e41404f598bb23d62161c609215d0a9615282c284c71b247128262a19b0ff448d50b78afe0dc2855c37d0abe16627e3c5730b293bbe4248447109519e62b986789ca340cc4884e4186220d426fdc57d21551dbe18d843c8ebb18cc72046978616110c72346838bb63f1a1dac62f03ee15843a24263885a14e43ae4251888a1fa20d0c1051099060e082894a81f703ec147823d0bda37ec38e86bd0d6a3d9c1da884104ea176c7e38251049e099413181db03061a0c030418383060682259c3fd092103ee07d8e851c9e1e0422f8e50850b0a146e7876e8793119c4a541b78aae087a07eceef01f903ee1da888f0bb603ea0d0c69f0d2e06dc25981a081f717b4147823d0b6a37ec38e86bd0d6a0ed413a8fc704a2186c13280d905e20f2407d50af85b20fd26fec57f0ad642ba1dac5ed0bb20a3c11e85b507460e941da88951122095442081f71bfa15dc81988a6a0ef07dc83b507f86ce156283bc5731bf941ae25782b520ed3c662368f18a0c702a418b834ea07717b413a823520751d4627a8750822304b408850498896374a79ec2751e793e8611e862d0272412c8358fa0a077412481d43d18afa0f4280cc2d505553d66832876520fd220e85b87368b4f43347c043b584ea0a3c11e85e70c5e37ec2d383b48eb707dc6fe443b887623043ad828d11c11d6e4709019110618bc30790e70bda3d644c1875b129e0fcc831877b08ce39423adc43b20663d644c190e712fa15dc42881f7216e1d6a831c5d921c940ce1d484711f8a37427acd0e7110618bc307864b12fe3d644be835b08a611cc4a783f31d993d6631784b109ea3d647ef894e910710ec11e823711053e867d08288a033439c80c90e912da23841d285ed0bb216d44c15019a1ce17b475385d90c9643a44b688e112fe225c8708275074a17b42ec903320321d940d88fc720fe13bc831897ca1c312c44be835b08a64382875c1f70eb943a611e88e0a1cf10ec46050e587460fec54a87589d6717647594fc58c120b647b18fc507e9438e0d984e0a1c30a3411e862f074a04e4825842d1e1f14e429a8deb0eb93b3611e83fb074617b42ec828d1e1e2a54766504b851a08f409c904aa1bf179c71a4f178c5a18dc3bd8f170ef13d662ec83a31eb143761488752a12f182c84b4e17853a385a7d4c23703ee06741438fa904a5436e14a8676a1b315f430583d0a1270a5484986770a5a37aa849c29508ce424c3bc863ea1af08dc2f38f67852615ec0fc8f66a1ab1d643898424a1a70a1c868c6c70e55433e09c862f1e4a412c3659069085943363bc86c90ced43062c086330ad60c5221dc43b2182260c14a88e08877238444b90c11306179c21d87790d92432e33b88508877260c70b843b130618ec714846712fa38bc4a750c9889a374a7b9c44d1ee5070e0e1826a863f1744121831f08790afe15f82aa864304fc190843ca18f0ea418d84711de13b5679d8ed51ec5431621f8dd289c715dc271508f80f6423a6ffc5e909c213d40d884df0c2e09ac16583f71bfd3dfe0f18f7ea183430476cc60721710f462f583fb07461c0c38e83d11db21dda860cfdf2182183c1f98ea70bb225b4470889710ea253c1d2823705223c941fd85eb152a37aa860cfdf20be4304861c1c91b7e0da410d50c18bb23a9c4b6885111c2225c4a7897d074a07dc11b90670d963c8a85fc6c71e4537161488dc48487090412150bd81a23ae285dc2fb06d93bc67788434a17311d477b4f6b8c0a3daa85bc1351ba13a7674e863aa16b32b460c815b16d9408e2be90228cb3196439650b38a123cea811c5092046376a858c13908ca3cbc213494788ce251a78bc7591c4a3c5a857c38d0b4916d631585b4a12718bc3649092887715ec43a41ff8cae07fc21d4e7b8c1639ea6fdc6cb1bf516d62d385b50eb2393c6fdc77b1bf5169e29b85a6a15b11d482f5093a1261d5a855c5090b490c5618a844d0de6195c0ffc3af076207fc2ac50a98ad60e3402a50a78da23c7a852c38d06220d32851c1391799355e2468d5689cf160c2734f598bd63d643bb50a185fa)))) (q (q (ReplayFast.packedGroup 6 0x140078e590cc200e434889ad040e067a06ec0ff119a03fc551887f1502048c01985c10a8e14fc2dc8e3b00922a8406e82f705f22a9455686290c2a29cc2d285931331037601980ff154621fc54081231c76010c4e180491542250c1b48aa51556120c0238a631502048c4cf84ad096a039c52880dd02fe28ba43fc2dd05da0b8443f8aa491e72a0425a84bb11e503fe07f8a2e91e70934159c1ad14a1068e0f18a7281ff23cc54740df8eca185a06ec68d0d821a2c348867d024600cc0ef824d01fe03e413f827b000a003c06f80dd0bda1764331819f034619a42b2872b056523ce0b2816115560d844e148e982922a9a466caa31117032c517487f92862a82423c0bd01922702137c4f309e226620e8c8cd02a605544dd41b384de06cc4798297051a21ac4df84b711da222c25a88e9108e07440ce827510fe24ca474c28d11d126fe2a38551096e37bc10e41d1908e12d447484bb035a07444454933949a297412c85f7149123de25a84b70ca2194c28c48f384de233a0d9c26f119e06cc45748cd93d6059c4df41b3836623e243fc8f709e223ca071c03b097612e404880e3005906ce0d984b5097606b443f8a6f14fe293c680814b028626ac5078207010e1ab243fc4b5131e434442d45f7896e12ec0f581ce83a3067452641b3896e12ec137820d03a217dc0d98a608bef17dc25b88ec8bef21fc11e84b7215e1b3439e85f7132d21fe43f864f119921fe25b84bb04de08340e88a61041a09bc25b887f034224ca479c64f11e526568858944919b45044cd487f932a23340d9887e9467294c5574a23944628ca533ca6705e20bbc55b4a6794ce2b0a532c4b509723e4a529cabb09ba2992511ca2309ba29124d0caa1097e294a49dc9ad13660eec4d04933896a12dc49d8932a28312d425b8e3c9f373e6c4e8513f9f3a29124eac9d514ed396e2a3854f1cb5434639b90d10ced269652a89a50652294289ec9ad06562a8a89cc4b509723e5c163844f1f7527a64d18a25040e28824dec9e9137a056c502512f860a147a137c8af10b644dc13784b5131e44e439b8a210e561b1c89a88f8a06f29b452682071351292e0ef81e3149529fe5278a7f049a27627d3c5c10b72168c31441bf837e07ba4a1c4b709720f8c16d493b927613cc4a1426f84de12d44c784b7132e13cc327899c9f3b3e9c5104f85888625e2137c4b5096e266c1378e3da06e263a137c26f115e17042e784b504d6039c89c8a5c84df17042e7826b225e3e1425b84b50a3209bc4cd854f0a7e07ac328851d1c7a263c4c18303128a3e741a68916a27708944405139931e067442d5137896a12ec0d65135846e19dc0fb8157050d02a62a7853f015144ae25d84b9225544ce1268a58a263032471c49af955e2a8419489ae93ab27541dd8a72a25f12d425b912d80f201dc28e512b9f06195a4a9c953158d244e522891314493eee2a784b50a7e12e417d834f058d3ad60f18eb49cb303a47dd46a98b0a1aa2495c981087624aa710c3011cb1138e7228e2109c5327e64f8cb3040e2be2894c43b1301400617f90009ee3179c22b84410bb2440c76d8f70a24f11642144dd9848637627eec53d1fb9426618d9098a24b16241888376a24701ac03384189c7f15fc028804b062238fa890c06700d6108288fc5830c06422288ec2f706020db288dccf709ba338288cc50d0bf9167e2f4859ea22f013402883f4a22b183412085d29feb01447fa4fc58bba111c8354e0f87523f122bcc7790d921dec35a877d0d4a39e42b281f7046e177c0ce87371c1e0824127910704a6131c17581e51d1908462bc8210a2270e4425550f382aa2e0284cc58906ed0bd617a82da9e271814789443d8c66426421e45b5874617c42da501f8bde18fa743c1c7203d02a605483509cff034c6f8451f896e12d428f421185163a1c0d98e7f042142761038c0c8117022c0164ee59dca10a283ac63320e91aa616c901e89db06c484e86a889d313b487984e8a2232d6c0b98c048983130445d45019192068447844c18342236a159c2b30a021302887c3a7027210b26e6c5eb1b9944362bc84de869b0d240a7834c9d8b17ac762510b91f206844674de38896378a884c8df01f622fa883c20b018a082276dce311db5441646480fb11e11da61498768a207100421d42d585aa0db276ac46d1da938e6093817f1c7209ea3b4c1f90ed12e4e6c881611725440643880d5117543fe22f8f2c9ea70fe47a950fd85860b647718f51021638aa87dc3a5056a11141e146b1856a1ac475946958d2a1b0a87cc3f912c943de3bc90f58ae618f26fbc5811bed385e2bd8e169dab17542dd8ed4a1e70be40f685229edb16147b650738b7a16dc83950f185aa0fd2709c46b1c2524f62c085a4926b0f7c1f9492f9ef20dc2486c92f127a13cc49a48fd921a23f2877c4f509e22632876d0df06fa3782874c72d0e9a3aca873c58906d9439617b82daa1c317fc31450c581324162852c0e9207702440a0503388b617c471a475d83fa1d7279bc2350bc21d5a78ec4570cb13c6623c836c9dcf044c08685ff01d503f609280db01f93b3e6eb82b50d613b36188838d06911d161858744850b0a541424ec98ada3b226fbc6331bed37ee2b48dfa9d67177478e44e38bde138a741c56b2149375e2ee8dd68e6f159479b42498bb60922198c30b0886) (q (ReplayFast.packedGroup 6 0x4361c085230032005c0868475028104363f0806f0032005c82f8141021a0c6c3d283e90c0a1f4c1fe87888f4b01bc039841d1bc61082302d05f0c0a1e2632687d68c0b1e940378019021a0fa472887d28a470e0441888470032005c856814087d318147af43819062192c41687e71f421f9c037806d007200fc038807307d21c4c1c085210a46211c82f82f31b7e42b41ac8801074a1cb422084250f9e0c2484843818fce0fa4391806f00e611ec2108401007600fc1c084fb17c2368464883bd108e01bc036807100e60bcc76e8d8e870300f401f884701aa0e042ad856109aa1e221c0c07100e6209440e85e91eb20e041be87ce87d31f9c38e881107d2211e3d481a10f7520462f484f51be50fa62ec83e909de035441243e9a0be37344128dbf0392015c1f487f48e871ea43d08275106110d62ee8e54870300f401f856d213e13542f1852085e70bcc04083810e860c6c6f183811fae0bcc0408743021e112c229831b086a1fe62e885c304d91dce15a8dca8e871d0c22f880a8e87114c82f831b102211743fc83a91de10e06179808110021194229905f10690bce028804b08a616348088ea8859b0a8403186e907020b32152c2f305491a760f191308bef158c3a142dd85ee052c17b82dd028e003c0e88a0485bb0bdc4998039097612e416e42f785ee03140078a2485ef003c4d141b99ba639a2007c0c911aa211c0658a75001e057c1b08a7a801f27b400783611416056453d4145896a12dc0a240e3896a12dc07141458b460bda06ec0c3011e3d2c7f0409d85ca38ea002c005204a001434e8005037212d425c80dd013a05147d789b8868f036c3324145800a06e406e809d0b8216e431488e914ca12d425c82c7068e26cc4d889a90c2a123c227898081bb12d425d81d301ba079c0f081ab149903760e984b509762a340ef81ab14b902760a288e90ee600140dc8a6514ce027447480c30062001425a8f791fe62ad204ec0050372299404e814511d2030c018877314ce17dc7f98a82813b051447480c3006217042dc86290ee600140dc84b50972027444589e1058e3de41918ab1032219bc06e488b8c2a260400284b50972113c163409d828a23a404e85c10b7218a43b980050372299453385f71116185489c8980911723ac558414591d21dcc00281b914ca299c25a8a6b028a27744458a8911d63de455848eb83ce23a40618031000a01240c8866f0062198433e84b5097612e47cb82c700fe0c8c051800901f206ac899488b91d200140dc8a6514d605144ee80c3006217042dc86290ee6299c01f85cd096e123c542861503ce23ac4798aaf00920644330866f0cfa247c1fc888b1f2e271c035807f1cb224dc1f88a3312b9247e2a3854f00c227d40268e5906e123ce2fb800491d723a400281b914ca030c50a88eb0bee2aba475c087006212d425c81910cde267a0a2c8e9018600c43b980050372299425a84b9058e3de41918145142a021c051866f11d60644558848f155d23ae47581e71259147625a84b70a3e3e9c28e40dd81463fec04389c901ba285a475c1e7150921fe25a84b709f613d440a419f809a067a0dcc005096a12e47f3800510fe06e246ac0c90186269a348c3cf1c0512b63488ab2837306e42564773825219ee0938a88895b12d42a780050a8e24ba0dcc8e9000a00fc25a84bb009644ac2fb8f9700fe25540d5867b1cb223cc2dc85c10c523e8c25a84b7135a273c0dc88fd095a1dcc469c92709e624923b9c5470a7e12ac23781b30b4a234c142891e895b248409c88d4837317042dc86291f46151c25684b50a7e12dc2f091290956114c236846f036618ac2d28773137626640dc8573074617c431b877b0eb208dc47549bb93763eaa3b9cfb9156e29dc4f08ab1019607942c980330ee526ee30a83b913ad26b62a3853f0b4a2262479ca6715862b1c5468a1f156a2aec4f38a5d1f1e012406580330772077c07e467b8096001401f853f0cf6418c70f85cf1f2e3eec2e688f292ab00142a784b50a7e12e4163814b069d24de2e085cf096e12ec13681ce8e732b0c39c8ab4914b285c50f86151419228e0dc893709ea13cc4aa4899896e2264452826f09f6228a474c005096a12e47f388e8933f3fc41634943819a2892499c5cd0b9e23ce0a380f291d32914514887f0b8216e48128a3b0c5218542a3853f122616944cc48a5896e229444c48cd8ce20282445c4b509720ee41638ab906460d1c7fd89b090ff0bec7cb469d896a12e47f34691957a0f3c4fc467b896a12e416345f7896a3de2007c04d01d2003a17bc6270a31068e17b8942800b00144ed8e0703450be62e085cd009a01441f841a3834627c217ac97d127211044b941a3834628ba16ec04b1e290ace180841e834700144ed815302b6284c06e89c2833f038470f40ff8d3a1b0a071c5a30a31037602580e2811712dc25c82f4800b00140d18a80800b03fc5408123000a27c406c88f301f2233406c804515462a040918033096e12e433d86810d0e38ec16e8fb305c22a8416d83c5020e095412f85f714c5001607f8aa31502048c019804d10fe0374340888b000a270c02186610cda44dc528824d0bae03e450980d7001e26b47fd913d11d1003e25d84b90072022a002c4b509760acc06e868114e603fc551888b10fe01345408123006609342eb80f91426) (ReplayFast.packedGroup 6 0x3a7464681691889007e00f806b05820c2c3df87e90272391c63f87170efe0ad440f84d109d638d4417467982723cbc72343e98f5e04e48588f2f1e120fa2332c66500a2012c18883710b0a15bc8098e3f1ba620e41b784530cf21ffc3ca8991053a1d543bc8e250d921d9c3da46798cf21df4722863d053a1e4a33cc6790ffa1f7c1d290b10f6519e6349867910051a4e3c8829d0f221cbc35580510f0a158411287471aaa165e26e85968cf30e9485887be8ccb203c6e985d5900611043f445c582c205cc6014269877a036408c82688b5b2be4673832919ad13ae028804f0be217bc3fb88270a1613aa2ccc129024e186a2becae1065630e22bcc051009a0ea4807455b82c2057459f44b3809e013402b4499891233a224bc38b1cee0dbc7da827088d31cb43a68dd6880b0dac83f43e9852a16a42d98f330c750c9617380370196049c33042138c0218a2104c0571e4e09b2102c37d0e921154718871f096501ce2b081f3044a0822037c0170b8a174488b9019005901b62c3900920823f3c81e403b806e0ca41738ec68073089481340178072005c41a402f8d8e437200bc02f0076005a017c205105900660b0817317f5005e017806f0032005c039879700da3f7c3fa864910621d0c303864d2172202c20f880102821eec1fe81391e5501b6102882d0f42005c017806d016e1e5c2ba8589064a114c237847508ee202c40087f5074e192441885db07fa17ac30d876b0eca1d8c3b686ab0e5e389436f865b1c363d6c1e987cf05960c441b883790b321254295815b02ba084a192c589005e1e5c324835b0a3620c432688250f52202c37f87e685e7093464b4211a2061992102c64b007220d201fc1f9042100f62ef8f20807300fc01c82f3007a33ec14987ba807f0fa4416803b88d20bca01cc3e9105a0bcc234803907d20bcc31a803b106219542f3803f080a1d2a01fc4990bce0fa441682f30af618ac01f85970b3213bc4088205092e1f3c19483250f1a29c4781449987d220b42b0878c892f12643f385d50ec61bdc2cb859909de13d410288250f9e0ca41958f0b1daa1fd201dc3e9105a0bcc2bd86511016125c3a5803b103a178c24cc03d007e427c26b855b2061125e179877521fd00ee2ae87e7101601bc01f80730b2e13bc27884bf104a3cec3fa841907f2354a01cc3e9105a0bcc01d846900722c1c12687a0807700ec01c8ad708d308943c643e985e61e8432788310bce0fa43dd44058eea385a1f4c2371ecd0bce0178796840b00f401f907c832f179c30d410d8afa4462038c5e309ad00be3dd83e90f52065c3d087830c1e0434017803d007e1e34328864f101620b42b0840500e21df42bc872f103a135c10284ef0cf21f3a038c1970c9e20b4038806f00da01cc179810d052a43d2202c78d032e1e84038806f00da01cc17987830c1e043401785e320e6207441285790bde15dc14a863e88071df43978fc687d30fa40cb864f10590fa63c690770219081601e803f0ada13620ccc5730b2d065e3c68831032e1f3c3f387bb0f420434037806d00e201cc42382f303321de436490da833300e401f90df1d0620b20cbc06f00da00ec01f807100e61f9c418849705e6126434983fb0fea11b40cb8801089606641db83b917b5066601d803f17c60eec6d1419790621f9c3498405080611a4038806f00da01cc24b82f307d2176408683a506161cb438987170efe437c416878d0ace027c10287a10f1a09543c1810d0c560834017803d007e06740cc8197103a197c2b4909b0d32135441281b509de15dc2d68f288d2701c4037806d00e6125c17983e90fce20c42ec810d0c561a4c40083a50e5a111475d87130e2e207437c877f0782437c416909b0f4220941258f288d271264234807100de01b4039849705e600fc349832d06561f4c6cf84a11b2d1f4e254849f1b351a4e24c846900e201bc0368073092e0bcc1f4878d040e112c349841d08da357a349c039007e36e46ce84a120e11266234806f00e60fa441887e70842440c3c68207021a12646a6446980de01cc41887e7021a00e4234842122062c4424cc2950f7511a6038806f00da01cc24b82f310621f9c01d8039007e11a41fd87f508da2b6c1dd8b1888d301c4037806d00e6125c17987e71062176401c803f09322c5c58c8e09083a11a4400449980e201bc0368073092e0bcc3f3803b007212643498445077a200456c8adb08d21072349c06f007201cc5928b2108da107224cc039094a126c59144978fce211c41843e990621f9c42388310fce0c8c086806f00da00f401f807100e60bcc1f484972252108488184470932345487682b5065220b440e8d1d0ad237c426a449780e201bc036807305e600f401f84970fa6126601d803d09320cb45de83bb1a45126601d803d007e1a4c5dc449780e201bc036807305e600f401f84970936346224bc497007600f4194888b093234741dd8bba911700ec01e8d2507762efa24bc03d007e125c2518d19065234821f4c06f007600e401e803f00e62b5457f8b0507760ef458083e91605204640e84fb10591f860228e948faf16a471a47d38fa6345c6938329093a347a3e9c03d007e0cb41958d19093a344a3d2c4af1cc51e266288f4d17fd043608686491069181666b8f491765148e74b8cf487d3125c210410d821a20d21c0c1271795))) (q (ReplayFast.packedGroup 6 0x49c08d8b988dbb1b746ab8d5c8dbb123c2458d588b3b258436e8b268b372d445fd8175196902f606180bd159914962ce85250b35271e720839e869f15042a9834e9387078c4e0c1231fa609fa4dfcbaf1742055c5e849bb9e3608aa4d9c521223e02024d8c2e11b5926b6624815d1b2526a65718c0f0fa62fb24d3c9a7091a123c6dd49a79b6e122c6d940a7840e029a4cfc043167125be05f80c51595041e06c8106823f011408f496182b605845cd495d82ba2d024aac15b02c230da4a8c69903750276024809c929b3fbc08746dd82ba2cb21a3c0d3073d0ade2b58ecc800f048404783470d02001c36e82b6928f189c80e4937825e107a499c6310c6611e2497c5490aa60db2192c049008e329a0ecc1d9064a07940eb8d36864b076469581db1a9107660ec81e703c634ba042c04315be30ac61b8c2f010a079c7f1866d064902be05780ac925b04bc3d9492783be3faa492cd471ae6164c6bc47bb874617c43dd4767874a1d9a490cccb16fa056c61847cd874a1f3219ccbeb18a2056c5a34011802205b40ab8169166100463c4815502a62cda004ce73077600240088338923f2d9c5b7820715a10036173800c908f110442348f38a5a3c5a213c3a708c6109a3dbc04b0f6d23ae17881e70c2a400a474c189034d238e0f380330246064246ac125025204ac5d4485d804202da04bc091012e0882116c033045920f641e822510b9230e25782370c5e17d482284de91630fe4819845b1bc122862c68f18848b008c122489b831e073a445ccd3065a2bd243bcc73174a0934630486b9a122c3c1038d4a807f089401f482b8c9211e214cc29910562544231896e90cf0c442c28370848b008412248638e3e124a430cdcf21e9211e22c8139214e3c8a152c2a521760b2241ac5dd1bba2f32418cde121e9062e0c581ac872f0e5c1c88080905b17742f088a0905711944a34825847a43aa398c03d0e62372a14cc45f08ba11644a6428f851e238c461828b10ed0a3e1478867053222c2147c293051e218a411c86b0536218240ecfcf0439206e65c8c99049a2eaa408c07f00f61062405cbd9049a359a283c4bf05d6141a400c45f21e91cee0f18e6a805700ac01383b289bf13c439b43c78bd61cec38e8f2909be0f1c30b47ff9baa3732376cddf1c450cbe1d2830b056a3acc87487fd0e66120c376832e8ffb0ad47248eb28feb0c2c22191268b6b178411b85b48f4311ac3d047e780fa3bd23f2c55f06fa40823efd08910451e9611b87a48fa7081c4b042c585fe0aa416247558bce115c31b459987523744238878b0ea90e16065861b0c2e16641c2452d8a6214b486a43399fc60ca419c4187809e061c21b47cf896a178c2e947cd8a1a115c76b463d88ae143431d863d0e2e3cfa3e0c2931e9d1ebe2208f1e8e4f17cc286871708ae18ac22083a5084a14c429a863f1e6e1de2286c4570efe18ec22b877f0c7a17c42f984570efe43d428685a113221f3422b877f21ea14342bd887a8a1b1c9c3d7877f08ae1432393c7c108ae1dfc2d088ec8a1b18ec31e87270be214323e0c4570efe1b3c79847af88ae1dfc7a385a113261f043d7863d0af61aa23e6c9631c5e23223e0c4570efe3d0a3d7c4570efe1c9a286c57b0a1a393488046a992ca21f471788ca8b4315dc80f450f8256101a046c08d015907060e0850f1cf50dd6181839e863b182c2c290890d520b6479d81c703d61e2c2e48791063a3b8c1bb830301a2024c040809506ea3a642b685a08f173cec35481eb038e0b64305858521121ebc1f582c3021604bc3c287b706ed1d162c4851a8acf0894821452b8c5a1d12288c61d01c91316018803500661ee43cf878b03ee08dc262820b0d461ad43e08252898b14ac2b0856710561f346fe8031006a00dc2778511103615942628e8104151ade1858460866700c401b84450616157c19986b68f77119c0828e2d0f751f062f087e4836f06dc80940e581ca40e23ddc4671bd9131e01a80370bbe131a35bc3a52101067e12986b70415005e00b819e8f6f005c71047b5802e44aa3d9c0171fe91ec600b8dd88f5f005c87e4243802e090a18fc017063d07fe00b81fe8f53005c8604315802e0c523d0c017205d1e5e00b8d74886f005c21b4795802e40aa3c9c0171f051e4600b8eae8f1f005c758478d802e3ab23c2c0171c551d8600b8e1e8d23005c3b0402d802e00b2040c0170101047e08f86908f070ca4572476b8b9a170c2e485bb1c011d9e23d8f708d27155434942058886081228ec3030a391d9625d91148eab11c4707474d8bba43ea3a5c5631d9d1ac62b186b08077046401d474385be3fa20eac1d51fed0eae1d590188dff11d484c46df8bba41aa36ac291219d1ae62f48f588d27151476146798c123db2332c5df0d71165e2ef8fa889d715a481144d1806e3f0a1f4c89b000900ee06c80f8801b0ca436a866f0146000c006803a803f012c028836f003e11e418d83710afe20bc407805100960dbc00f8479063620e480983710ade0fa42298e450efa1dec381872f0d5617bc3fb87990fd21e3c14e8de70ac208942cb874687d3007c028804b06de11e418d83710b0a209a00fc01f1ba6200a00fc80f0cca007c22184410f81007e332880f1ba620e4025805106de114c00e801b02820fa4033804d00d60c2c00f84210cf21ec43db85e72206) (q (ReplayFast.packedGroup 6 0x2ab458281d3154207a401a901714c242141a88f7d07ba09140528b9304aa08ac1128853023a1a242914aa18c460f7c2ff8057043609145c989fb147e2a4e0ae8a9a923f23b427888e6823b0474595859d123e056c06c8b7b16f1247e56f8c2d1f4a30da00cd0b500322ccc0ae8b50845700d408c811d017a08ac3448cb71542247c59281731596081c5a7491f9526214a344c11d02c2057459c8a0b16820b94706422b8232047405e868904562c7c595422b8d1200d408e859d04561abc0ad80d9123e2dee5bd8b828d5f427456f46899a020774688422b84561abc360868904fa3082430c29510c1208e14e8295104509160a883dd014a09125c9c3e7044a2c02570cb9319e51a1e5708aa0820f00cc702827d0d7e1a1c0838c4305ca30f25cec3df06c207423d8c4150f612e6e1b187b71f9602541008b0a92bb2a844aa895c97332e646a847b1809a3b9c1ec87b090c321841414b99a0ba32b2580cb0110dd06f60de821c972f15242a98376972b012416643518a82154c1a84b87a04a2bf25bdc2e51d292dce2ea880e96d73b847f283f494a336d46af85931b79293e5288a4e91c735fc5e88d6111c636225b1cfdf0ca9284e5098b9696b3051c4e34b2b95e2004c3b84b2595ba081c5fb4b1f95e2081c64c4b1b84b6096460a4b0190ea11044394a93845613f475b4a87970e0b945c2461f96562dac1268b628987187c261432b865636d459283291b45295e5198b0093bf295c4fb8a8715262c6c4ef4201842e0802445ce191c3a06622d6c88b0b592c665ac8c8686570cac58c8327163d0cae195832d1b352dbe7e78ed304d52bce67b8cb50b2633a2445caf3111528be6268c5b0b26314a4f5c9eb019603246ad49eb996a0334674421f945e32ea0c7c58d202227ac0c7821e96d30194373801e96b331ac2c98c92948f188c32a4a3994923a345174a279472289c2c98a469693336c65d8a4919d60b9459fc0331d1927262ae856110a525be1828f750a31166e4e4859a817b25bc05e49c99392414460f485590a613c442a4af386560c9c5794b3b91d2156259ac44f07e52cbe2199034839706340e549bd8b72173c2e6878e83a307444de496f819225ba593cb2717da2d240b98c74964f2cbc5938b3a965f05b40b38c2e8dab0e9c36a4b2d80d6019c20f4b2986020e7a57fcd1f15fe2f7a593c16916f52c8e5328a70962b2c5463e8153186d29c65388aa59992300c0b48c5294e329c45908593154a05a462d4b21995a05a46264b07a04a0d2218bc353004a0c5c77543498a7e153c1a44afd8a7e153c1a840f38b9e173407941118c9219341f940e181c20442568cad11b290476022811c94d70bf481f407f80fe29aa56bc049008a3002555c049008e34f203cc07900ea1072535c07b083929965558a6b14c90aa617e82a9202d2a9e56b8afd049a2c1a532ca6502be054c6364a61954e0d4a527ca4f14c233e40f08d4894df29bc6734b1b849a3d82169c07f05a52c5e6038ccd02d2315a58ac15702ba2fd24b0c25b1c09037e2ed875701bd04664b08118935326a46014b0b83de0874584c189035906fe02b8fcf096606fc0404b059fae3f540a0480b90163442581c2e51d1928ce0908a32939f273c0ab8a7e9467049c5194b018242049c5e44aff849a35c2577caef175d0bce5d382f319552be65e28d43049a33f240dc81b1d2205e473e8b4e95eb43bc826898895df32ec1268c9c95ab352c657815718cd29ce024804700862da2011c02314e527b64f68ad4933f05740ad8b7a823b01244cf411982322e5c08e8ba895db09547bd8a8095d72bac0ab815318312bae632815d17cd2b96024804518792b864aa8b9495b705940af8c3695b31e141b6476195b21d82527ca61149d2b6608d8127182e164c6144a5d94ba2c224f6c0c913d92b564f680cd018a2bd201ac033006a00c456a4ad182ba312a566c15d17ad2abe6568cb502ee2fea556c02520b52aae555815302b2312a555cbf502be3252535c59314d52a9e18089c693d344fc4f48852954b33442c98cc895432d845508c0a86e30c441b84aa3988605746c44aa182e63342547cb97175605cc5944a8382ba308a512ca2503be079c6944a8195023584617825f1a712a065408c2304b2304a540c25b04c234c253dc25b04c234d219cc25b04c2328a008c339002129ce01381408ec3046c0938c2281e703cc3b0408f89723a22030c08f00c22fb2535ca6b02a605646204a7197f6164c6054a6f9966164c67a45c5967617146174a6b9912057c5f64789987a054c64040118f1200445a1817317c929265248bae94cf09645fc4a6597ce056460f4a6382a605740af8c7a92c304844b04a6183ca07740f18a511a0d297658d85931629293e5288a4e94a70b846714099813200b20c5c18b035a12ec2e94a5183a63ddc0ec4a4f83be079c67f4a49974e164c5db4a339782164c5e74a2f9956164c66149c183be09344e04245848a0502512cd0503c235da509c24d17ed28365778aea94172dcc0ae8b3493eb00cc7d8438191aa0e024f8cbef02ba31da4c3cbd102ba2e7208cc123024204645fe408582b605840428c208a0b141427f84f9130d0ce6008833902c2057459749ed93da030c0658b0a93db2bb40638cae93d71e146f240bd817a2d4405d8aec93b72d642e28cc89393056c0af8b7092c3) (ReplayFast.packedGroup 6 0x244475989888db726544ce46c39b1636142478ccc8d830a5414e8868898b12bc3178237208a372a24cc49909891a3631787a48d130df422388b08d0f333c6c6848b1b210dd689683748cf307f46fb44c58cf2131424284871b5d19e66768cf30906339a24cc6790931141e0f08506898b36d42478db88933131424c8cee8cf311f4240847f19c91316245848d1b6110565eb8d65049a343a209cb5f02e630221fac487091a36421f1c8811cbe23e21edc45f052a0f6a1eac45708820f521edc6771b9e3d1a1eac3a511e50e3e54382eb05be2e2a057c0d3015d02660118aad01d202621a0c3050602169219dcb17067605740a98c7886772fc40ab8c32866f2b345cf43258192030c58642cd92ee44244bc42bf800a0bac16f8ab4855f0ca406e42678bb6176444742458fb6201415a87c4848739a4115c9f91432054c51e41ef9c9e401a0f4c04b00a20dba0ecc1c7005906fe31585ef1d7a39120c8cedb0e3d05be324816e831f373c3e0416f8c4e193c000899b11e222ac42b816f0cee393c3c08e291e7626420c5c1f7046e211a0b7c29511e105162208974820f0d84008409d82de2d52030c2eb05ca35ea000c0610292000404e858f0b7212dc29f8061204a063c489800f1f66001401b85c10a9e17342e785c7096a05141ef83db13e61d840a78a4f0316198c3378b1515d6041c2c989a8831f189c4b74145887a029e1a68450813b01840a480a700020184812801100960d8404e40a78002173c0a2858f0602018415790250b82151c2e684b5097616e41ef814d0c8a10f40d981ad13d209144e7845f08ca224a04ec5c10b9a173c2dc843d08a217042a785cd0b8e14fc1fa814d029e0d341ae89bc8003163c0008b62813735b45ee824d1a35020e0688b28808f04e426140138dca0b3a000c627013a01840a48001037e0004030809b029e27b40a4814d0c4610542ff860f031e01341ec83e31dce3fbc13385d304aa0764262822b08a2020c0238a2f15e60c9451c81710025011e0ec8a33008e2aac053868d02fe121c1bf8e051249011e2c982ef18c6381402480471a59029e360866304fa0b846b7408383b21054773825507c627b43078ad503d20c8c1f183d90bfe295c0f781910cde020c7f080a703163172115c321063d020e1f183d906460afc05180830f610646471819102ae322a0f7cae702ae2c3a0c8c8e3032205946d441e9864a2d220c7c00100c2026c0a48b228003018404d814907be000451381e9020f2bac58a815302ba164c63a400180c205341ef83db0136053c4f681490c460f140c78dd107be04641ed83d513da10542ff84130c1e01841e28451064613145388aeb162a07942c98ae5020e1e2412a82e503220b34000808f0cde028c80b8a5c831f04643078fcf031d07a650189f70b2627ba0c7ca7115d62c542c98a81020d026e03081490b1e104c1578623082a37442288341066e0cec1c78ddb0632026c3db836106c6063c0f780930ab206fe1158a43140e05c4516409b80220f7c1f18b972022026c3d8411d848609b2030c061013b163c5b14061823a189c324801f00c2254c58380858f6a39a2030cdd3023a192400f86230c4e10542ff84130c1e018453786791632051c55681e9058202141ef83e3214a0dba042ca6f010a0274052903b0d0e00642c98b8c813b2a4c4fd40619e7639a417a83e7062207a40558147029602040e9806107be0f8c7e44061878a04640088a711f6a3edc5758b1514ca06fc11484f70b2613c41ed89bf15ca041c3c480331cd61984540809d0cfa37bc04986c300c2277c22085590ada25c233cc15902ae054c52883df18650036063800c8b371744135434f88960d3a2b3c78b0cf10e060908380814f031405344c388821f321eec123124d0eae222883486270a3441242018ac2159a049c09304010afe18982be86330c641d543518aea3c1a07ec03301f907fe31981fe862b18cc18a434f8c661e5a083cae51546261c0f28107068f2a0c6b0434585de294a18bc15d183507a61a7831701ca41640a8411d882604746e984b5096e0de420a89470c9206cc2b981e91cd20bd45c389c907ce051c5ce824508ca117c4b588930bbe13c40ce84c2848b2a7450d8157148107a60028037158e28f453c8a8b1532079409382eb03d2003c1ae8b95156507a60b089ca831f07a40d68b0b1f7d04766e984150b1e0f144a38623023a03441b0835d16520c8c0c78e07214a05447c68345011242145cd822b146a28c44e986db077a28fa115c22b02b20594508422b953e055c50e418f9ba6105408e858f01a22ca41ae83610c46251c2ff83f50b920eb4072903b02a23e341a28089210a2e6a08ec415128e19243118dd30bfe104c2c7811d045601341ec83e3172e03947f78ee70ba6099c12a8765031e09140698f8d068e020484281ad03dd091653981d90c1e02f41228ae1098a0d4465f8bb319be2c0c67a435182c605945bf424597262c045cc8291053a23e2115c59b002207345c9858d1efa08842aa90c4839b2b845ae816502be30ca08ec3df023a051c008411d86be0f7c20a89471e7619246e985ff0826163c08e8b69073e01dc00880190286008c5568aa1039e07341368097048504761ef8dd3071e04740a18010823b0c8c05e83df07b6188c20a89470bfe104c307858f078a046400880190046))))) (q (q (q (ReplayFast.packedGroup 6 0x12454581270a0e06b452d4077829a01da07ec40f02dd01de00380fd094605bc088814f05ee052425b84b9000e03f4251816f21ca189c15f8301000a00dc15684b5097606cc52781ad13d201dc20c812f13e6054c73540fd800a0ab42a7853f069a053c0a487ed001212dc25c8007094a05bc87284b50976293c0d689e901fa012455a89af13421f1a07ec077000a0ab47d9860f006e199c36289cf04fe08c45428a6d0b262a3203bc121024e275a004c627000f00240a180068013002400386290ca20014156853f029201dc7c84009800e19440a48629000a0ab429f800900ef14747d3830300ee2d62004c005055a12d41738349028e09140428008800f19443148007048614747d38005055a14fc03b8303138e07440a58629048614740f6860f051e03f4314851d03da183c002848b13c22a2452c8a77077a09344e1428f8c52090c28e81ed000e183c0028abd1516296c4f183bb1381074600282ad000e14fc12186511f4e18a428e80770606271c0a586290486074428e4243851e001c3288005055a0d241218150851f19440038f91000a0ab41a486570c1e052c4b34007829a001a07ec9d113de28a44e08a2081bb28ec4e88a0513de03f2003c67b0c52194400280070a3a0d0c0e981ed05ee074406e8a3b13a228144f78f8905d203f63ce80fc81bb18a425b84b51f4e0dd4191851d03da074c034860f000a00dc14780dd06c20d643c689b5138a035c33086670cfa1b144e780f904fe275a147c48502b2285a0e8c6290b9e07ac32885470aa2192410e8f65051d001e314814f1f3e001a006c1571429001e33d80050fda234c0e88943000e28dc4f7800c800f0014156800713ba28542478a090652175c53a86810ce21f4a0e8c7ed05ce1944406840c800f234c173860f000a277450a848f000e0eec54485d7073a0f720a9c1d108be0d840a949b7809a012c0e842438cae381c121448f94b2123c52a495b958e122c561443d8b8217342e785b908a211d421e40dd800a27945608a1b136e0eec06e428f851e256a4d1c3b7077a27824b3ce6912cd029e00282ad0a9e14fc05349439f7a268a3f6c00f128628da3e1c005096a1f0c3ea82b50fd927164e480048e17001401b86611cd619b451b8a051fda268a206c90f0c1e001401b8e3b1cd61c2c51d89ef0819234e4698a4b03ba293233dc9df0cf628ea4dac04900862712173c00505ce0ba455b490f9f72243a004c60f000a2af455c89e3001226d24f7c005055a3e6a4adc60f000a2a5c4ec895b141d08c600280370cce1b1413f8a6d206e08c2243cac51572121c51e4343868639fa4efc12b025228a2469ca4b14d906de2c681b6873f01ac032839e900f260421d88d28fdf13743f748059302201427988068683151c29f834092a301ac034851e87bf254435f427b8b06235a117c1e3045e399413d434187be0d020b4c9df02d2057462749df97fa055c5f4493795d62c845fd4341868224da4e9ccb904be32924aacb8312aa33424e4c2df05d22ac24d8c2ef05da26c2349c2db0d2526f60008110937723a470a81ae9353179c515861a934f34346a78207162526565888d4d040e342a4c5cbc31a82093467d498994f62c6c6124853993e148c42941d783ae078c6994791805a1e448784967800a278c50c895b15792356764802d034b06947fc48198092010c4b38b8916ce2e1440c8b8a87030e0446a8cbd0246049c5d8431d896e0c724b7ca6717f91406280893e92d7283456949678092010c5ba469b8d3607b42b68b3a90c73b6c431493d8922185c1bc84ef127925266f08e44807f23d442c899910fa232c01f8992928f09243bd474f89ea0f1c3a787e484270fdc10946598bce196248cc39715b10766305909706aa0b5c0ec48b9917224640d08948837f12c40df463983f20a4c31c44c192ca130448d493995ea262a153ce6122190a9615382a48b07250407d88b681bf08dc06f44738d9a160c1a8442d88e610b227dc4fb0e6d24962ee85f688e718bc23945f98bf208f43ac418f8526063c3a948bd83c626ea343c687117a333a48ec16b18a205dc5f241539436054c4fe411d89660472482cc8502ae360a0a2c145127d23ee47d840121f103c60788b2e91f743344a048dd91ba23ea463c8c7154923ee47d8401120922c64588c55199605a46024167923a2494618816716f924960b4816d167918a62dc85c10c51224e44989251995249e17d8ee0924b224c62a816d16b524765a58c7702e62fba489ccef02ae3632343c8bd0d0d24063f484470fa11f363e6911091e723cc0ab90f291e731ec0b08b4c917b22f45318bf302ca2faa471c5450a9a16920b5c16b02e22ffa46ec3fd07f22402463c8c702ae054c61748c798ea05745f648bd82ae054c61a48b19e0227c2449c89318ee05545be489382ae05845a54835970230d40ad8cce80db3de40368dc88d0f31640b48c088b7f16fc2e5826c88fb11f434346dd8dba3d5c65784891961100e20190f48f2f13d447642098c0208220e4c1c900ad1b0e3cb86c30912122c664482585ca369a3edc9a719d633d42448cf08f9b05740b08b3c8f8b33bc0ae8c4688fb1f14242847d19991f166c5848119951ed622f845d11ba247445e81a112cd1ec687189448f4b056c62447978d86360c2468cca8f130a5414d88b28f03068446347619272) (q (ReplayFast.packedGroup 6 0x2478b400f96122072006c5df11850026297852c800f177419740058bba1ff2001c007000a0ab425a84b709760024034804f00a225440018a23148a20540d58f9c80070024003806700d201ac00684b5096e12ec00788050006122c0d38421000e2544028804f000a12d425b8a590e7e12fc40a400380120034003812100060f14596400f8012001c4a8804d1402012c0ad89cc8007001c4a88051057e013416e804f0082000c002803713f229a45598ac70236076c15084dd0026197a004c00d0006001c00282ad0012003c1a483011152000c0078005055a02a4004834906022bf40068007084204bc0a380f2801f003c004800d0006001c0dc83f2801f000c51e800f0012003400384b5096e0fcc7768eff078a005c563880700c602043d983011566121c49a89f9023601240028003158e0bac01b87430dca197c0f08a5f1f9e296a031c0050006005c56382eb006e12dc25d8117026204bc4f18a8b13f203640f387e104aa097c0e78a68802f001c8974009801a000c0038005055a12d425b80a7100e018c57e8017010a11040048f870cae001c25a84b712ee0bd42798970810b0014156800300c6029c15b811e802f0014156800300c62bf4191800d000e12dc25a80a7100e3e4451e8abd001e04a42428ac506b22acc04283bb13c63e1c054801704550216001800509a2079453c4063801a018c001808480c7029c0458003001a001c25a8abd000a018c88182b51319018e0028003001a001c25b84b5014e201c7c88a3d157a1214562835915660a840248129001e0bac01b8a7903ca018c37486d3057603741e2840909e60b3a06ec0a70006003400384b7096a201c47d8abc8117000c0068007096e12d44038f91147a2af42428ac506b200142e085cd011623741dd83f11c0e278a053c0a7000600340028ac7148a2b0c4ad83b71251029e00380e300063e44006800700ef2604021c43b1251003606e8043001a151c028854f009612741bb400d800e2544028804d08f6001425a82f9001a0e6c05387c30e7201dc15a881e80ef007400d8007096a1e543f184f30fb90036090800712a20144027804d000a17042a3800d14be01dc08f887f076e1cfc3ef4077857e0b7400280371586280403b8ab482430be4003895100a2013c0268003096e2b1c5348ab3095a1fba06ece5b0085029e028804d000e254417c87c30e72013c25b87cb0f92022c1fd873e8087029c2548042814f010c2a3853f11ee029c7ca81a301ba048452240dd8a8e14fc06e81218b4a048206ecac902be2802053ca7d093e010e32980428117001c25a84b711dd010e23d8007000a17042e684b5096e146405380dd029a12840a9808b06ba0f141f7812d02420e5c5228ac303a6003c17483b70252010a0a9c14d0942037400384b7096a1464002812115860edc0b7414d81ba001c25b84b50a32000c00282ad069204845618abb076e0532090c007096a12dc49c40dd800628f406e84a1158a04841ae8163139504860018ac5000e12dc25a8519158e2af42e085cd07d62acc1e588a281bb000c00384b7096a1464563864d036628f455e8129000a0ba4053847b055a0d2425583e908a6381c4fc80dd008a0b2c090850503b6138c4c240dd8006001c25b84b50a322b1c2e085cd07e212b47d640a7800e12dc25a8519014e0374004811f02a61284564816f06ba058c4e6416f9592173456185c107d62ad41e5891a82a7001c25b84b50a32000c0538009023e00141568349157605361938902814f001c25b84b50a32000c0028abd158e278c1dd811e8007000c0a489b6801b0be4003895100a2013425a84b70fe2205c410826f0e71000e2a7800d0b9a3bc40538003029a37f4228414d800e17042a386450ca9029e00380e3001a000c2a785cd1de2029a006c14d02a6000c006814f0292001c2e085470b9a173c2e3853f0b7205bc2d2834106c21e3a0b7c0070caa05bc7ef8b3482df001c2a383f31ed611420a9c003000e00341828eff0a3d03764f7811f148900360018005055a12d425d800d029e052417b80dd06b227140d68a4f13d2054c191816f1bfa12ec25a81ad000e273c0ab8899143d05be00282ad13b226ac53f89310731054e52789c5121e054c32581b302de001c4e78157052a2294443416f800a0ab44ec8a7f12621e8c4fa4153800e10f432a40dd800e17042a3853f0b4a029c85c8654801b000c00380e305ce029c217814f1f3e27b448788d301ba054c0068a9082a7001c89487d90e15000e25384a5029a0524487814f05ce11ec00282ad096a12ec3f681ad11ee194c46989e90242054c0bf800313aa24ec345866d0146028410389a481bb3e2406e4153800a047c55d89e713720abc50f411f800e12d425b88fd023d04860028037001e39aa08fc007096a12dc4864043800a00dc56189cd0086380a03bc3b7023d00264d18004800f01dc00380fd0ca200241808131083101de003807700120c0432880fd224610640978121000a0ab457e8147015203ca090c00701fa194403b9123010a002403b84b70972001c07e90e50c1e001401b8a3d156629e4007804905be2a2c0938e0d04aa3bec4fc815f02b62b141b089ca8013002403b8651000e0014156834901fa448c0424009801200143f68077096e12e400380fd21ca183c01b84b5097628f45598953158e) (ReplayFast.packedGroup 6 0x12c0268245100611ac41a401b80d21194034846708a6007400d804b009a1fac22580c103990076407806900ce116c00e801f009e006c1bc88271c8a1dec3bf87030cb6448c3f483f9092a01a422d85f1082e0fe4025815b02ba2df2033c01b0fed014622b81910921007600d87f700d217c400e8453003601dc0e5801f06f20144480810d0af601943cc405180d218d400f838d0ca9007600d80770396019c00f82b300960134090401b80ce0144026806b00360fb400e82c3003a203c028804d00360fb41fb8069003e0de4401845702ce013c4138b731291059e00e8051009a006c89083ec803b059c00f401b836e006c00e8471028106de025804d0021059e25484a1065104366f08636809f1614028804f1e21030600f838b087e1fdc3e88dd304a2200a034c83900ce014400e801b00960134035864d0c9619241cf86ff08ee050420f8167101e1fdc1fe883280cb013c025821a803f03040f4801f021a203c307806700ca013c026806900d620bc32a911f0c8626cc41381b709ea34fc6218d8904c20e5a086c7bf0c9620e407d8396803f04344198649003d06de028804b06fa0dc43e8401f8182203c41781e9009601340db87d106fa083c00f842f164d083e0608451003d06de06081e900a2012c4338827036e113400f41b79072114c72287791c4a1fa440785d510063c7c09c87be821b03040f488330c8e1fa441c8051021a209c40781b70fee38fc028810d104e15dc2f787d11e3a11c440141b78aee01440258e3f216e2404184831b08c2200a060c0c10ca620ba060c651106607a42368069075a136c1e4865100d6163c29084531c8a1dec38e877d0e5e1cf424f849b08f61d4427084f5036e413c292855f0fee0b840268777079603041c186f10e3611243d28cf4836f0144027804b036e1fdc1e5820f0f310f2e025804d16820f3c5c843c983d211bc41c43ad8ca61944413911f107207a4419882f00a2012c433845308d61f4440190df0ef2389439687e8872f12cc3d542c38af210820e5c1cb0fc60ff43ea41cba2060fe43f941b3875218cc2ff87ce81fb179c7298f8081d703ac329839681d703f4161812f1e7640742c28f3b1c4e07ac07e82c3025e0f2431281b30f6e2e5c07541b386da154c0d940fd9e76072c07e901c83970f641d685c91c4e18242c29089079201d40e5836d06de150c3c281c50129072e7498f3b0b4617242dd8f3b1c4e161483687e7062215b41bb81a3042e072a1cbc3c91e760c1471381eb0c121614844840f1cee104479c839701020db41b790010a8602cc2b386730b7613621e4cf3b1c4e07ac304858521123d443c5831d075a104448c42a99e76389c0f5832902120e5c154432f865e23b21ddc2370ead0e7e025805103d244941cf439d85b23b421cdc5e121290e6622b87150efa1f5c21240a7814e12aa1bac12701921cea1aac9db133e1712079c0f307c50d2624488c6868732b45b6815518c903ae07583e51df50c76717831c82570bb40958666868315fc7c6408d811a15a480d41cb8b0a389c0d18741039509fe13f8944867b3d144bf426584ca184c1e9428f820a0a3a19ac4630da903ae0758e66865f13d427888e481630c0405842ad855a12aa194c04d1d3d0be684687ce85ef03ac08a42f582720e94232826285d30fe422082d483b3425c02881d885cf3d1c1e8877a85bf0e9422b886285bb179c7a38f551be5047e2f4811e85ab1c5c32d87051f3238dc24942cf8c160d52166c77b1e690afe19e8335034509ae2de826a81533b843e740638d0e02a403142bb917e25dc0d088de855f1e1416a802c855b194c053c64d089610fc053849b094e25e44ba8573124619444bb85d9055a0abc3be877b0e7a1c74166860d055237fc4b942af92f2179c70c829511bd0ab64bc85e71d4204a44a590df07460fec3bd8abf04922252053c44f087e029c15683a5055e42c446842af855a0e9423290b10e5a23c438b877f21be194447a42ad91ae240c096c29508ca42c409c830b0b523b92053c4a70936112c227843f1336251448b88f9061604e48518651025a1c5438986db0e06029c15682a9132d0ab625885710a6d029e4a28969014e04a47868cef02ba3632154c5851dc63d8c16c8e87075a1e12147c5ed1e790a2611b88aa84ff11a44c7426f88ca1962122c1f91e4a16c42954003800626ea121c0030d3508c6001875c8457000c33c409980060262057c003015d088e0018fda83cb000c4a6408d80060232072c00301c90786001851083b7000c20241d1800641d20d9c0031dcd06b60018222814b000c05241ab80063f2a075c00301d5025600180948353000c0d441a3800615620bfc0030ba505c60fc8e6c82df22e446c416b82ee2ff20a6c501133104a6094814c82b30c6c837415382c230820a6c96908c625e2096c99d122a119418584291e5e23d2094c46507910486090905502c6057c59e4121971e33ba08fc4b109ea037a08dc0d511d903ce31a882280c71a1c031891d14c62faa071c337176903762f386188153059448e409d813a02a40b8816502f22d0a054c09d11e631640b68b5e813b02a406e809d18a103760ac8163168d02a64798cce814f267482b8944811715ec31c40858bbe1312003c441000d018e0ac816a808308f4144403788ba3bf200bc5c30b35004e2dd82a88013))) (q (ReplayFast.packedGroup 6 0x16c5fe8b5302e632e204ac62d0129083e17f8eca84173bec3008222823713bc27a811a83db0b3c476411b823621a20f5c3a708c610b20eacf411fb20542063c0c70c0a33541dc8bac837717c41d181aa80cb009c01080a500c906ae2f08ebe82d317ac1d390690141054e2f580ce829737ac79140cf8bb608dc19a40c78c0a0edc1de8bb08173308465c815f1ac902de11b85db0eb102c671883a7014214d43344095847a0a341d38f0f01420e9c825408d843e02341a385931ace0574614408d982e05746a0408982d231bc8298cb880bf05840ab8b4480bb2e6402e817902ca2d4202ecb7102c232d202dca0b02b6054a02cc9eb00b60164654820f0172290c044820b016d016602c805b96be02fc65a405980b201741ae911a80b3083c7db8cb506c6083c0448a43015e08346608363041e017467b805900b6290c2ab805f199e096404681bb19de1a6435f8df904fa052c307800300f602c2046c61504b20f7c13e405d841e333c4f58a43196a02fc5af80cf035602544f585a313d60c0c65a80bf16be016410680c71486082c654824f03d6033c0d5854d00be0c8c0468cd900ba0d7467083e1054212f415c86e10d3e07540f68ca08417022410c8217015d07b67e788e9041507ae4f58cb5041e02fc1598b5e818f333c0f581ed19523304650814b018d093e12c8cc08297052c748424586963f9200dc58f003507160e2802c8013176c2f3862b08ae0e943aa89470b5e16c4004423f851a0a3a11ac1a1120508b611b84fb03ee434a0ffc46d048a07fa037c3a508ae110476d87630dee176488181a10ece37cc03783c103ce08dc11f83d6838709040e140a981520b22105c21b1f6a0872101ceb9217a01e40ff41f593063e1448b41e184f61b6a025c04b050211fc2408cc881eb0134540848d01e9077e5678adf02b62bc2051d1070146082a0e9c63d0ef21b24286871704c1048e18d8ef08017048c103800a835f18bc2fc419f852a0bd2068c2e301a102562aa809481d703ac7b140df8c5e037a037c62d07a9019e033806e8337188c0f0413b931e001c4bc412591660a4443240ff851a0a5c43440f5931203d207bc5b704d503d669d89891866097c6b140d3814a0502063c25911fe03fc0ea409f8b1e1f9a046c33f05f6034c1a0808d1f19014e7e0882a807716745d5400b808a077c126822d00760ac4340800b1199001e0038653000e027c0298944813f193c4954053915e23e40c5885a800f23e4457899b000e12f44a2882d10b608dc19181f7217e07dc0ce855d046e1cac35086b3098e1cdc8838253106e13f427f80f700a50056186830f002902160f38b3e800f001c48b405383ee08dc0ce8565074a177c331866f010a014c10586a30d421ad434686c7049e19dc308825d167d014e02980a2810b07dc11b819d0aca177c2cb819f0276028a029c087061e0a1a003c945074a014c45785df056a1114003847b10b606743b986b121d200143998031013e1bf409288f9106e08dc0428731079a23aa003c85b033a158c003898280a7014c48b40a188c6443a029c94508d2118c4a28445115e177c18585f706f2014c2c783a5086a0fdc23484530142006c88140a18c5a0e943a58469088a10d42ef830b0bee031c1be82ed1bae1cac7188bcd0e661bf43a68125056a03d404387350d4e0de42298333095e102c38387090dca19b4050819d00e6066c3348235047206bc16882a3002a1fec414879b1c5e1eb20d7cdd70e5615740d7419b9bae102c386872b0aba163c2d58665033617ec0d7c571201a080c823419b87ee09cc801801b1025014e4a28917115e375c39986fd0e9611141d285df024a11a421a830b0bee120c17680c70062014c41b8e7480a722bc6eb874b0e5638c45e68445074a11a421a830b0bbe17dc24182ed018e014c4ab86750dea0e22029c62d095e0e9418582b50ac61d2c23488af0bbe11142fb8dd70e561ccc21a82ed09061bf47188bcd010e1d3407a819b03a6114c0638031097a06bc1c486ef00a619742b782a5210e326a029c1d3035e014c0fa8015210e0a7c1638c9a824b0e9422282b50e9a04941df4287874a07dc11b8597050e1b343678e790e2e372c1de842a82df01dc22c845d02dd07be86d829503dd0b0e32682c305b2417c183831511b6192c18f83fd05c10c7e478811106fa236c45983231b621f9c0898882862b0b64789430785b20b0c22e8f1311b50b6616c864b11e10b6616c82e18c9223d216cc47505860df422988d70dda237a161c64d11c10ace1c5805e855f0ee45d542ad87220c1c24f836e8553370428642819b0e0fd46674261a16216cc14a8f0484a30b64236824505520fb2122c46d01d70b6407540c3848a030c0648aa6848b0bcc062896a841f0c9465a80c515f5034617682f11b5502562a6854501a202520f2c12f03c9029e11e82808037006c05341ff80360ab20f4c01b055d073600d88d48397006c3c84099803602620dbc01b0f41064600d831e82cf006c0ff412180361ea2060c01b0629020600d834e80d7006c21b406980361e4a033c01b0f09019600d8690805b006c016404f80360202026c04d0672274a026c96f17fd012e6c283f51999007e3a4837d0e1d00760af8b548037019403487990af6006c03385f1053a18fc3bc87bf0d921df400e801f072a20bc1c587d10abe) (q (ReplayFast.packedGroup 6 0x31606282a100b1039e4de8e4a818f031c23a8122818f170c85c40b384e24182040cbd51a1a269c0768d6280eb1e1c7c5404f9d460e4201fc5ad0656057c145401788f611ac18d865108720bc422581b71c26378c09e902d0ba2170c027841b1fb23f340878255002e423c0e1801b054601d40c381c705d23ae4493838705b60c7c7ee84d502c6206402e803f01021a741ba8503071e05844054081818e206c41e404f9c26170c2e8846b089640b421c813f027a0c6c6f181b70ca20bc400e87f9040616340408263037a013c254815921ca07147fe81930996039a027c46b0ca210e418d8de3003a080c2c68263016606dc04081bd009e050c099426388960c6c235911d0545058e5e388fd16ee330c0b18d78847b26044b6894f10ea054c44b410591220ff444b409588c604e41d385eb047a0254082828d04c61aec3808264875b0fe449143958c9a0cc64bb8941130223d442c818b115907ee2b884b10272157c185837d0fea1c54375872f0a560ed419890ab0b2a07e40fd84f90d59007600e839485771f146c641df857610520bcc4531de60a6200ec1790039022e3e6892080771674547401d803a2cdc0b18bfe8017077c01d800b01150e7e30e82e702fd0e5e14c8479072b0e5441a416b88a602e40b2816a86ab0d5400c859305a90e562ad841286df234422388d681cf039c1b743938bb622220e2c1c51be900ae158802b034d0b5e45384f1113d071616b81c482f300740b2817916610e464c1845912f101160228960871b0e941ff837f00a10e2e3ad88c081f7210c42280fb10b10e2689d885a8707430c3a2437789de0d021b9c377217a0db20e5cdd108e204fc0e5437191d23f3c1a6420f8b1e083a1b7c58f09d10b9e2c78a4681630b9c058434fa1b202c21a6ce3301610d2e2c7906c869324f40584347a00a02c21a1c8e3016108ae11580b0868337f405840838b1e020a19fc58f16510cf62c78eca856f0adc05841c1838202c219dce7b01610ce685980b0866b37ec0584121824202c2199c4eb01610cb684d80b0865342a405841ad835a02c2193c58f0dcd0c9628a80b0863f163c290431d8a1202c218bc51301610c5632780b0861f160405843098afe02c2183c56b01610c0e2b480b085f70e4c05842f5871a02c2179c64b01610bc632980b085df169405842eb8bb6217a174c3110716125c1a58fb706e616146e4854a8013100400442df99da31140ae8d8a841f132410742d986760d2445842d592ba2552076c3dd0d2a03b2166c98b05e6058430f42898226045403a885c83a70a540e9401d82ee0072032c63300c9042e306810a84c31154174424f88820b7a08fc62f023d05363248076828b178c285901509a614f42fe40eb8be208dc84940b1829a2664478814512fe03ac4ba80b1127e3f7c130899a829b23c40a2897f01d625d4324899b02720a54261893e828b03ac4ba8145074a24fa0a2c64d1336051447880b108da19444cc9105052a09444c885a10ef203ac4ba81390512098a0a2c0eb12ea119422c899b0c9a25fa075c0b101d641244bf40eb81d602c422f8fdf133503ae0588471028a266c05883a91ba203ac09a899111e20a542d087790d92093c45541459fbe02c2067c2370c5e176c0b440b1829a23240a2899b0c9226644558607016221ec16689630bd6033c478414592c6119c45580b110f6258c16c88f08163258c45580b11336119c2f888f1052a215c76f90da816322ac0a688c912c6417c324864d08a6266419e897f0bd6176c478862f046e0bac4ba83a701621d8c30b84ef01aa264425886d7028a0b52175c14d215a2322166d0b912e9052e31783a70295053612a814d133614043248998829b258c2338255059a1c0c464893f12c600dc4bf865102990b8e794899685c3179c2f8896485b317c40c741dd8bc225020adc1dd02b50b465928bfa85773a440ab8876855f263c42d819d115d06462e88190837b151429e81bc854b154c499911c85170a942be832d064e2b8a05ec9ed06c202f2120c8fb00ed084e2c288a68357332c1578ccc82b7081c1204025804a3aaa086c3a30be2119c0d540a78ae61a141be84ef0426043201fc03f10b1022e64c8c0d02b62d9201fc03f10fa2674045896508ce15d445681ef11e9022e2ba856111ea22b40f7845f08ca022c4c089770612378a01fc8f5128200fc303864d130222b40c590b912ed00fe05386030b1e00fa053c8f510fa07cc11285610b1e232c01f828b08e6029a143c2bb124503464d8828701a236ca02fc34300be31341a1805f02da2d42164ccb3183a05746a742c79226323a159c5451fa10ac60bf8ed309ad042e014802102160472152cc3f0f0630ea0bac7b1130500760ba801c84a3094418e42a388d6444a150c17715b90a7e6a58317195d09060628e6e83230904778832100d610c40c842978c660ebc047428785de0bc441241a1911222b444781a111090a0e4c9878111d90a062b6834c84fb09cc4c1845d12d109ce22f8467129d09ae1c28e2284c3179c037401f88820fe422a801e84bf13bc84b420b825e082a0b3c31b0b1a059a10fc21f21a109762768e2684b317bc26f8e8f1c69093e11b82950505087e0ce85650bbe07dc11b86cd0d9639e435286b51b963a94883803d04a60bac0f18b3e843313bc06f42178c561dd477c866880b7) (ReplayFast.packedGroup 6 0x19446f486230c3a018c75c8091004a056449780d2804b00843288de900c63ae41b28021028e052403680b3004a03b2011c5550c6616fc8148023039d009601f812f03a900861f9807900fe0094097892d021e107417e8305055a008442e4025804a127c00e4025804a3ae424f84a5095200dc1b280410056051c0594041804a0d9425484a5028e091201bc58d093e1294254836d1cee29ac015c0ed028e00fa012c49f00c5008603c807f07e616340978fcd125a043c7ec8021093e12940a88e7701590016002831107e61874311811100220a6423c80250b1a447420c812f072e018c05a80d314862a7c0ae89fe804b044423c829910220fcc30e862707ee00dc0bf8b6f211604ec3608161153e066c20a40059bd20cfc00883f30c3a188c4088111000a0bf453590a11ad23f9402b84191dc2228409785cb1da6023c0a28208800b00046f4833f002239a422880ed07e6187431386231022009400285d100560ac4020402b856a35ac6d28cd71b32079c27e812706fa20244068ffe804b15045548ddb056a0102002c00500020044734845101da0fcc30e86270c4637a440881111d420fdc1cf83a1004a014c09a8083008200ac03840838dbe0eac2f8894a80a702b40cd8150800b00046f4833f002239a422880ed07e618743138623102204441fb85b30466014c0ca80050082015c6ed85410055015e734845107e60bf45358fe5083202a4450812f153616fc079405384660fcc029901500e2150417e80a880a728942d98de9067e03b41fb90a100820ad400285231ad635f46cc80cb048e095c1be8e3880832564344897a8023005c1f9861d0c4e188c32483150c1e204431981e5030609547b780570352066c11985d1036204647698191008202240088053126e1bcc041814f01da231c01a837b06fa203475a4041802e09f409a813f03b2010484580ed0002218406388e0808301044b488f9115e216c4c7899707460032020c8611d36222442288ed0082239a0c3c2d50032164442a891f05ae07bc71e4183802e0fcc324831507ee05fc01bc183130625a447c885b006e0a3445790790ced060e2b987bb11b641dc426417f919e22cc45d88850f1216d2052c17f014a0eca0b1c71d032d058644482851129048e31a812304e505562f190e082670e2c428412991be3a2c46d411f874a115c22082a8818f1a2446d404189be1ca4388401f80020c2423d896901da007c18d804104fa2514050c99d0bd60ff447c84470db602844c7859f132e182c37d40a1933a17641d186330c5e0c0c0d188af046e0284391834f05c502861d1899d0bd60ff42488379066a265c1a184b1043101060008314803f00044b4897908aa11ec0fa8479062a26741fe84511b71000604a80410002007c0508969023e11ec13e825501da0df42af80c7041a05d44a284910e4a1c8c39786f90e061c746e1898f0252267480586010bc641ec3f241298d723b143bb89970596097a08fc96907f22512063c47b04fa2514440857506fa111c24887250e5e0e24855401f81da01041be847b012a431c4bc801f133a013c3768944803f03b404a88f90082431c4bc847b009e07ec4cb8f3b09de142c13f4001808211ec000804108f60fcc04a8041014223e423d82e70c4e18044b480ed06fa18bc0ba8945102237a400f833f12f218cc45780e510b62dbc11b8aff15de2be40a7838910d603544cb839b0d96055c77440a1812a233c076804106fa11ec4b4827d02ea25141fc868f006d010604a88f91306047c29985310ae2265c00b8979018e233c0948969027202843688040818f02544c1811f002e25e42ba88810ae2265c29888f91c5e031c4b4412982661b6a08fc095130603b408f8129002e25e447c894521461c54185846d04a2265c2588536825302544c1811f11f204a400b897901da157c09989970962251470881f710b504ce076801712f20c2c0ff8f3b073a25141bc84ef131e39744924129812a1b6a091c0170251047e00b809512d223e407689790616031e09c80a1012a027e38c8e4f11f222bc774885a812b027c76c8094813f03b47ef864d012a027c1be8ea70222157c06385310616237c4a587450c920e5444a83fd046e176c3a789730ffe0e0c2778873212e0a441ac8d82818f03b47ef864d012a027c1be8ea70222157c3a280c711be252c3248395112a0ff411b85db023e0e0c4b985710e9d047e22988730aea0a440fc8d83152a0d846e3853b16fa1c84727849502aa05c2063c64908860e5410288db112207ec723823712be1c641c18e4f1e4a21c204fcea711c2253c4b683a7061602843248713072a08f444b85db070608dc833897c812b031c3268fdf012a237c4b688bf1296060c146811f013e044c1d681111861047e45f828d12da03b41be81111b060eb44a540959fbe025432484c0812b03b4326811f0c920e54102809511c1047e46082050c92232a076c0ed122e0bcc07689170266181c08f90b91211047e07689170266192448a88d10246242c0b0890707fa0e9c446811f02a624441c1886c82c303b47ef8916826703b448b88d1116a192411a8914824703b4326891681db223446880ed062a24540918133121503b609180ec82670f6c42440a38a52005433580a28247234400b8285121103b6485845f11a222342b981ef109102e605c815d184d)))) (q (q (ReplayFast.packedGroup 6 0x12600587b0808b002c41b40438016263a020c00b08f100fe00589448077002c46740378016267201ac00b110100ce00589688063002c47c402b8016265a014c00b10b5009e00589788033002c457401391c2002c4949129062a004c4c1896d08ca0a5444b8237033e43da009c0131252002c01388e1003212bc4c1894f112e15cc086402780162384021802704aa260c14a889711c2432c4708019101a087c42840279182002c42889831252238400c88971d0a06743668e791d66008686480ec803325ec00589830032004c2b9800b130604cc47040198016225c4708983002615cc03b801903de214200cc00b1306114c0278123032206ca005c00b05e5004e18a8076801719340a685890016004c1b0851b06ae19247ef89bd1dee170c7788019214a05bc12082ba803305bc12082c680273f7c2c489bd0016004c1ad8745093205240318289022a044c014802700fa01ec16d81cf21ce155c10e4013812a00d44de8fdf0c9211d41ca80130c82008400c8fd90702002c1b383690b1218c41918037029e27b4120803306fe00ac5748ba3190631a463880310092164c7bf8c91049a090c62f40379fbe26f432480130c82008400c800b0c621b7401b83830076088c01282410fb6164c019403b81ee024c0ed856d0bc900de4de86dd006a3f7c3248475072a004c320802100323f641c0800b06ce0da4318811502260bdc42180d700fa08a411380370fb60344273859309ea1e9c4df8211006500d64de8fdf0c9211d41ca80130c82008400c800b06ce0da4318825502260bdc03e8095006a1b0c14680370fb6139c3cb4037867a133414040358646095400c8fd9029e27b40d0824104ea00cc638837f0055008600580b508ea0e541b486310c6a04d48528149028e2ab4361811d00420a3407a82c3012603b40ed83530ada083c3ed84e7065d00864218001110a22cc02a856d045a2312009c475137a002c01090a50122052455686c30c820474009402180163edc4f6864908ea0e541b48fdf137a00647ec8021048200ce4828ce480430e041bf837d048200ac5748c71190631a40f1804900421dc2015c381006a012401980311fc219bc33f8663006e420c13b802b1a8900de5e98157176100ce588815715ed00ae06d80331fc2021c337867f01f2198c0158fcf03ad00d66c0815719b900ae0ad866304ee340a00cc2411161002e7ef802b08ea00ac32180190c9a192407386310016090444980351e8202542b6834a8057027400c864906b600740128f408033006431a8001089a390a00ccfdf0c9a19240738631072a0064428884d1082213c42283fd02a620ec2c48f7d0069006632483951fbe19340738631003200842c58f7d0442086c0f881b1006a041401588db07fa238201ac8930132022a015c02b0d9a1b2c367873d0d7a1c5c2708035129625cc11f80d5117d00d611b80cf129e211c48d4021844a008443882eb10d221cc11b85eb03ee04e40a5853503d5006631a80010c920e5432680e70c62006402f805d1fb2051c0748f410c860c440a0807b0006025c166885f020a22241488994805744d40158b6116a618545ad402b8cee05b4774402580fa01ec18f402190be0894420401381fe0492005c4790c920014120808a800b00843118651000a04bc10584190a920a92002c0210ca237a440883150c92189c3078005064e0c0420c81170262004c0158023004a2b5c01a847912660d7c1b084330bfa00ec16a839f03ce002c5988c0105ca00dc59f80bb028e2b7201bc25511360132005c1e7007600cc0a38ed3003202f40058173008a0b945ab4035804a2b5c307803501c601646048ce1199e33dc172825b010900d6011801d217a08340488363004a0c44191860f053218cc226806b03fa08c405782bf0ada000c429803502ee33145d58269198d00d65578bff14260b4406288bc8057016c0b583611981004e002801300b605ac1b080b880270014010862700260b5456d836115a1004e00280250026008a012c35d06b20072011c10700c5004e0f380210ca2001418084190262045c6f48315064e0c4440886490c4e188c30e860f0292051c0128f6f004618cc14b839f00d203c40c0801d06c642f42fe8003041a00d4009908b005605940af808100c230643578481019201d2015c33705ae1054126815d1821008e1cb8aad06c642f405285fd004500960a485d101de3b4c0bc908b004a3dcc81d801c804b0d7c1b085fd030d0016010865110220c5432486270c1e009423c893300560da41b585fd000a231c219813d03360e7c01b8aa3011a261c019811915ca231c14f81471da603245768e0d05ca13dc58e8d1b0136081c41f403780421944012864908f224cc0158369000a231c0cd8119062a10cc1cf88110c4e183c6648cbb19d6336c6018a4903ce0b9412d80d9006601141eb81471da6030a002c02500560da4010865112660c5431386230c3a183c01f803703c6164c06680e5023200141a28a4919a2302c0198044800b00fc01b8021062a164c32880250c9211e43138b15085e00144d6403f80420c54313808c806f24dc0108651062a00943248479085e00dc1648005891a00144944037804a00ac1b480210ca224cc18a86270c1e2b5c1a28937033632b465b8bfb1492051c12d89ed167d00ae01083150c4e0d52012c01d0042) (q (ReplayFast.packedGroup 6 0x7a415e8109113a1d7a00dc0150056000c00b8037000e004c2cf80ec802b00040018017006e440c003805f061203b43058599006617ac00a804300ae1bea00ac0010c16070418d83090c660c0c19a8333065a0c740d185bb06760d1c0c683591ce201a43b740078006001c379800d800211340a38328800f0004001844d060e18cc1d883af07520c2417a8329035a0adc177906301560bfc162802d066a08ac34940038002009c0038013062a00dc881800300660e94184805306060ce4015800d09de0d0417780ed06f2013c376400d80020c5401b85e9096200c406f8018800f000417840038002000c178801280070f1401383a51d4e11ec1fc8455088201040018abf000e00dc2f580310272109c38980b70031001e00083148007000423d831507e50006001803f000600c401480150002001c0138019004a00cc1d1800d0056006c35186cb007219dc7748035026a161c06085451fa20a3401d401b8006006401480250066005401883a3001a00ac0fb84bd00b208dc2ef855d095e011400d860f0dc61ad40d7873704a600f401d84ef09fa13fc59f80d5220e00d401786a0800f000c0038015800600040218021007e00642f08031046e005400d8145005612c42b6802903ee18bc01280330bea0e6c0a586cb004e3ba42c68135018100960018001003200fc014803100ba004c0c590c9004d00860018019002a006c01081a70ca2004c001803f000600c40008029046e07dc021856d108e08c40134021802a006c32880030086000400d8517007e178c0d28ec9006200a411b81f70ada004c4238027089a01a40b34015800600c401a8019005201841488561000600c42ba8043000215b400d87530d9a1a943978073032a40c480a400580d23742001c077000603b40388573002a117c01286891096223c0f788d68007006c00a8005004213bc272908d00e20c6c3198079089a3dcc379813d027e1b0c1af83590c4201f4845806b000501f6038845f0ae6247c16b81ef10a901ae2f181cc804301c403c88010efa1cbc34280ed089a0054002845f0042100c1bc86c280430054038845f0ae6149c2b08845109a212c0dd8840802b15cc03880212192117c00a806a8043008400d807100f220043be872f01da1a14277837d08be11ec2b98f3b00fa07bc03f883107ee055416b407f887e06e203ec01b00e201e4400877d0e5e03b434284ef06fa117c777885510620fdc0aa4021802a237c010807100f220043be872f08be0ea4319801b0bfe01c46e990c9087e03b41be8685106213bc1fb82f88043005446f807100f220043be872f00fa247c342802080fb00542cc88de80f3005414a88df00f2431c46d407980e240cc3bd87030be2006c3c48601052a1b0422f862b1112235c20b83a30bc2040c13681c90466419c476407780e2117c00a857300d701e4427402580e2117c2b98891109a07bc46d4015803601ac142807708ca15cc00d807d002a03b418586b70732236c397868509de3cec476891f0bde178c0534015850a21144448465050a235c1d2807d004a01fc4768e450ef23894212830d0a721ebc09b85ef1db61bdc350838d06461ee43de85e104b206fc11d8239002a1b6415c83c30496028a03fc28500ee38bc360825d10d1009614284230ae6009203ec2850882235a03bc46508461e24038847b100214343bc87170d9201dc09c81d30f5e22dc18983e680ef1e2403888b311ae1c9c4444071803601ae328801280bb194400d404988463d741d2891a804b236c09485f10efe098446b401b80ba006c01b8025006218bc01481f7009a00642ed8237002e009c01f81391e460e9403586cb1e5205a40158e2f0065009600d8025004e00d401480610ac2006c01b80310522371436686ab0e5e1d1c100904f036213bc01582cf0099006e00d88f5004a0a144bb4025802e017200dc025003601741428017109d0096422801b80ba15840128789052a0a7408d804921be1df43bd872f03323f1c38e801a80931194024401b8452017423d8025053a1e2414a811b0726179c30b83f71112037413c82770f7a1ee414d86c106f20bb4095801b0d3e114c86f877d0ef61cf403b8e0300e2430c47640718ae618ac2708071078d01de86f877d0e7a1de444483930236037413b85730eee236c00b8e2f00f223b483284e100e306140da40258ac2179c03b805d1f021df43bd87790e5e1c7436480710bb201f44458fc701ba03f4100877703c608a417683f700fe09540408677004902063d1879f0a1d009623d87b90f7a21a446d837519a206ac717810b004a040203fc1a10cee1a0c459407d80e23e043bc86c90ef61af427784f500fe0684141867711660a3c03e407f89ea13bc03f811b0b4e217c06a88a680ff13d42778f810efa1aac2b081f3044a1d1c0d881ed0b4e229c109860b06a101f679d84c080f322540f788de80ef017422780ed089610fc2b98077052a04b44bb88950b4e213a03bc8f511be09bc46b40098012235a03ac977112a0f6c4274055850e110402a4071928200fc46b888f0b4e212a024c01711bd007e076804906de111c2c1400b8016007a036c00b014101ae005809e809f002c027406180160e2202fc00b02e901760058e4a80b7002c3da405980160aba02bc00b04f9015600581e080a7002c09d40078016001a026c00b0db5) (ReplayFast.packedGroup 5 0x252c1d181bf042e25cc3b18ec101a90036000800d0241005e0008315001e0014001862b128223d44b28859074603aa007c26703ba22b2005c001000e0834002831500060b84008800907e60954009800b115a222414a8ccb0c7635340be817b0ef608bc0b1400b8016003c00ac8d70006004c1ed884a801f00040058323061e001418a800305c218ac0088009000e004c223801511b60e8c00785b104921dec72288ed0c160cb437d88e6802b00140018013046e003c1ed884c801f00040038005062a000c17080110012004c1d181bf042e1cac37b871f0ec63d4c30d8349049a0c0c159876080170004002831500060b8431580110012001c009894111ea25941d18237037e3f144c9832d13190026001845f0025001e00080050012010418a801307e6004400381490836003400f82de800f00040088315000a0fcc004800f029e224c45882890016005c00389948023000400283150481003e00280090082004c7e0876b00460b62005c00106123f3c1b8800f04360d341b083248013000c00080090286052400283150026106c00e845f0342001c23e804b082a0b4c1b890bc8013000418a81a1000a018c0708013013a016c089828900f60dc40ef4005a18e0012003c78900050016001800b0022000c00981d311120044001801303a6001c00288690af60022002c0110006004c0e98007000a23b42bb8008800b38bc0024011800e000c00980110882005400983e707b6235a00ac0130022110444740118002001c001801308be237c14a89231cd20ddc16e400b80020c54008400780020c5419840058006000418a827b00020c54009845f0f12001c3bf865b0ef238943bd871d00aa0a1c002801503a6047c00585f30f721ef429885d9080209ac267401781f6000a002c6970009005600187891166011c45b4011802601d446f400b800623d40238940800f000c79a80031c8a18ec7968f47132617c435440058e5a235a001c001062a013401f8001062a0004001801700260c6c184800701da00dc00a802b0bd2006c02180210032002c16080050066015c0364005800218cc184831b0606068c2388dd1000a00c409a8231031200d41b984d5052205c416584ef054d002e000801b0086000c0038017002216dc0108303061200947f2800b099a11c45b582ef1ed2042444e40258006005c00880190b7600dc00a802b0bd212c488185d906360c64155803300ae0b2c1d18e0b0e0200c431783ba80430004181830905f60c5c17740118006001c00d80430042002e00180170026001c008800a8043000400b831b061218cc30683a908e237440e8876500ca0c8403480670396))) (q (ReplayFast.packedGroup 3 0x852006c00100160c54002800305c200240068001002e002c18a800f000a000c170862b002200240038013002a236c43483a30af618dc3bd871d069e185c47684ef096209241a0836e802b000400b800b062a003c00280030012001c11b801510e20e8c0df88790c161b040584015802e435c001400d8006235c0c7886e8017000418a800f000a000c1708013001603b40068015112a22b4444806f111d005600b80150002005c18a800f001603b4006800500060b8400880130032237c46d87b90f7a01242208261049e01443b683848033000400b8315001e002c076800d000a000c17080110012001c009823700de) (q (ReplayFast.packedGroup 1 0xc54009800305c2003c005800d115a2244444879f0f46223c42f83a305261f042bd82dd13521dec0f38703069e3b1472b88a705ca13742038769017e) (ReplayFast.packedGroup 0 0x41788001002200240038255000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21307 : (runProg 6 (evenMask 217) (s21307,get4 s21307 0) p21307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4642 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6226,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2254,(R Z7195 u80 80),Z2254,Z2254⟩,(R u121 Z3029 121)⟩,⟨⟨(R u68 Z174 68),(R (R Z5312 u62 62) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1469 u30 30),(R Z6502 u92 92),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2458,Z7377,Z2458,Z2458⟩,Z3417⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5669 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z1862 68),Z6801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,(R (R Z7513 u92 92) u95 95),Z2680,Z2680⟩,Z3718⟩,⟨⟨Z811,(R (R Z5850 u62 62) u126 126),Z811,Z811⟩,⟨(R Z2051 u39 39),(R Z7006 u95 95),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2836 117),(R Z7777 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z6294 u80 80),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2294 u106 106),(R (R Z7239 u92 92) u95 95),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u128 Z3089 128)⟩,⟨⟨(R Z249 u14 14),(R Z5407 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2488 128),(R Z7408 u80 80),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3527⟩,⟨⟨(R u4 Z557 4),(R Z5765 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 Z1917 117),Z6874,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2717,Z7554,Z2717,Z2717⟩,Z3759⟩,⟨⟨Z887,Z5958,Z887,Z887⟩,⟨Z2083,Z7062,Z2083,Z2083⟩,⟨Z2897,Z7810,Z2897,Z2897⟩,(R (R (R Z4306 u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),Z88,Z88⟩,⟨(R u121 Z1276 121),(R Z6338 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2349,Z7280,Z2349,Z2349⟩,(R u128 Z3243 128)⟩,⟨⟨(R u4 Z341 4),(R (R Z5492 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1760 u106 106),Z6678,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R (R Z7441 u80 80) u92 92),Z2581,Z2581⟩,Z3583⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z5786 u62 62) u106 106) u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1964,Z6915,Z1964,Z1964⟩,⟨(R u117 Z2739 117),(R (R (R Z7634 u88 88) u92 92) u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩,⟨⟨Z952,(R Z6054 u88 88),Z952,Z952⟩,⟨Z2159,(R (R Z7107 u88 88) u92 92),Z2159,Z2159⟩,(R u121 Z2936 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5208 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1358,(R Z6414 u95 95),Z1358,Z1358⟩,⟨Z2413,Z7317,Z2413,Z2413⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5570 u62 62) u93 93) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1825 4),Z6756,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R Z7471 u80 80),Z2635,Z2635⟩,Z3639⟩,⟨⟨(R u15 Z713 15),Z5811,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z2012 103),(R Z6944 u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2757 53),(R (R Z7699 u92 92) u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3856⟩,⟨⟨(R u4 Z986 4),Z6150,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2223,Z7165,Z2223,Z2223⟩,(R u57 Z2956 57),(R Z4578 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4665 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),Z6238,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2266,(R Z7199 u80 80),Z2266,Z2266⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z202 65),(R (R (R (R Z5338 u62 62) u90 90) u93 93) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1473,(R Z6514 u92 92),Z1473,Z1473⟩,⟨Z2465,Z7385,Z2465,Z2465⟩,Z3425⟩,⟨⟨Z529,(R (R Z5685 u62 62) u126 126),Z529,Z529⟩,⟨Z1871,(R Z6821 u88 88),Z1871,Z1871⟩,⟨Z2693,(R Z7533 u95 95),Z2693,Z2693⟩,Z3726⟩,⟨⟨(R u65 Z843 65),(R (R Z5855 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u39 39),Z7017,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7785 u95 95),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,(R (R Z6306 u80 80) u92 92),Z1198,Z1198⟩,⟨Z2319,(R Z7246 u92 92),Z2319,Z2319⟩,(R Z3102 u92 92)⟩,⟨⟨(R u78 Z263 78),(R Z5412 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u65 Z1694 65),Z6616,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2497 128),(R Z7420 u80 80),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3536⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1937,(R Z6886 u80 80),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z7562,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3763⟩,⟨⟨(R Z913 u86 86),(R Z5986 u92 92),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u121 Z2121 121),(R (R Z7071 u80 80) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z7820,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5136 u62 62) u86 86) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1291,Z6350,Z1291,Z1291⟩,⟨(R (R Z2374 u14 14) u62 62),Z7288,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z5504 u62 62) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1764 u106 106),Z6702,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,(R (R Z7455 u80 80) u95 95),Z2598,Z2598⟩,Z3591⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z5793,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1971,Z6926,Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R (R Z7641 u88 88) u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩,⟨⟨Z961,Z6082,Z961,Z961⟩,⟨Z2193,(R Z7122 u92 92),Z2193,Z2193⟩,(R u121 Z2940 121),Z4496⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5233 u62 62) u93 93) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6434,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2428,(R Z7338 u88 88),Z2428,Z2428⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R Z5576 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1833 4),Z6774,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R Z7476 u80 80),Z2661,Z2661⟩,Z3651⟩,⟨⟨(R u15 Z717 15),(R (R Z5816 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z2021 103),Z6964,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2780 117),(R Z7707 u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3861⟩,⟨⟨(R u68 Z999 68),Z6170,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2233,(R Z7177 u92 92),Z2233,Z2233⟩,(R u57 Z3001 57),(R (R (R Z4584 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1151,(R Z6260 u95 95),Z1151,Z1151⟩,⟨Z2275,Z7212,Z2275,Z2275⟩,Z3061⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5388 u62 62) u90 90) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u15 Z1567 15),(R Z6578 u95 95),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2475 u64 64),Z7390,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3489⟩,⟨⟨Z543,(R (R Z5700 u62 62) u126 126),Z543,Z543⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6851 u95 95),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2703,(R Z7537 u95 95),Z2703,Z2703⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R (R Z5864 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2061 103),Z7029,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2866,(R Z7791 u95 95),Z2866,Z2866⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4722 u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1208 u32 32),(R Z6320 u80 80),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2330,(R Z7260 u95 95),Z2330,Z2330⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z304 u39 39),(R Z5424 u93 93),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1724,Z6634,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7429 u80 80) u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩,⟨⟨(R u68 Z587 68),(R Z5776 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1948,(R Z6902 u80 80),Z1948,Z1948⟩,⟨(R u53 Z2728 53),(R Z7582 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩,⟨⟨Z917,Z6006,Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z7077 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7834,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5176 u62 62) u86 86) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u30 30),Z6370,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z7298 u80 80) u95 95),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5530 u62 62) u93 93) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1790 u39 39),Z6724,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2607,(R (R Z7459 u80 80) u95 95),Z2607,Z2607⟩,Z3596⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5801,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1975,(R (R Z6934 u80 80) u88 88),Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R (R Z7657 u88 88) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩,⟨⟨Z969,(R Z6110 u80 80),Z969,Z969⟩,⟨Z2210,(R Z7139 u95 95),Z2210,Z2210⟩,(R u121 Z2944 121),(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5283 u62 62) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6461 u88 88),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u103 Z2438 103),(R Z7348 u92 92),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5582 u62 62) u93 93) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1838 4),(R (R Z6784 u80 80) u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z7481 u80 80),Z2667,Z2667⟩,Z3690⟩,⟨⟨(R u15 Z721 15),(R (R Z5826 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u103 Z2026 103),(R Z6979 u88 88),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2807 53),(R Z7719 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3868⟩,⟨⟨Z1023,Z6202,Z1023,Z1023⟩,⟨Z2239,Z7184,Z2239,Z2239⟩,(R u57 Z3011 57),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1174,Z6278,Z1174,Z1174⟩,⟨(R Z2290 u106 106),(R (R Z7229 u88 88) u95 95),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5403 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1571,(R Z6586 u95 95),Z1571,Z1571⟩,⟨Z2482,(R (R Z7402 u80 80) u95 95),Z2482,Z2482⟩,Z3498⟩,⟨⟨(R u4 Z548 4),(R Z5753 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6860,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2713,Z7543,Z2713,Z2713⟩,Z3741⟩,⟨⟨Z875,(R (R Z5869 u62 62) u126 126),Z875,Z875⟩,⟨(R u103 Z2066 103),(R Z7042 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2883 u64 64),Z7804,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4732 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1244 57),(R Z6328 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2345,Z7266,Z2345,Z2345⟩,(R Z3233 u64 64)⟩,⟨⟨Z334,Z5473,Z334,Z334⟩,⟨Z1735,Z6658,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3572⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1954,Z6910,Z1954,Z1954⟩,⟨(R u53 Z2735 53),(R Z7599 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩,⟨⟨Z941,Z6022,Z941,Z941⟩,⟨Z2149,Z7087,Z2149,Z2149⟩,⟨(R u121 Z2932 121),Z7843,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4413 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5190 u62 62) u86 86) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1346,Z6382,Z1346,Z1346⟩,⟨(R u15 Z2405 15),(R Z7304 u80 80),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3331⟩,⟨⟨(R u1 Z389 1),(R Z5551 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u103 Z1808 103),Z6743,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2611,(R Z7465 u80 80),Z2611,Z2611⟩,Z3632⟩,⟨⟨(R u15 Z709 15),(R (R Z5805 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z2008 103),(R Z6940 u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2752 117),(R Z7674 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩,⟨⟨(R u4 Z978 4),(R Z6134 u95 95),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2219,(R Z7143 u95 95),Z2219,Z2219⟩,(R u57 Z2949 57),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5305 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1410,(R Z6478 u88 88),Z1410,Z1410⟩,⟨(R Z2450 u79 79),(R Z7366 u95 95),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3384⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5586 u62 62) u93 93) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u68 Z1854 68),(R Z6789 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,(R (R Z7501 u88 88) u92 92),Z2673,Z2673⟩,Z3710⟩,⟨⟨(R u15 Z725 15),(R (R Z5837 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2030,(R Z7002 u95 95),Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z7730 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3882⟩,⟨⟨(R u53 Z1038 53),Z6218,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2243,(R Z7189 u80 80),Z2243,Z2243⟩,(R u57 Z3015 57),Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4644 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1079,Z6228,Z1079,Z1079⟩,⟨Z2256,(R Z7196 u80 80),Z2256,Z2256⟩,(R u121 Z3036 121)⟩,⟨⟨Z175,(R Z5320 u90 90),Z175,Z175⟩,⟨(R Z1470 u30 30),(R Z6506 u92 92),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2459,Z7378,Z2459,Z2459⟩,Z3418⟩,⟨⟨Z493,(R (R (R Z5670 u62 62) u106 106) u126 126),Z493,Z493⟩,⟨(R u68 Z1863 68),Z6802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R Z7517 u92 92),Z2683,Z2683⟩,Z3719⟩,⟨⟨(R u1 Z814 1),(R (R Z5852 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2052 u39 39),(R Z7007 u95 95),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2843 117),(R Z7782 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3967 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6298 u80 80),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2295,(R Z7242 u92 92),Z2295,Z2295⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z250 u14 14),(R Z5408 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1680,Z6606,Z1680,Z1680⟩,⟨Z2491,(R (R Z7412 u80 80) u92 92),Z2491,Z2491⟩,Z3530⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1924,Z6875,Z1924,Z1924⟩,⟨Z2718,Z7557,Z2718,Z2718⟩,Z3760⟩,⟨⟨Z888,(R Z5970 u80 80),Z888,Z888⟩,⟨(R u57 Z2086 57),Z7063,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2902 128),Z7812,(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R (R (R Z4307 u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5100 u62 62) u86 86) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1277 121),(R Z6340 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2350,Z7281,Z2350,Z2350⟩,(R u128 Z3245 128)⟩,⟨⟨(R u4 Z345 4),Z5493,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1761,Z6682,Z1761,Z1761⟩,⟨Z2582,(R (R Z7442 u80 80) u92 92),Z2582,Z2582⟩,Z3585⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5787 u106 106),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1965,(R Z6917 u80 80),Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R (R Z7637 u88 88) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩,⟨⟨Z954,Z6070,Z954,Z954⟩,⟨Z2161,(R (R Z7109 u88 88) u95 95),Z2161,Z2161⟩,(R u121 Z2937 121),Z4480⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5215,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1363,Z6418,Z1363,Z1363⟩,⟨(R u15 Z2414 15),(R (R Z7332 u88 88) u92 92),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z5571 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1827 4),Z6758,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R Z7472 u80 80),Z2639,Z2639⟩,Z3641⟩,⟨⟨(R u15 Z714 15),(R (R Z5812 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z2013 103),(R Z6947 u88 88),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2759 53),(R (R Z7701 u92 92) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3858⟩,⟨⟨(R u4 Z987 4),Z6154,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2224,Z7167,Z2224,Z2224⟩,(R u121 Z2974 121),(R Z4580 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4666 u62 62) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R Z6246 u88 88),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2267,(R Z7200 u80 80),Z2267,Z2267⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z206 65),(R (R Z5339 u90 90) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1564,(R Z6518 u92 92),Z1564,Z1564⟩,⟨Z2467,Z7386,Z2467,Z2467⟩,Z3470⟩,⟨⟨Z535,(R (R Z5691 u62 62) u126 126),Z535,Z535⟩,⟨(R u53 Z1879 53),(R Z6823 u88 88),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,(R Z7534 u95 95),Z2694,Z2694⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R (R Z5858 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2058 103),Z7020,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2847 117),(R Z7787 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R (R Z4181 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4713 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u32 32),(R (R Z6314 u80 80) u95 95),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2320,(R Z7257 u95 95),Z2320,Z2320⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z5413 u62 62) u90 90) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1706,Z6618,Z1706,Z1706⟩,⟨(R Z2502 u80 80),(R (R (R Z7423 u80 80) u88 88) u92 92),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3540⟩,⟨⟨(R u4 Z566 4),(R Z5773 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1939,(R Z6889 u88 88),Z1939,Z1939⟩,⟨(R u53 Z2725 53),(R (R Z7567 u88 88) u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩,⟨⟨(R Z914 u90 90),(R Z5994 u95 95),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u121 Z2123 121),(R (R Z7073 u80 80) u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z7821,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z5155 u62 62) u86 86) u106 106) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1296,(R Z6354 u88 88),Z1296,Z1296⟩,⟨(R u78 Z2378 78),Z7290,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u4 Z352 4),(R (R Z5506 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1765,(R Z6716 u80 80),Z1765,Z1765⟩,⟨Z2599,(R (R Z7456 u80 80) u95 95),Z2599,Z2599⟩,Z3593⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5794 u62 62) u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1972,Z6927,Z1972,Z1972⟩,⟨(R u117 Z2744 117),(R (R Z7654 u88 88) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩,⟨⟨Z964,Z6086,Z964,Z964⟩,⟨Z2194,(R Z7123 u92 92),Z2194,Z2194⟩,(R u121 Z2941 121),Z4504⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5234 u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6442,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u103 Z2429 103),(R Z7339 u88 88),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R Z5578 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1834 4),(R Z6779 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,(R Z7477 u80 80),Z2663,Z2663⟩,Z3675⟩,⟨⟨(R u15 Z718 15),Z5817,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z2023 103),(R (R Z6971 u88 88) u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2782 117),(R Z7708 u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3862⟩,⟨⟨(R u68 Z1006 68),(R Z6174 u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2236,(R Z7179 u95 95),Z2236,Z2236⟩,(R u57 Z3002 57),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4671,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1153,Z6262,Z1153,Z1153⟩,⟨Z2276,Z7221,Z2276,Z2276⟩,Z3068⟩,⟨⟨(R u65 Z213 65),(R Z5390 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1568,(R Z6580 u95 95),Z1568,Z1568⟩,⟨(R Z2477 u64 64),Z7393,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3491⟩,⟨⟨(R Z544 u79 79),Z5702,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u117 Z1903 117),(R Z6852 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,Z7540,Z2704,Z2704⟩,Z3737⟩,⟨⟨Z859,(R (R Z5866 u62 62) u126 126),Z859,Z859⟩,⟨(R u103 Z2062 103),Z7031,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,(R Z7792 u95 95),Z2878,Z2878⟩,Z4236⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4724 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1235,(R Z6322 u80 80),Z1235,Z1235⟩,⟨Z2334,(R Z7261 u95 95),Z2334,Z2334⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u103 Z317 103),(R (R (R Z5429 u62 62) u93 93) u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1726,Z6638,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7430 u80 80) u88 88),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3563⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5778 u106 106),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1949,(R Z6905 u88 88),Z1949,Z1949⟩,⟨(R u53 Z2729 53),(R Z7583 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3782⟩,⟨⟨Z935,Z6010,Z935,Z935⟩,⟨(R Z2131 u106 106),(R Z7078 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),Z7835,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5181 u62 62) u86 86) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1313 u30 30),Z6374,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2401,(R Z7301 u80 80),Z2401,Z2401⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u68 Z373 68),(R (R Z5547 u93 93) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1791 u39 39),(R Z6733 u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2608,(R Z7462 u80 80),Z2608,Z2608⟩,Z3613⟩,⟨⟨(R u15 Z706 15),Z5802,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1976,(R (R Z6935 u80 80) u92 92),Z1976,Z1976⟩,⟨(R u117 Z2749 117),(R Z7662 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩,⟨⟨Z970,(R Z6112 u80 80),Z970,Z970⟩,⟨Z2212,(R Z7140 u95 95),Z2212,Z2212⟩,(R u121 Z2945 121),(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5290 u62 62) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1396,(R Z6462 u88 88),Z1396,Z1396⟩,⟨Z2439,(R Z7350 u92 92),Z2439,Z2439⟩,Z3378⟩,⟨⟨Z436,(R Z5583 u93 93),Z436,Z436⟩,⟨(R u68 Z1848 68),(R Z6785 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R Z7483 u80 80),Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u15 Z722 15),(R (R Z5830 u62 62) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z2027 103),(R (R Z6983 u92 92) u95 95),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2808 53),(R Z7720 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3875⟩,⟨⟨(R u53 Z1027 53),Z6206,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2240,Z7185,Z2240,Z2240⟩,(R u57 Z3012 57),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4685 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6282,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2291 u106 106),(R Z7232 u88 88),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3075 u64 64)⟩,⟨⟨Z225,(R Z5404 u90 90),Z225,Z225⟩,⟨(R u15 Z1572 15),(R Z6588 u95 95),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u128 Z2483 128),(R Z7403 u80 80),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3500⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6861,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2714,Z7546,Z2714,Z2714⟩,Z3743⟩,⟨⟨Z879,(R (R Z5871 u62 62) u126 126),Z879,Z879⟩,⟨Z2070,(R Z7044 u95 95),Z2070,Z2070⟩,⟨(R Z2884 u64 64),Z7805,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5071 u62 62) u86 86) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1245 57),(R Z6330 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,Z7268,Z2346,Z2346⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z5479 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1736,Z6666,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7438 u80 80) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩,⟨⟨Z619,(R Z5782 u106 106),Z619,Z619⟩,⟨Z1961,Z6911,Z1961,Z1961⟩,⟨(R u53 Z2736 53),(R Z7601 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩,⟨⟨Z942,Z6034,Z942,Z942⟩,⟨Z2151,Z7089,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z7844,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4414 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5192 u62 62) u86 86) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1347,Z6386,Z1347,Z1347⟩,⟨Z2407,(R Z7305 u80 80),Z2407,Z2407⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5557 u62 62) u93 93) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1815,Z6745,Z1815,Z1815⟩,⟨Z2613,(R Z7468 u80 80),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u15 Z710 15),Z5807,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z2009 103),(R Z6941 u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2753,(R Z7675 u88 88),Z2753,Z2753⟩,Z3840⟩,⟨⟨(R u4 Z980 4),Z6138,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2220,Z7149,Z2220,Z2220⟩,(R u57 Z2950 57),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5308 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1415 u32 32),(R Z6482 u88 88),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,(R Z7367 u95 95),Z2454,Z2454⟩,Z3412⟩,⟨⟨(R Z462 u14 14),(R Z5663 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u68 Z1857 68),(R Z6790 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,(R (R Z7503 u88 88) u95 95),Z2677,Z2677⟩,Z3712⟩,⟨⟨(R u15 Z765 15),(R (R Z5841 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2042,(R Z7003 u95 95),Z2042,Z2042⟩,⟨(R u53 Z2821 53),(R Z7769 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3883⟩,⟨⟨(R u53 Z1043 53),Z6220,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2245,(R (R Z7190 u80 80) u88 88),Z2245,Z2245⟩,Z3024,Z4619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1082,(R Z6234 u80 80),Z1082,Z1082⟩,⟨Z2258,(R Z7197 u80 80),Z2258,Z2258⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5325 u62 62) u90 90) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1471 u30 30),(R Z6510 u92 92),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2461,Z7383,Z2461,Z2461⟩,Z3420⟩,⟨⟨(R u15 Z512 15),Z5677,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u68 Z1864 68),Z6803,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,(R Z7518 u92 92),Z2684,Z2684⟩,Z3722⟩,⟨⟨(R u1 Z825 1),Z5853,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2053 u39 39),Z7009,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7783 u95 95),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z4152 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4702 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R (R Z6302 u80 80) u88 88),Z1186,Z1186⟩,⟨Z2316,(R Z7244 u92 92),Z2316,Z2316⟩,Z3092⟩,⟨⟨Z251,(R Z5409 u90 90),Z251,Z251⟩,⟨(R u65 Z1689 65),Z6610,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2492 128),(R (R Z7414 u80 80) u95 95),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3531⟩,⟨⟨(R u4 Z561 4),(R Z5768 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1928,Z6878,Z1928,Z1928⟩,⟨(R u53 Z2721 53),Z7558,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩,⟨⟨Z894,Z5974,Z894,Z894⟩,⟨(R u57 Z2089 57),Z7065,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2908 u88 88),Z7813,(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R (R Z5113 u62 62) u86 86) u93 93) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6342 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2353,Z7283,Z2353,Z2353⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z346 4),(R (R Z5497 u62 62) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1762 u106 106),Z6690,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2583,(R (R Z7453 u80 80) u95 95),Z2583,Z2583⟩,Z3586⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1966,(R Z6920 u88 88),Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R (R Z7638 u88 88) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩,⟨⟨Z956,Z6074,Z956,Z956⟩,⟨Z2189,(R Z7112 u88 88),Z2189,Z2189⟩,(R u121 Z2938 121),Z4488⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5220 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1364,Z6426,Z1364,Z1364⟩,⟨(R u15 Z2417 15),(R (R Z7334 u88 88) u95 95),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R Z5574 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1828 4),Z6760,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z7474 u80 80),Z2649,Z2649⟩,Z3642⟩,⟨⟨(R u15 Z715 15),(R (R Z5814 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z2016 103),(R Z6950 u95 95),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2760 53),(R (R Z7702 u92 92) u95 95),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3859⟩,⟨⟨(R u4 Z989 4),Z6158,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2225,(R Z7173 u80 80),Z2225,Z2225⟩,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z4581 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4667 u62 62) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,(R Z6250 u92 92),Z1129,Z1129⟩,⟨Z2268,(R Z7206 u95 95),Z2268,Z2268⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5361 u62 62) u90 90) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u15 Z1565 15),(R Z6526 u92 92),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2469,Z7388,Z2469,Z2469⟩,Z3471⟩,⟨⟨(R Z540 u79 79),Z5698,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u53 Z1888 53),(R Z6826 u88 88),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2697,(R Z7535 u95 95),Z2697,Z2697⟩,Z3730⟩,⟨⟨(R u65 Z849 65),(R (R Z5860 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2059 103),Z7023,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7788 u95 95),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R (R (R Z4182 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4714 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1205,(R (R Z6316 u80 80) u95 95),Z1205,Z1205⟩,⟨Z2321,(R Z7258 u95 95),Z2321,Z2321⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5415 u62 62) u90 90) u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,⟨Z2507,(R (R (R Z7425 u80 80) u88 88) u95 95),Z2507,Z2507⟩,Z3546⟩,⟨⟨(R u68 Z574 68),(R Z5774 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1942,(R Z6892 u95 95),Z1942,Z1942⟩,⟨(R u53 Z2726 53),(R Z7571 u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5998,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 Z2125 121),(R Z7074 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2925 57),Z7825,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z4367⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5163 u62 62) u86 86) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R Z6358 u92 92),Z1302,Z1302⟩,⟨(R u78 Z2383 78),(R (R Z7295 u80 80) u88 88),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u4 Z353 4),Z5507,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1787 u39 39),(R Z6719 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2600,(R (R Z7457 u80 80) u95 95),Z2600,Z2600⟩,Z3594⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z5795,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1973,Z6929,Z1973,Z1973⟩,⟨(R u117 Z2745 117),(R (R Z7655 u88 88) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩,⟨⟨Z966,Z6094,Z966,Z966⟩,⟨Z2195,(R Z7124 u92 92),Z2195,Z2195⟩,(R u121 Z2942 121),(R (R Z4505 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5256 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z6450 u88 88) u92 92),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u103 Z2432 103),(R Z7340 u88 88),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5579 u62 62) u93 93) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1836 4),(R (R Z6781 u80 80) u88 88),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,(R Z7479 u80 80),Z2665,Z2665⟩,Z3677⟩,⟨⟨(R u15 Z719 15),(R (R Z5821 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z2024 103),(R (R Z6973 u88 88) u95 95),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2785 117),(R Z7712 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3863⟩,⟨⟨(R u68 Z1012 68),(R Z6186 u88 88),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2237,Z7182,Z2237,Z2237⟩,(R u57 Z3003 57),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,Z6270,Z1155,Z1155⟩,⟨Z2278,Z7223,Z2278,Z2278⟩,Z3072⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5395 u62 62) u90 90) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u15 Z1569 15),(R Z6581 u95 95),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2479 u64 64),Z7395,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3493⟩,⟨⟨(R Z545 u79 79),(R (R Z5705 u62 62) u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u117 Z1905 117),Z6857,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2705,Z7541,Z2705,Z2705⟩,Z3738⟩,⟨⟨Z864,Z5867,Z864,Z864⟩,⟨(R u103 Z2064 103),Z7032,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2880 u64 64),(R Z7794 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4240⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4730 u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1239 57),(R Z6324 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R Z7262 u95 95),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R u103 Z323 103),(R (R Z5452 u62 62) u126 126),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1729,Z6646,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7431 u80 80) u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3566⟩,⟨⟨Z599,(R Z5779 u106 106),Z599,Z599⟩,⟨Z1951,(R Z6906 u92 92),Z1951,Z1951⟩,⟨(R u53 Z2731 53),(R Z7584 u92 92),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3783⟩,⟨⟨Z938,Z6014,Z938,Z938⟩,⟨Z2140,(R Z7079 u80 80),Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z7837,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5185 u62 62) u86 86) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1341,Z6378,Z1341,Z1341⟩,⟨Z2402,(R Z7302 u80 80),Z2402,Z2402⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z5548 u93 93) u106 106),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u103 Z1802 103),Z6734,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2609,(R Z7463 u80 80),Z2609,Z2609⟩,Z3620⟩,⟨⟨(R u15 Z707 15),Z5803,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z2004 103),(R (R Z6937 u80 80) u95 95),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2750 117),(R Z7669 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩,⟨⟨(R u4 Z973 4),(R Z6122 u88 88),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2216,(R Z7141 u95 95),Z2216,Z2216⟩,Z2946,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5296 u62 62) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1398,(R Z6470 u88 88),Z1398,Z1398⟩,⟨(R u103 Z2441 103),(R Z7364 u95 95),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3380⟩,⟨⟨Z450,(R (R (R Z5584 u62 62) u93 93) u126 126),Z450,Z450⟩,⟨(R u68 Z1851 68),(R Z6787 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2671,(R Z7484 u80 80),Z2671,Z2671⟩,Z3696⟩,⟨⟨(R u15 Z723 15),(R (R Z5833 u62 62) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z2028 103),(R Z6985 u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2810 53),(R Z7723 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3880⟩,⟨⟨(R u53 Z1030 53),Z6210,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2241,Z7186,Z2241,Z2241⟩,(R u57 Z3013 57),(R (R Z4614 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4686 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6284,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2292 u106 106),(R Z7234 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3084 128)⟩,⟨⟨Z228,(R Z5405 u90 90),Z228,Z228⟩,⟨(R u15 Z1573 15),(R Z6590 u95 95),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2485,(R Z7405 u80 80),Z2485,Z2485⟩,Z3503⟩,⟨⟨(R u4 Z554 4),(R Z5760 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6863,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2715,Z7552,Z2715,Z2715⟩,Z3756⟩,⟨⟨Z882,(R (R Z5872 u62 62) u126 126),Z882,Z882⟩,⟨Z2071,Z7047,Z2071,Z2071⟩,⟨(R Z2885 u64 64),Z7808,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),(R Z6334 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z7272,Z2347,Z2347⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z339 4),Z5480,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1741,Z6674,Z1741,Z1741⟩,⟨Z2560,(R (R Z7439 u80 80) u92 92),Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u78 Z632 78),(R Z5783 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1962,Z6912,Z1962,Z1962⟩,⟨(R u117 Z2737 117),Z7616,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩,⟨⟨Z944,Z6038,Z944,Z944⟩,⟨Z2154,Z7091,Z2154,Z2154⟩,⟨(R u121 Z2934 121),Z7849,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4415 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5198 u90 90) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1348,Z6394,Z1348,Z1348⟩,⟨(R u15 Z2408 15),Z7314,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3341⟩,⟨⟨(R u1 Z395 1),(R Z5558 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1818,(R Z6749 u80 80),Z1818,Z1818⟩,⟨Z2623,(R Z7469 u80 80),Z2623,Z2623⟩,Z3635⟩,⟨⟨(R u15 Z711 15),Z5808,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z2010 103),(R Z6942 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2754 53),(R Z7678 u88 88),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩,⟨⟨(R u4 Z982 4),Z6146,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2221,Z7152,Z2221,Z2221⟩,(R u57 Z2954 57),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5310 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1419 u32 32),(R Z6486 u88 88),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2455,(R Z7368 u95 95),Z2455,Z2455⟩,Z3413⟩,⟨⟨Z464,(R Z5666 u106 106),Z464,Z464⟩,⟨(R u68 Z1859 68),(R Z6794 u88 88),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z7506 u88 88),Z2678,Z2678⟩,Z3713⟩,⟨⟨(R u15 Z767 15),(R (R Z5845 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2044,(R Z7004 u95 95),Z2044,Z2044⟩,⟨(R u117 Z2833 117),(R Z7772 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3884⟩,⟨⟨(R u117 Z1062 117),Z6222,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2248,(R (R Z7191 u80 80) u92 92),Z2248,Z2248⟩,(R u121 Z3027 121),Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,(R Z6236 u80 80),Z1088,Z1088⟩,⟨Z2264,(R Z7198 u80 80),Z2264,Z2264⟩,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z180 1),(R (R Z5337 u90 90) u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1472 u30 30),(R Z6512 u92 92),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,Z7384,Z2463,Z2463⟩,Z3422⟩,⟨⟨Z517,(R (R Z5678 u62 62) u126 126),Z517,Z517⟩,⟨Z1865,(R (R Z6818 u88 88) u92 92),Z1865,Z1865⟩,⟨Z2692,(R Z7520 u92 92),Z2692,Z2692⟩,Z3725⟩,⟨⟨(R u65 Z840 65),Z5854,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2054 u39 39),Z7014,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2845 117),(R Z7784 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4163 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4704 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,(R (R Z6304 u80 80) u88 88),Z1195,Z1195⟩,⟨Z2318,(R Z7245 u92 92),Z2318,Z2318⟩,(R u128 Z3095 128)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5410 u62 62) u90 90) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u65 Z1692 65),Z6614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2494 128),(R Z7416 u80 80),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3534⟩,⟨⟨(R u4 Z563 4),(R Z5769 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1935,Z6884,Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z7561,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3762⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5982 u88 88),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z7070 u80 80) u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7818,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4351⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5114 u86 86) u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1290,(R Z6344 u80 80),Z1290,Z1290⟩,⟨Z2359,Z7284,Z2359,Z2359⟩,(R u128 Z3295 128)⟩,⟨⟨(R u4 Z347 4),(R (R Z5501 u62 62) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1763 u106 106),Z6694,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R (R Z7454 u80 80) u95 95),Z2585,Z2585⟩,Z3589⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z5789,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1968,(R Z6923 u95 95),Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R Z7640 u88 88) u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3809⟩,⟨⟨Z958,Z6078,Z958,Z958⟩,⟨Z2191,(R Z7120 u92 92),Z2191,Z2191⟩,(R u121 Z2939 121),Z4491⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5228 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1381,Z6430,Z1381,Z1381⟩,⟨(R u15 Z2420 15),(R Z7337 u88 88),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5575 u62 62) u93 93) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1831 4),Z6773,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R Z7475 u80 80),Z2660,Z2660⟩,Z3644⟩,⟨⟨(R u15 Z716 15),Z5815,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z2018 103),Z6952,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2763 53),(R (R Z7703 u92 92) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3860⟩,⟨⟨(R u4 Z990 4),Z6162,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2230,(R Z7176 u88 88),Z2230,Z2230⟩,(R u57 Z3000 57),(R (R (R Z4582 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4668 u62 62) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R Z6258 u95 95),Z1135,Z1135⟩,⟨Z2274,Z7209,Z2274,Z2274⟩,Z3052⟩,⟨⟨(R u65 Z208 65),(R (R (R (R Z5380 u62 62) u90 90) u106 106) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1566,(R Z6570 u95 95),Z1566,Z1566⟩,⟨Z2472,Z7389,Z2472,Z2472⟩,Z3488⟩,⟨⟨(R Z541 u79 79),Z5699,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u53 Z1891 53),(R Z6850 u95 95),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2699,(R Z7536 u95 95),Z2699,Z2699⟩,Z3733⟩,⟨⟨(R u65 Z851 65),(R (R Z5862 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2060 103),Z7028,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2859,(R Z7789 u95 95),Z2859,Z2859⟩,(R (R (R Z4184 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z4716 u62 62) u126 126),Z35,Z35⟩,⟨(R Z1207 u32 32),(R Z6318 u80 80),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2325,(R Z7259 u95 95),Z2325,Z2325⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z281,(R (R (R Z5417 u62 62) u90 90) u126 126),Z281,Z281⟩,⟨Z1715,Z6630,Z1715,Z1715⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7428 u80 80) u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3547⟩,⟨⟨(R u68 Z581 68),(R Z5775 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1945,Z6901,Z1945,Z1945⟩,⟨(R u53 Z2727 53),(R Z7576 u88 88),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3778⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z6002,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u121 Z2126 121),(R Z7076 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z7833,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5170 u62 62) u86 86) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1310 u30 30),(R Z6366 u95 95),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u78 Z2389 78),(R (R Z7296 u80 80) u92 92),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u68 Z361 68),(R (R Z5508 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1789,(R Z6722 u95 95),Z1789,Z1789⟩,⟨Z2602,(R (R Z7458 u80 80) u95 95),Z2602,Z2602⟩,Z3595⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5800 u62 62) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1974,(R Z6932 u80 80),Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R (R Z7656 u88 88) u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3828⟩,⟨⟨Z967,Z6106,Z967,Z967⟩,⟨Z2198,(R Z7126 u92 92),Z2198,Z2198⟩,(R u121 Z2943 121),(R (R Z4506 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1391 u92 92),(R (R Z6458 u88 88) u95 95),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u103 Z2435 103),(R (R Z7344 u92 92) u95 95),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z5581 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1837 4),(R (R Z6782 u80 80) u92 92),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,(R Z7480 u80 80),Z2666,Z2666⟩,Z3689⟩,⟨⟨(R u15 Z720 15),Z5822,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z2025 103),(R Z6975 u88 88),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2806,(R Z7716 u92 92),Z2806,Z2806⟩,Z3866⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z6188 u88 88),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2238,Z7183,Z2238,Z2238⟩,(R u57 Z3010 57),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6274,Z1167,Z1167⟩,⟨(R Z2289 u106 106),(R (R Z7227 u88 88) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5401 u62 62) u90 90) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u15 Z1570 15),(R Z6582 u95 95),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2481,(R (R Z7399 u80 80) u88 88),Z2481,Z2481⟩,Z3495⟩,⟨⟨Z546,(R (R Z5707 u62 62) u126 126),Z546,Z546⟩,⟨(R u117 Z1907 117),Z6858,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,Z7542,Z2707,Z2707⟩,Z3739⟩,⟨⟨Z869,(R (R Z5868 u62 62) u126 126),Z869,Z869⟩,⟨(R u103 Z2065 103),(R Z7038 u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2881 u64 64),Z7803,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4731 u62 62) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),(R Z6326 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,(R Z7263 u95 95),Z2344,Z2344⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5471 u62 62) u106 106) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1734,Z6654,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7432 u80 80) u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u15 Z614 15),(R Z5780 u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1952,(R Z6908 u95 95),Z1952,Z1952⟩,⟨(R u53 Z2732 53),(R Z7586 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩,⟨⟨Z940,Z6018,Z940,Z940⟩,⟨Z2147,(R Z7080 u80 80),Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z7838,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z5188 u62 62) u86 86) u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1342,Z6380,Z1342,Z1342⟩,⟨Z2404,(R Z7303 u80 80),Z2404,Z2404⟩,Z3317⟩,⟨⟨Z387,(R (R (R (R Z5549 u62 62) u93 93) u106 106) u126 126),Z387,Z387⟩,⟨(R u103 Z1803 103),(R Z6736 u88 88),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2610,(R Z7464 u80 80),Z2610,Z2610⟩,Z3629⟩,⟨⟨(R u15 Z708 15),Z5804,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u103 Z2007 103),(R Z6939 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2751 117),(R Z7673 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩,⟨⟨(R u4 Z976 4),(R Z6126 u92 92),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2217,(R Z7142 u95 95),Z2217,Z2217⟩,(R u57 Z2948 57),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5297,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1409,(R Z6474 u88 88),Z1409,Z1409⟩,⟨(R u103 Z2444 103),(R Z7365 u95 95),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3382⟩,⟨⟨Z456,(R Z5585 u93 93),Z456,Z456⟩,⟨(R u68 Z1853 68),(R Z6788 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,(R Z7486 u80 80),Z2672,Z2672⟩,Z3707⟩,⟨⟨(R u15 Z724 15),(R (R Z5835 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u103 Z2029 103),(R Z6990 u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2817 53),(R Z7728 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩,⟨⟨(R u53 Z1032 53),Z6212,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2242,(R Z7188 u80 80),Z2242,Z2242⟩,(R u57 Z3014 57),(R (R Z4616 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4688 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1178 u88 88),Z6286,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2293,(R Z7235 u88 88),Z2293,Z2293⟩,Z3086⟩,⟨⟨Z244,(R (R (R Z5406 u62 62) u90 90) u126 126),Z244,Z244⟩,⟨Z1659,(R Z6592 u95 95),Z1659,Z1659⟩,⟨(R u128 Z2486 128),(R Z7407 u80 80),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3505⟩,⟨⟨(R u4 Z555 4),(R Z5764 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u117 Z1914 117),Z6871,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2716,Z7553,Z2716,Z2716⟩,Z3758⟩,⟨⟨Z885,Z5923,Z885,Z885⟩,⟨Z2082,Z7050,Z2082,Z2082⟩,⟨Z2891,Z7809,Z2891,Z2891⟩,(R (R (R Z4305 u62 62) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5083 u86 86) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1254 57),(R Z6336 u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2348,Z7279,Z2348,Z2348⟩,Z3237⟩,⟨⟨(R u4 Z340 4),(R (R Z5486 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1744,Z6677,Z1744,Z1744⟩,⟨Z2576,(R (R Z7440 u80 80) u92 92),Z2576,Z2576⟩,Z3581⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1963,Z6914,Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z7621,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩,⟨⟨Z948,(R Z6042 u80 80),Z948,Z948⟩,⟨Z2157,Z7092,Z2157,Z2157⟩,(R u121 Z2935 121),(R (R (R Z4416 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5206 u62 62) u90 90) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1349,(R Z6402 u88 88),Z1349,Z1349⟩,⟨(R u15 Z2411 15),Z7315,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3351⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5564 u62 62) u93 93) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u4 Z1822 4),(R Z6755 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z7470 u80 80),Z2634,Z2634⟩,Z3637⟩,⟨⟨(R u15 Z712 15),(R (R Z5809 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u103 Z2011 103),(R Z6943 u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2756 53),(R Z7682 u88 88),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩,⟨⟨(R u4 Z984 4),Z6148,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2222,Z7159,Z2222,Z2222⟩,(R u57 Z2955 57),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5311,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1420 u32 32),(R (R Z6498 u92 92) u95 95),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2456,Z7373,Z2456,Z2456⟩,Z3415⟩,⟨⟨(R Z466 u14 14),(R Z5667 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u68 Z1860 68),Z6798,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R Z7510 u88 88),Z2679,Z2679⟩,Z3716⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5848 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2047,(R Z7005 u95 95),Z2047,Z2047⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7776 u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3885⟩,⟨⟨(R u117 Z1065 117),Z6224,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2253,(R (R Z7193 u80 80) u95 95),Z2253,Z2253⟩,(R u121 Z3028 121),Z4636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21307 ok21307)
