import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s17159 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136347495612494) (lf 90119) (lf 90119)) (node (lf 94905178124558541550665770) (lf 891803990382592038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16443547829) (lf 1035922479140667420)) (node (node (lf 98966248267908) (lf 1022398488668962828) (lf 98966248267908) (lf 98966248267908)) (lf 14027399365) (lf 3162383) (lf 1135032458745249820)) (node (node (lf 3288670247) (lf 1044959919260631078) (lf 3288670247) (lf 3288670247)) (lf 1892579) (lf 3457387) (lf 1116988373153038382)) (node (node (lf 11216124826914795094032) (lf 96763197653006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 16980517101) (lf 95666572099630) (lf 1116991672091082804))) (node (node (node (lf 122887) (lf 138546921832526) (lf 122887) (lf 122887)) (node (lf 12685058221) (lf 891816086486958140) (lf 12685058221) (lf 12685058221)) (lf 66527500640313) (lf 98959670804508)) (node (node (lf 33537319477261) (lf 124806918242318) (lf 33537319477261) (lf 33537319477261)) (lf 62128917192783) (lf 3440941) (lf 810742494819418156)) (node (node (lf 12416589993) (lf 1022435875286089788) (lf 12416589993) (lf 12416589993)) (lf 8781695141208057757862) (lf 3187075) (lf 1026916381008625710)) (node (node (lf 12081062050) (lf 846758097967349780) (lf 12081062050) (lf 12081062050)) (lf 8523735119) (lf 125351036895237) (lf 131948912230454))) (node (node (node (lf 1646737) (lf 1117018059967332448) (lf 1646737) (lf 1646737)) (node (lf 12617973936) (lf 13959397456) (lf 12617973936) (lf 12617973936)) (lf 1040507) (lf 131948911968284)) (node (node (lf 87650737709102135901454371) (lf 15233974294) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16376332436) (lf 3309881) (lf 1080958476085575724)) (node (node (lf 90673421238059478307651620) (lf 1044959922616074328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 136904835915977) (lf 9060335621) (lf 1026919677798334516)) (node (node (lf 103916265447589) (lf 12616957974) (lf 103916265447589) (lf 103916265447589)) (lf 8892402629997261095088) (lf 9060728910) (lf 138546921832502))) (node (node (node (lf 5435957263) (lf 9150666049822886068324) (lf 5435957263) (lf 5435957263)) (lf 109964519030918) (lf 1720444884832075838) (lf 8456355868)) (node (node (lf 6641602578041397330052) (lf 1022413883442593828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16711884953) (lf 3342681) (lf 9150666019036560490540)) (node (node (lf 26941189316623) (lf 846753701934104588) (lf 26941189316623) (lf 26941189316623)) (lf 109412288176133264657432618) (lf 125353251864604) (lf 1026919677798645812)) (node (node (lf 93696104730988573316399126) (lf 114354578505760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1859763) (lf 1135039056553410672) (lf 138546787385402)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495694414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11585104751532957909034) (lf 96763197767728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 8121147495) (lf 94566456066076)) (node (node (lf 3825410071) (lf 1022413881831981068) (lf 3825410071) (lf 3825410071)) (lf 15638077641) (lf 3211543) (lf 1135033558256893980)) (node (node (lf 3825541157) (lf 1022431476434206768) (lf 3825541157) (lf 3825541157)) (lf 107598678076773038304280644) (lf 3441009) (lf 1135002771931119662)) (node (node (lf 11879702673) (lf 12616957966) (lf 11879702673) (lf 11879702673)) (lf 15906676909) (lf 95666572345390) (lf 125351036928054))) (node (node (node (lf 1368199) (lf 1135032458745249878) (lf 1368199) (lf 1368199)) (node (lf 138551150149804) (lf 118759872987196) (lf 138551150149804) (lf 138551150149804)) (lf 136905775456473) (lf 98962489376796)) (node (node (lf 51129237020685) (lf 15234465806) (lf 51129237020685) (lf 51129237020685)) (lf 12396716465226540187664) (lf 3178801) (lf 94561892745260)) (node (node (lf 3154485291) (lf 1859646) (lf 3154485291) (lf 3154485291)) (lf 66527500755045) (lf 3416479) (lf 1080959576537169966)) (node (node (lf 31339638464533) (lf 891794096254402580) (lf 31339638464533) (lf 31339638464533)) (lf 16040911023) (lf 8926511158) (lf 126450683084854))) (node (node (node (lf 7379454317793767374980) (lf 1117019159478976608) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 5033746499) (lf 14020088513050675347548) (lf 5234966556)) (node (node (lf 11476983971) (lf 124807186710550) (lf 11476983971) (lf 11476983971)) (lf 48934106488855) (lf 3473723) (lf 94566456344620)) (node (node (lf 97318390243469) (lf 15571116136) (lf 97318390243469) (lf 97318390243469)) (lf 136905372803273) (lf 138547525812229) (lf 98964502691892)) (node (node (lf 103915996881045) (lf 1044949469739221014) (lf 103915996881045) (lf 103915996881045)) (lf 974965) (lf 138547525812310) (lf 131948912164922))) (node (node (node (lf 5436088337) (lf 1117018060370149476) (lf 5436088337) (lf 5436088337)) (lf 4899528773) (lf 3514795) (lf 136347495612444)) (node (node (lf 1368103) (lf 1022425978070679588) (lf 1368103) (lf 1368103)) (lf 53332555800657) (lf 3408225) (lf 1135001672554086444)) (node (node (lf 91277957943849737030778894) (lf 891789698207891468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1958115) (lf 131948911755271) (lf 1135006070466150452)) (node (node (lf 66524279136281) (lf 13959299104) (lf 66524279136281) (lf 66524279136281)) (lf 8121131109) (lf 1135043454599921784) (lf 125352782102586)))) (node (node (node (node (lf 172037) (lf 1080990361923141710) (lf 172037) (lf 172037)) (node (lf 68723570860085) (lf 8560226100085774745656) (lf 68723570860085) (lf 68723570860085)) (lf 8523800663) (lf 95662746484764)) (node (node (lf 3825475609) (lf 124803965747212) (lf 3825475609) (lf 3825475609)) (lf 15839396036) (lf 3244321) (lf 131949851967516)) (node (node (lf 7046897705) (lf 15235153968) (lf 7046897705) (lf 7046897705)) (lf 9003074085041039229092) (lf 3391859) (lf 95665968037934)) (node (node (lf 16174686381) (lf 13288128526) (lf 16174686381) (lf 16174686381)) (lf 1957999) (lf 1035926879402246196) (lf 126450682937398))) (node (node (node (lf 1187975) (lf 126452293746774) (lf 1187975) (lf 1187975)) (node (lf 69823216672815) (lf 108857825738814) (lf 69823216672815) (lf 69823216672815)) (lf 136904835801273) (lf 1116991671687872540)) (node (node (lf 53328528777233) (lf 1022407285298987028) (lf 53328528777233) (lf 53328528777233)) (lf 131955422724240) (lf 3375413) (lf 1026915279751790636)) (node (node (lf 3959775243) (lf 124807858061382) (lf 3959775243) (lf 3959775243)) (lf 66528037642341) (lf 3539325) (lf 98961281433652)) (node (node (lf 93091568007182266614972436) (lf 4161011734) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 13577312605488510992464) (lf 126450682773509) (lf 8456503350))) (node (node (node (lf 9887652990688889487364) (lf 1135039055815114848) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1459205866317692932) (lf 114852565098911132447113276) (lf 126450682773532)) (node (node (lf 55528894341157) (lf 15234465814) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348809) (lf 3547567) (lf 1116987273641721900)) (node (node (lf 6936768500368374268044) (lf 7305577262904345001996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8855486620552901755048) (lf 98965106622492) (lf 1116991671688085556)) (node (node (lf 9002857884217955877012) (lf 11811553312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 974899) (lf 138546787385349) (lf 6443155514))) (node (node (node (lf 14027202705) (lf 9298276032309361573990) (lf 14027202705) (lf 14027202705)) (lf 5973286981) (lf 3227913) (lf 126450683084828)) (node (node (lf 96218610196643) (lf 15235055652) (lf 96218610196643) (lf 96218610196643)) (lf 1585320401323098192) (lf 3424613) (lf 810743598894448686)) (node (node (lf 1071953480082866342) (lf 81366008102926) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1941613) (lf 8455946245) (lf 1026919679543509044)) (node (node (lf 12416622761) (lf 15570108448) (lf 12416622761) (lf 12416622761)) (lf 7852564533) (lf 783720896249823260) (lf 126452293746746)))) (node (node (node (node (lf 1220741) (lf 1135039055815114830) (lf 1220741) (lf 1220741)) (node (lf 33538661785629) (lf 103360267534396) (lf 33538661785629) (lf 33538661785629)) (lf 7986667575) (lf 1080959575597105180)) (node (node (lf 14564139161) (lf 15233892366) (lf 14564139161) (lf 14564139161)) (lf 44535523139655) (lf 3195173) (lf 783720897055146028)) (node (node (lf 15637749927) (lf 1022435875017654328) (lf 15637749927) (lf 15637749927)) (lf 108203214782563847118798886) (lf 3408249) (lf 1116988373153349678)) (node (node (lf 3691421747) (lf 936830091722489876) (lf 3691421747) (lf 3691421747)) (lf 7584210991) (lf 98964502642695) (lf 8456355894))) (node (node (node (lf 1187973) (lf 1135043453861691478) (lf 1187973) (lf 1187973)) (node (lf 12617973936) (lf 118753430536254) (lf 12617973936) (lf 12617973936)) (lf 9187586568371679461560) (lf 5234933788)) (node (node (lf 1297089471455658000) (lf 1022425976996937748) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 14564237461) (lf 3424567) (lf 94566456148012)) (node (node (lf 95669055742114) (lf 124808529150032) (lf 95669055742114) (lf 95669055742114)) (lf 108807751488355205353373736) (lf 3441023) (lf 98964502659124)) (node (node (lf 101716973740181) (lf 11811553302) (lf 101716973740181) (lf 101716973740181)) (lf 132507057660081) (lf 9060401230) (lf 125352782102582))) (node (node (node (lf 9961448974183116652550) (lf 138546921832544) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1646789) (lf 139104597409980) (lf 8456192028)) (node (node (lf 99517413499043) (lf 124807186710560) (lf 99517413499043) (lf 99517413499043)) (lf 12691792317210438467608) (lf 3342673) (lf 9298185928430976794668)) (node (node (lf 8707709974640019669132) (lf 76969974956044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 892971) (lf 9060171804) (lf 1080962874132316212)) (node (node (lf 34638307581975) (lf 103360267517984) (lf 34638307581975) (lf 34638307581975)) (lf 2007267) (lf 125353252077668) (lf 125351037239354))) (node (node (node (lf 83417800140907063963435012) (lf 1117024657439916144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7047159881) (lf 3178765) (lf 8456503324)) (node (node (lf 1035923583082487942) (lf 1022425978204897318) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 843875) (lf 3424615) (lf 95663283453998)) (node (node (lf 26941189365801) (lf 114354578259982) (lf 26941189365801) (lf 26941189365801)) (lf 8389501029) (lf 94567060471852) (lf 9150666023434607001652)) (node (node (lf 136901614280857) (lf 11006607396) (lf 136901614280857) (lf 136901614280857)) (lf 16712114357) (lf 94563234840604) (lf 1135043453861691450))))) (node (node (node (node (node (lf 155655) (lf 138546787303502) (lf 155655) (lf 155655)) (node (lf 11585104751533025091634) (lf 936839987327385638) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 2007221) (lf 1080958476085461020)) (node (node (lf 10256777027746147745798) (lf 124803965173772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 14564270277) (lf 3195157) (lf 125352782102556)) (node (node (lf 3825541159) (lf 15235072038) (lf 3825541159) (lf 3825541159)) (lf 1859779) (lf 3285391) (lf 1135002771930955822)) (node (node (lf 11879702701) (lf 11811553294) (lf 11879702701) (lf 11879702701)) (lf 1974509) (lf 1135002772535476270) (lf 1135006070600597556))) (node (node (node (lf 188423) (lf 126450683084886) (lf 188423) (lf 188423)) (node (lf 16980091061) (lf 108864268189756) (lf 16980091061) (lf 16980091061)) (lf 13872496543863466164312) (lf 98959939239964)) (node (node (lf 51129505521677) (lf 124807857881102) (lf 51129505521677) (lf 51129505521677)) (lf 53331750412305) (lf 3457325) (lf 810742497369554988)) (node (node (lf 15637815465) (lf 124807186972732) (lf 15637815465) (lf 15637815465)) (lf 9076843046387410583718) (lf 3219847) (lf 9298194936729743179822)) (node (node (lf 1482805) (lf 846758099980615700) (lf 1482805) (lf 1482805)) (lf 8523735087) (lf 125351036895239) (lf 136347495612470))) (node (node (node (lf 1384601) (lf 1135032458745249888) (lf 1384601) (lf 1384601)) (node (lf 1597507) (lf 14496268376) (lf 1597507) (lf 1597507)) (lf 1007675) (lf 136347495350300)) (node (node (lf 11208532131) (lf 124805575901206) (lf 11208532131) (lf 11208532131)) (lf 134154915709076) (lf 3359035) (lf 1135001672419328044)) (node (node (lf 90673421238059478307651596) (lf 15235481688) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 136905372803301) (lf 125353386082309) (lf 1035926877187293236)) (node (node (lf 103916265447573) (lf 114354578505750) (lf 103916265447573) (lf 103916265447573)) (lf 1085498367919390896) (lf 9060483158) (lf 5772001338))) (node (node (node (lf 2214731789) (lf 9298240002412830916708) (lf 2214731789) (lf 2214731789)) (lf 1035937878814244998) (lf 3162371) (lf 6443155484)) (node (node (lf 8412490009117514285188) (lf 1022418281489170468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 136354006106264) (lf 3277149) (lf 9298239971626505338924)) (node (node (lf 34637904994319) (lf 8560136003903971360780) (lf 34637904994319) (lf 34637904994319)) (lf 1958125) (lf 125353386082332) (lf 1035926877187604532)) (node (node (lf 1515577) (lf 118753161887776) (lf 1515577) (lf 1515577)) (lf 135256306630834) (lf 131950456062064) (lf 8456503354)))) (node (node (node (node (lf 1597603) (lf 138546787385422) (lf 1597603) (lf 1597603)) (node (lf 1548349) (lf 11811668016) (lf 1548349) (lf 1548349)) (lf 8121147479) (lf 810743593928343580)) (node (node (lf 5972893719) (lf 1022418279878557708) (lf 5972893719) (lf 5972893719)) (lf 15638143177) (lf 3293463) (lf 126452293746716)) (node (node (lf 7046766629) (lf 1022435874480783408) (lf 7046766629) (lf 7046766629)) (lf 107598678076773038304280612) (lf 3457393) (lf 95665967972398)) (node (node (lf 16174686383) (lf 6174523406) (lf 16174686383) (lf 16174686383)) (lf 2072813) (lf 98961281417221) (lf 138546787074102))) (node (node (node (lf 1630343) (lf 125352782102614) (lf 1630343) (lf 1630343)) (node (lf 34638576148527) (lf 1044938474623041596) (lf 34638576148527) (lf 34638576148527)) (lf 136905775456441) (lf 1026919677798285340)) (node (node (lf 51131384569877) (lf 127558583386126) (lf 51131384569877) (lf 51131384569877)) (lf 12396716473473078722576) (lf 3211569) (lf 94563234922540)) (node (node (lf 3959791659) (lf 15235317828) (lf 3959791659) (lf 3959791659)) (lf 57731273498665) (lf 3441021) (lf 9298276001523035996206)) (node (node (lf 33538661720085) (lf 114359142055956) (lf 33538661720085) (lf 33538661720085)) (lf 131957436235950) (lf 9060728886) (lf 131948912312374))) (node (node (node (lf 1006739467) (lf 1135033558256894048) (lf 1006739467) (lf 1006739467)) (lf 13356277955) (lf 14020088513050675347516) (lf 5771837468)) (node (node (lf 12013854883) (lf 124807857881110) (lf 12013854883) (lf 12013854883)) (lf 12618104419557713788998) (lf 3522875) (lf 1135001672419557420)) (node (node (lf 103915728511117) (lf 666609712812425228) (lf 103915728511117) (lf 103915728511117)) (lf 136905372803241) (lf 94567060045852) (lf 98961818501172)) (node (node (lf 9002857885867424759972) (lf 13959299094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 958563) (lf 9060728918) (lf 136347495546938))) (node (node (node (lf 5436219409) (lf 1135032458879664228) (lf 5436219409) (lf 5436219409)) (lf 5436416071) (lf 3383707) (lf 138546787303452)) (node (node (lf 56628540153895) (lf 1022431475628900388) (lf 56628540153895) (lf 56628540153895)) (lf 53332555800609) (lf 3473761) (lf 810743594331045934)) (node (node (lf 97318524510375) (lf 114358605185036) (lf 97318524510375) (lf 97318524510375)) (lf 1958059) (lf 131950455947292) (lf 98964503003188)) (node (node (lf 11511025036863824265240) (lf 14496235552) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8121131061) (lf 136347898544135) (lf 1080990361923141690)))) (node (node (node (node (lf 303109) (lf 1135033558256894030) (lf 303109) (lf 303109)) (node (lf 33539064438813) (lf 114361557975096) (lf 33539064438813) (lf 33539064438813)) (lf 8523800631) (lf 95663954444316)) (node (node (lf 5972959257) (lf 1044959917515800588) (lf 5972959257) (lf 5972959257)) (lf 13960249484) (lf 3277089) (lf 1135043453861691420)) (node (node (lf 11342766245) (lf 1022420481854636088) (lf 11342766245) (lf 11342766245)) (lf 9003074083391570215076) (lf 3424627) (lf 1026916379263762478)) (node (node (lf 16174686377) (lf 846758097832902676) (lf 16174686377) (lf 16174686377)) (lf 7584211047) (lf 1135006070465789957) (lf 131948912164918))) (node (node (node (lf 1253511) (lf 1117024657037197398) (lf 1253511) (lf 1253511)) (node (lf 1432213954964668462) (lf 13288128574) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 1121531563521933528) (lf 1135006070465789980)) (node (node (lf 1297054836503805968) (lf 1022408384810631188) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 5839151171) (lf 3424565) (lf 1080958476085542956)) (node (node (lf 11745468587) (lf 1044959921408114758) (lf 11745468587) (lf 11745468587)) (lf 66527500738601) (lf 3359103) (lf 98961818304564)) (node (node (lf 93091568025196665124454420) (lf 846766893925957654) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 13577312605488510992432) (lf 126450682773511) (lf 1080989262411497526))) (node (node (node (lf 9887652997286160605188) (lf 131949851967584) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 13490495683) (lf 16980541676) (lf 131948912001052)) (node (node (lf 88253503491431971867082756) (lf 127558583386134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 66526963769431) (lf 3342661) (lf 1135001672419639340)) (node (node (lf 8707709976289488486564) (lf 666609716838957068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9150634525732254580904) (lf 9060139036) (lf 1135006070466002996)) (node (node (lf 34638441930791) (lf 12348489760) (lf 34638441930791) (lf 34638441930791)) (lf 679987) (lf 138547525812320) (lf 126450683002938))) (node (node (node (lf 1543675923) (lf 1117019159881777254) (lf 1543675923) (lf 1543675923)) (lf 7047028805) (lf 3260681) (lf 131948912312348)) (node (node (lf 127005338427555) (lf 1022413883576811558) (lf 127005338427555) (lf 127005338427555)) (lf 1585320401323098144) (lf 3457381) (lf 95661404373038)) (node (node (lf 130853696299178) (lf 108856348950542) (lf 130853696299178) (lf 130853696299178)) (lf 7584194661) (lf 8455946247) (lf 8855473082258443518004)) (node (node (lf 12416622745) (lf 6936723459416915230756) (lf 12416622745) (lf 12416622745)) (lf 16980582645) (lf 810742494416699420) (lf 1117024657037197370)))) (node (node (node (node (lf 1351813) (lf 131949851967566) (lf 1351813) (lf 1351813)) (node (lf 68723570810925) (lf 12616974396) (lf 68723570810925) (lf 68723570810925)) (lf 16712130791) (lf 1116988373152940060)) (node (node (lf 18143888187405) (lf 124805575901198) (lf 18143888187405) (lf 18143888187405)) (lf 44535523106831) (lf 3227941) (lf 783720899605282860)) (node (node (lf 11879653541) (lf 124806918537272) (lf 11879653541) (lf 11879653541)) (lf 108203214782563297027211302) (lf 3424633) (lf 1135002771931267118)) (node (node (lf 3959857203) (lf 81370034733076) (lf 3959857203) (lf 3959857203)) (lf 8523735143) (lf 98965107228724) (lf 6443155510))) (node (node (node (lf 1646725) (lf 136347898544214) (lf 1646725) (lf 1646725)) (node (lf 1540280) (lf 753726) (lf 1540280) (lf 1540280)) (lf 1121531562716496056) (lf 5771804700)) (node (node (lf 1297089471455625232) (lf 1022431474555158548) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 16443449493) (lf 3473719) (lf 94564442914860)) (node (node (lf 1417261) (lf 1044959922079203408) (lf 1417261) (lf 1417261)) (lf 132506789404901) (lf 3473791) (lf 98961281466420)) (node (node (lf 103915996995749) (lf 936849882931986454) (lf 103915996995749) (lf 103915996995749)) (lf 132506789224625) (lf 9060483150) (lf 1135033558256894006))) (node (node (node (lf 1140973581) (lf 8855473108646722584676) (lf 1140973581) (lf 1140973581)) (lf 1876165) (lf 1720444884832141422) (lf 6443089948)) (node (node (lf 125906229436579) (lf 124807857881120) (lf 125906229436579) (lf 125906229436579)) (lf 12691900403601495359512) (lf 3424599) (lf 1026915281496997932)) (node (node (lf 8707709976289488437388) (lf 76971988221964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 909355) (lf 9060335644) (lf 1116991671688151092)) (node (node (lf 93696104730989123407855654) (lf 1044938474622779424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2007219) (lf 125353386295396) (lf 126450683084858))) (node (node (node (lf 10182728842672787832836) (lf 1135039055949430896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 13490512069) (lf 3195149) (lf 1035953265466703900)) (node (node (lf 1035923583015338118) (lf 1022431475763118118) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 811075) (lf 3457383) (lf 95663954542638)) (node (node (lf 26941189365777) (lf 91265639432206) (lf 26941189365777) (lf 26941189365777)) (lf 7315693613) (lf 1135001672419213317) (lf 9298239976024551850036)) (node (node (lf 16711622825) (lf 792724800056721446) (lf 16711622825) (lf 16711622825)) (lf 2072821) (lf 94563771711516) (lf 136347898544186))))) (node (node (node (node (node (lf 155659) (lf 8456421454) (lf 155659) (lf 155659)) (node (lf 11585104751533025091626) (lf 91265639628838) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 2023543) (lf 1116987273641295900)) (node (node (lf 1677910037) (lf 1022407284762116108) (lf 1677910037) (lf 1677910037)) (lf 15638012101) (lf 3227925) (lf 1080990361923141660)) (node (node (lf 7046766631) (lf 1022418282294476848) (lf 7046766631) (lf 7046766631)) (lf 1859747) (lf 3375473) (lf 95665967808558)) (node (node (lf 132503030849709) (lf 936852081955274766) (lf 132503030849709) (lf 132503030849709)) (lf 16175177901) (lf 1135002772669693998) (lf 5234966582))) (node (node (node (lf 319495) (lf 138546787385430) (lf 319495) (lf 319495)) (node (lf 16980091053) (lf 114361826410556) (lf 16980091053) (lf 16980091053)) (lf 13872496543863466164280) (lf 98961281417244)) (node (node (lf 51131384602653) (lf 124808529051662) (lf 51131384602653) (lf 51131384602653)) (lf 62128917192777) (lf 3522861) (lf 9297969755648862617644)) (node (node (lf 15637881001) (lf 15235252284) (lf 15637881001) (lf 15637881001)) (lf 1908841) (lf 3375485) (lf 1035923580263383086)) (node (node (lf 33538930286629) (lf 103364025614356) (lf 33538930286629) (lf 33538930286629)) (lf 16175194343) (lf 131950455947318) (lf 138546787303478))) (node (node (node (lf 1646745) (lf 125352782102624) (lf 1646745) (lf 1646745)) (lf 4765294659) (lf 2072701) (lf 138546787041308)) (node (node (lf 11476967587) (lf 124805710135318) (lf 11476967587) (lf 11476967587)) (lf 16376168596) (lf 3391803) (lf 94566456180780)) (node (node (lf 90673421238057828838834188) (lf 127558583386204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 136904835899593) (lf 126452897726469) (lf 1080962874132086836)) (node (node (lf 101716973625493) (lf 6174523414) (lf 101716973625493) (lf 101716973625493)) (lf 1085498367650955440) (lf 138546787303429) (lf 6443089978))) (node (node (node (lf 3288473613) (lf 1080989263351119972) (lf 3288473613) (lf 3288473613)) (lf 126457260597382) (lf 3195139) (lf 125351037157404)) (node (node (lf 8412526037914533249156) (lf 1022420480512458788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68725987057693) (lf 3318163) (lf 1080958477025542188)) (node (node (lf 34637770711055) (lf 103363488743436) (lf 34637770711055) (lf 34637770711055)) (lf 1941731) (lf 126452897726492) (lf 1080962874132398132)) (node (node (lf 66524279136309) (lf 6174523424) (lf 66524279136309) (lf 66524279136309)) (lf 2007157) (lf 1135043453861691397) (lf 1035953265466703930)))) (node (node (node (node (lf 106663500628100) (lf 8456503374) (lf 106663500628100) (lf 106663500628100)) (node (lf 33539064504365) (lf 891809489417191472) (lf 33539064504365) (lf 33539064504365)) (lf 8121147447) (lf 95661135872028)) (node (node (lf 2214797333) (lf 1022425976460066828) (lf 2214797333) (lf 2214797333)) (lf 14027366541) (lf 3178785) (lf 1117024657037197340)) (node (node (lf 3825606697) (lf 124806381666352) (lf 3825606697) (lf 3825606697)) (lf 107598678076771388835266596) (lf 3482023) (lf 95663954772014)) (node (node (lf 11879686313) (lf 507918) (lf 11879686313) (lf 11879686313)) (lf 16980484269) (lf 98961281417223) (lf 5772001334))) (node (node (node (lf 204817) (lf 1080990361923141718) (lf 204817) (lf 204817)) (node (lf 69823216705591) (lf 12617220156) (lf 69823216705591) (lf 69823216705591)) (lf 136905775325369) (lf 1035926877187244060)) (node (node (lf 51131384569869) (lf 1859598) (lf 51131384569869) (lf 51131384569869)) (lf 16174948553) (lf 3244337) (lf 94563771793452)) (node (node (lf 3959808043) (lf 1022431477910601798) (lf 3959808043) (lf 3959808043)) (lf 66528037642343) (lf 3473789) (lf 1116988373556199470)) (node (node (lf 93091568025198314593337380) (lf 9932865556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1974385) (lf 9060483130) (lf 136347495694390))) (node (node (node (lf 5033287691) (lf 126452293746784) (lf 5033287691) (lf 5033287691)) (lf 124258103099587) (lf 14020088513050675216444) (lf 6442926108)) (node (node (lf 12013887651) (lf 124808529051670) (lf 12013887651) (lf 12013887651)) (lf 12618104419557713788950) (lf 3211583) (lf 94566456410156)) (node (node (lf 103915460010125) (lf 6936642381429482881036) (lf 103915460010125) (lf 103915460010125)) (lf 9150666052579048063176) (lf 95666437472284) (lf 1026919677798498356)) (node (node (lf 9002857885867424759956) (lf 15570108438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 958547) (lf 126452897726560) (lf 138546787237946))) (node (node (node (lf 11879456909) (lf 9298240003512342544486) (lf 11879456909) (lf 11879456909)) (lf 5973286983) (lf 3178761) (lf 8456421404)) (node (node (lf 56628540203047) (lf 124805576359972) (lf 56628540203047) (lf 56628540203047)) (lf 53332555735073) (lf 3490145) (lf 810743596881182766)) (node (node (lf 96768768688294) (lf 1044912086343974924) (lf 96768768688294) (lf 96768768688294)) (lf 1859755) (lf 136348502523932) (lf 9150611980239078457396)) (node (node (lf 11511308765289750265880) (lf 127550328897568) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8389566565) (lf 136348502573176) (lf 1117019159478976570)))) (node (node (node (node (lf 565253) (lf 126452293746766) (lf 565253) (lf 565253)) (node (lf 68723570860077) (lf 972878680756518968) (lf 68723570860077) (lf 68723570860077)) (lf 7986798679) (lf 1026916379263352860)) (node (node (lf 12416393365) (lf 15234859020) (lf 12416393365) (lf 12416393365)) (lf 15839395980) (lf 3326241) (lf 136347898544156)) (node (node (lf 11879653543) (lf 1022425979412856888) (lf 11879653543) (lf 11879653543)) (lf 57731273252903) (lf 3252619) (lf 1035923578652721198)) (node (node (lf 16174686353) (lf 81368021467156) (lf 16174686353) (lf 16174686353)) (lf 8523751535) (lf 1135006071204577332) (lf 136347495546934))) (node (node (node (lf 1384583) (lf 1135039055815114838) (lf 1384583) (lf 1384583)) (node (lf 12685090993) (lf 1044949469739221054) (lf 12685090993) (lf 12685090993)) (lf 1121531563521933496) (lf 98964502642716)) (node (node (lf 10625756950164750401552) (lf 1022418280415428628) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 5839151123) (lf 3473717) (lf 1116987273641377836)) (node (node (lf 11611234467) (lf 15235334214) (lf 11611234467) (lf 11611234467)) (lf 66528037642313) (lf 3383707) (lf 98962489393204)) (node (node (lf 103916265447603) (lf 936839987327189014) (lf 103916265447603) (lf 103916265447603)) (lf 13577312605488510795824) (lf 138547525812282) (lf 1117018059967332406))) (node (node (node (lf 11611021453) (lf 1135043453861691488) (lf 11611021453) (lf 11611021453)) (lf 1614019) (lf 139104597409980) (lf 136347495383068)) (node (node (lf 88255274378863047984037892) (lf 1859606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53332287348761) (lf 3457359) (lf 94566456492076)) (node (node (lf 8707655931444491223180) (lf 81373255860236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9150666052578913616040) (lf 3892543493) (lf 98964502855732)) (node (node (lf 34638441930775) (lf 103358254252064) (lf 34638441930775) (lf 34638441930775)) (lf 111830139851395718072385586) (lf 9060728928) (lf 138546787303482))) (node (node (node (lf 5570224147) (lf 1135033558391292006) (lf 5570224147) (lf 5570224147)) (lf 5973352521) (lf 3293449) (lf 136347495694364)) (node (node (lf 783718705347707014) (lf 1022420480646676518) (lf 783718705347707014) (lf 783718705347707014)) (lf 1585320401323032608) (lf 3359079) (lf 95663954509870)) (node (node (lf 130853696299174) (lf 96760244731918) (lf 130853696299174) (lf 130853696299174)) (lf 8389533805) (lf 9060728860) (lf 9298194940028278063156)) (node (node (lf 16711622837) (lf 846766894060372004) (lf 16711622837) (lf 16711622837)) (lf 16712114405) (lf 94561624227868) (lf 1135039055815114810)))) (node (node (node (node (lf 1613957) (lf 1135043453861691470) (lf 1613957) (lf 1613957)) (node (lf 68723570810909) (lf 107764756545596) (lf 68723570810909) (lf 68723570810909)) (lf 16645021926) (lf 1135002771930857500)) (node (node (lf 33537319477269) (lf 124805710135310) (lf 33537319477269) (lf 33537319477269)) (lf 12322920481182758551622) (lf 3309861) (lf 9297942734051098345516)) (node (node (lf 12416524453) (lf 15235219512) (lf 12416524453) (lf 12416524453)) (lf 9076870068535266394310) (lf 3449251) (lf 95665968119854)) (node (node (lf 3959873587) (lf 9932374036) (lf 3959873587) (lf 3959873587)) (lf 7449927759) (lf 9060335670) (lf 125351037157430))) (node (node (node (lf 1253521) (lf 138546921832534) (lf 1253521) (lf 1253521)) (node (lf 1540272) (lf 15570108478) (lf 1540272) (lf 1540272)) (lf 1121530463204868280) (lf 6442893340)) (node (node (lf 10625756950164750401552) (lf 124804502618132) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 16376332484) (lf 3227961) (lf 1026915279751823404)) (node (node (lf 33538393350181) (lf 15235416144) (lf 33538393350181) (lf 33538393350181)) (lf 136904835916005) (lf 3506559) (lf 98961818337332)) (node (node (lf 103915996995733) (lf 103358254252054) (lf 103915996995733) (lf 103915996995733)) (lf 1085498367919587536) (lf 126452897726542) (lf 1135039055815114806))) (node (node (node (lf 2214731791) (lf 9298194966416557129828) (lf 2214731791) (lf 2214731791)) (lf 1630279) (lf 14093884496544902529086) (lf 131948912164892)) (node (node (lf 99517413531813) (lf 1859616) (lf 99517413531813) (lf 99517413531813)) (lf 12691900407449987383320) (lf 3227993) (lf 8855473077860397006892)) (node (node (lf 1433647) (lf 1044912086343483404) (lf 1433647) (lf 1433647)) (lf 811051) (lf 9060401180) (lf 1135006070466068532)) (node (node (lf 93696104730989123407855638) (lf 12616957984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2023651) (lf 1135033558995271782) (lf 131948912312378))) (node (node (node (lf 10182836931263069331460) (lf 1135043453995942008) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 14027399367) (lf 3244301) (lf 1080989262411497500)) (node (node (lf 1384489) (lf 1022435873809694758) (lf 1384489) (lf 1384489)) (lf 811043) (lf 3309929) (lf 1026916379263451182)) (node (node (lf 62125695688749) (lf 11140382734) (lf 62125695688749) (lf 62125695688749)) (lf 8389500973) (lf 1135001673158066220) (lf 1080962875072053300)) (node (node (lf 16711622809) (lf 96768163708966) (lf 16711622809) (lf 16711622809)) (lf 16980549813) (lf 94564442800156) (lf 138546921832506))))) (node (node (node (node (node (lf 286731) (lf 131948912312398) (lf 286731) (lf 286731)) (node (lf 11585104750433446281258) (lf 11140579366) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 8523817079) (lf 1135001672419213340)) (node (node (lf 2214797335) (lf 1022408384273760268) (lf 2214797335) (lf 2214797335)) (lf 14564335817) (lf 3277077) (lf 1117019159478976540)) (node (node (lf 3288670245) (lf 1022425978875985968) (lf 3288670245) (lf 3288670245)) (lf 57731139018789) (lf 3408241) (lf 95663954706478)) (node (node (lf 11879702697) (lf 103360267517966) (lf 11879702697) (lf 11879702697)) (lf 1941733) (lf 95666438127662) (lf 6442926134))) (node (node (node (lf 581639) (lf 8456503382) (lf 581639) (lf 581639)) (node (lf 139100905971885) (lf 972880879779774524) (lf 139100905971885) (lf 139100905971885)) (lf 13872496543863466033208) (lf 98961818288156)) (node (node (lf 33537050976269) (lf 124809065988110) (lf 33537050976269) (lf 33537050976269)) (lf 12396644407632502259728) (lf 3457327) (lf 810742499382820908)) (node (node (lf 1400875) (lf 124807857881150) (lf 1400875) (lf 1400875)) (lf 62129454243941) (lf 3391869) (lf 9298239972726016966702)) (node (node (lf 33538930286613) (lf 81370034978836) (lf 33538930286613) (lf 33538930286613)) (lf 16175194287) (lf 138547525812278) (lf 125351037239350))) (node (node (node (lf 1646761) (lf 1080990361923141728) (lf 1646761) (lf 1646761)) (lf 5570601027) (lf 68727329235005) (lf 8456159260)) (node (node (lf 12013838499) (lf 124806918242326) (lf 12013838499) (lf 12013838499)) (lf 48934106587159) (lf 3440955) (lf 1135001672419491884)) (node (node (lf 95119232770189) (lf 1859676) (lf 95119232770189) (lf 95119232770189)) (lf 136904835899561) (lf 131950455947269) (lf 1135006070465839156)) (node (node (lf 134702591025317) (lf 108857825738774) (lf 134702591025317) (lf 134702591025317)) (lf 1085497268139327664) (lf 138546787303431) (lf 126450682937402))) (node (node (node (lf 3288604689) (lf 9298276031209849946212) (lf 3288604689) (lf 3288604689)) (lf 1646665) (lf 3416479) (lf 131948912230428)) (node (node (lf 8412526040113757855876) (lf 1022424878559035428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 191321466445852) (lf 3375457) (lf 9298276000423524368428)) (node (node (lf 91277957943850287122169894) (lf 76971988467724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1941675) (lf 131948911755269) (lf 1116991671688233012)) (node (node (lf 66524279136297) (lf 507936) (lf 66524279136297) (lf 66524279136297)) (lf 8389599349) (lf 1135043453861691399) (lf 1135032458745249850)))) (node (node (node (node (lf 106501) (lf 125352782102606) (lf 106501) (lf 106501)) (node (lf 33539064504349) (lf 936849882932035640) (lf 33539064504349) (lf 33539064504349)) (lf 8523800679) (lf 95661404307484)) (node (node (lf 3825410069) (lf 1022435872064864268) (lf 3825410069) (lf 3825410069)) (lf 15906513037) (lf 3211553) (lf 1135039055815114780)) (node (node (lf 7046832169) (lf 1044959919931719728) (lf 7046832169) (lf 7046832169)) (lf 9003074085041039229124) (lf 3359091) (lf 1135002771931185198)) (node (node (lf 11879686289) (lf 108857825738766) (lf 11879686289) (lf 11879686289)) (lf 1941677) (lf 98965106835508) (lf 6443089974))) (node (node (node (lf 79791760605869320014184452) (lf 1135033558256894038) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 69823216705583) (lf 127555966140476) (lf 69823216705583) (lf 69823216705583)) (lf 136905641238745) (lf 1080962874132037660)) (node (node (lf 53328528777241) (lf 124804502044692) (lf 53328528777241) (lf 53328528777241)) (lf 16174948497) (lf 3309873) (lf 94564442882092)) (node (node (lf 3959775267) (lf 1022435875957178438) (lf 3959775267) (lf 3959775267)) (lf 66527500754985) (lf 3506557) (lf 1135002772065714222)) (node (node (lf 93091568025198314593337364) (lf 127553281785876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 62129454063665) (lf 125353386082362) (lf 138546787385398))) (node (node (node (lf 9887580933094851559428) (lf 1117024657037197408) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1613893) (lf 14020088513050138345532) (lf 125351036928028)) (node (node (lf 1351717) (lf 124809065988118) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 3350935) (lf 1026915279752134700)) (node (node (lf 130303739076749) (lf 666609714825691148) (lf 130303739076749) (lf 130303739076749)) (lf 9150666052579048063144) (lf 95666571690012) (lf 1080962874132250676)) (node (node (lf 9002839869819446395028) (lf 936845484885409824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 958515) (lf 131950455947360) (lf 8456355898))) (node (node (node (lf 14026940557) (lf 1080990362862747750) (lf 14026940557) (lf 14026940557)) (lf 7047028807) (lf 3211529) (lf 125351037239324)) (node (node (lf 88859811084653856798556166) (lf 1044959919126413348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287299617) (lf 3375461) (lf 9297969756748374245422)) (node (node (lf 1071953480082866342) (lf 9395994636) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 130857723248810) (lf 138547525812252) (lf 9298185932829023305780)) (node (node (lf 11511308765289616048152) (lf 753696) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 8389566517) (lf 138547525828732) (lf 1135033558256894010)))) (node (node (node (node (lf 1155205) (lf 1117024657037197390) (lf 1155205) (lf 1155205)) (node (lf 68723570860061) (lf 12348784696) (lf 68723570860061) (lf 68723570860061)) (lf 7986798647) (lf 1035923578652311580)) (node (node (lf 14563877013) (lf 124804502028302) (lf 14563877013) (lf 14563877013)) (lf 15839297676) (lf 3424547) (lf 138546921832476)) (node (node (lf 12416524455) (lf 1022431476971077688) (lf 12416524455) (lf 12416524455)) (lf 108203214782563847118798918) (lf 3375481) (lf 1080959575597514798)) (node (node (lf 1466419) (lf 891794094777696276) (lf 1466419) (lf 1466419)) (lf 7584211023) (lf 98964502642693) (lf 138546787237942))) (node (node (node (lf 1646727) (lf 131949851967574) (lf 1646727) (lf 1646727)) (node (lf 12617973936) (lf 13959299134) (lf 12617973936) (lf 12617973936)) (lf 1121531563521802424) (lf 3892756508)) (node (node (lf 1297089471455658008) (lf 1022420479438716948) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 16443449541) (lf 3408183) (lf 1135001672419295276)) (node (node (lf 11745452195) (lf 1022435876628267088) (lf 11745452195) (lf 11745452195)) (lf 66528037642281) (lf 3408255) (lf 1135006070465806388)) (node (node (lf 101716973740197) (lf 91265639432214) (lf 101716973740197) (lf 101716973740197)) (lf 132507191877809) (lf 9060728890) (lf 1135032458745249846))) (node (node (node (lf 94567664820356) (lf 136347898544224) (lf 94567664820356) (lf 94567664820356)) (lf 15369543875) (lf 16980541628) (lf 138546787074076)) (node (node (lf 95119098552483) (lf 124806918242336) (lf 95119098552483) (lf 95119098552483)) (lf 66526963769369) (lf 3244369) (lf 9150611975841031946284)) (node (node (lf 8707709976289488486540) (lf 846753699786391564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 909421) (lf 3892543495) (lf 1035926877187522612)) (node (node (lf 31339772698647) (lf 891816085010481184) (lf 31339772698647) (lf 31339772698647)) (lf 2023669) (lf 1035953267681312868) (lf 8456421434))) (node (node (node (lf 1220629) (lf 9298276037806919712880) (lf 1220629) (lf 1220629)) (lf 7047094345) (lf 3326217) (lf 138546787385372)) (node (node (lf 1035920284480454790) (lf 124805710331942) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 827491) (lf 3408231) (lf 1135002771930923054)) (node (node (lf 1450033) (lf 4161011726) (lf 1450033) (lf 1450033)) (lf 7584194605) (lf 94567060160556) (lf 1035926878798266420)) (node (node (lf 136901614280873) (lf 103365099356196) (lf 136901614280873) (lf 136901614280873)) (lf 2040053) (lf 94561892663324) (lf 131949851967546)))) (node (node (node (node (lf 1105927) (lf 136347898544206) (lf 1105927) (lf 1105927)) (node (lf 68723570745373) (lf 7674737350748855124028) (lf 68723570745373) (lf 68723570745373)) (lf 2039929) (lf 95665967710236)) (node (node (lf 51129505521685) (lf 124806381305870) (lf 51129505521685) (lf 51129505521685)) (lf 1712209) (lf 3309863) (lf 783720901618548780)) (node (node (lf 15637749925) (lf 1022431477239513148) (lf 15637749925) (lf 15637749925)) (lf 9076870068535266394278) (lf 3473785) (lf 9298185929530488422446)) (node (node (lf 12148170915) (lf 96766955749396) (lf 12148170915) (lf 12148170915)) (lf 7449927727) (lf 9060483126) (lf 126450683002934))) (node (node (node (lf 1384593) (lf 1080989262411497568) (lf 1384593) (lf 1384593)) (node (lf 1507504) (lf 118761215164496) (lf 1507504) (lf 1507504)) (lf 1024123) (lf 125351036895260)) (node (node (lf 2617548835) (lf 15234924564) (lf 2617548835) (lf 2617548835)) (lf 14497120404) (lf 3277113) (lf 1035922479140782124)) (node (node (lf 26941055082509) (lf 124809066020952) (lf 26941055082509) (lf 26941055082509)) (lf 136905372803303) (lf 3539327) (lf 98962489425972)) (node (node (lf 99517816152213) (lf 103360267517974) (lf 99517816152213) (lf 99517816152213)) (lf 1085498367919587504) (lf 138547525812302) (lf 131949851967542))) (node (node (node (lf 3288473615) (lf 1035953267077333092) (lf 3288473615) (lf 3288473615)) (lf 56630687948871) (lf 1720444884832141374) (lf 138546787237916)) (node (node (lf 125906229502117) (lf 1022408385884373028) (lf 125906229502117) (lf 125906229502117)) (lf 16711885001) (lf 3277145) (lf 9298194935630231552044)) (node (node (lf 34637904994343) (lf 9395503116) (lf 34637904994343) (lf 34637904994343)) (lf 614443) (lf 9060483100) (lf 98964502921268)) (node (node (lf 93696104703966975552176150) (lf 108856349278240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2023603) (lf 126452897923174) (lf 136347495694394))) (node (node (node (lf 12147957909) (lf 124803965108236) (lf 12147957909) (lf 12147957909)) (lf 14564270279) (lf 3260685) (lf 1117018059967332380)) (node (node (lf 2751782949) (lf 124805710577702) (lf 2751782949) (lf 2751782949)) (lf 1876195) (lf 3391851) (lf 1035923578652409902)) (node (node (lf 11215841098488869093392) (lf 936845484885409806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16175177957) (lf 94567060717612) (lf 9298276004821570879540)) (node (node (lf 1116994424494424216) (lf 7674674288259443916838) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 2007269) (lf 1026915279751708700) (lf 6443155534))))))
set_option maxRecDepth 524288 in
private def p17159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ac53f44ed888213b2272c09514890816221820486130bdc1844079802201e218bc2f9062d035600980d484a300541284051801e0142027c00f009d014e00780528107008c041405980420162077c02501dd01f6008807c80f7004403d44e18886292222fc44108bd0c6617c831887ab14d41ea44d18a6a13d223fc50308fd121628a8484894b134425243618a1a0d8226cc50d0a15030628e80c089a7147428d44b38a3a12ca267c4cf09a512be26784e0893f133c26c449d89ca13f224bc4e5095d11de272849e88eb139424e40098a460022231c52108c50f5628783d48183125c060402f88ee00ba237c475005d11b6237802e88cb11b4017400988ca002254ac39305f22a52100c4430401082622182088407110c10142078886081a224c43f0891114621f8450889f10fc227430b85ee0c2a186c2f706192666181899895bf0c0456f4abf82662afa54bc2ff152d29e60158a7895ef0e845474a6f822629ba534c01914d103d601480f481ef00a407b40fb805203ea131c02b04c50986015826084cb00ac13240f9805203e2071c01b01c50936181824c81030064040431185fe0c42191c30106450c861808320863f0c0418f431d86020c72070c01b01c1039e00d80e681cb006c0724a57887e295a189c2ff06252b6e1bf8ada88c7118c0044af587ee10d252fc39b0631281e1fa8343086527861bd80d10281269e182836d01ca05524c6c3f705c210da417c40f082220ba21ec98d02c2281a187c3f514be0c3a21dc43b07ae10f24b3c967134e026c4f2499984fe0a0c126499787ee0f8a4b8c99912e20a6c4cb495992b2265405489e492ef277c4bb829b13c12b961fb82df0865132e095822d0a66132c2688ae488d710fc2354af383160e9c0ba4ab385f20e7c20b8af28a4f2acc2934af381da0c6222ec43f08b907b604781ec95e30bdc27784b1061606b419281e308692bbe1f68379089710fc2254aed86022bb225ac4b509471434251444d887e1132527c12d149d2bb619f841b15bd2bae06889f694f70cfc1d283be88bb112c53d845c89ab143426a44c3802e007414b446b88d6130a574c1a107c52b9e221812d04560802572c53f153513ce0fa823e89e306b4279850d09691286278851d09412b8e25384c895c303fc4804ad9805e2b640294adf874a0c7a56ec3a703160efa56dc2ff07ea0d0c18744d78a1a13ca238c51508e200ba24ac4d9016a133c24a449989ae00ba069c02f0932034a294c4f10a3a14aa288c5290a220f52241c52309051a9e35382110d892b66566846e95af124405e4a7380e6020a23dc0b314e611ea56ac40f082e1f02569c19b033a1cda25cc51d09712b461f885138a3a144c1ea44dd8a2a1372240c52109012b3e11587c0959b148c23d4acb833a1eba564c22d045e1bda24cc49908dd12de52984b6958f0b74239c02f08e6137a26bc4d708e12b1613a809305de0b7415584dd09af145426b45db846a0efa24dc515093517662ec85db00912b0e04c8048958306540c98048957f06141d38172957b041c0694abb888608b42764ab9825604bc06944db8a3a136a55bc099024201c40244a8189a2132a27dc50d09f514ce221822d1501117629984c3088211741e88200956b1b742924ab38a5213a2541c2f915052ac6207839b08b52abe12f8316955b0c9c1d9445787f6115a249c493155711cc01744bd8922145425e44c189ca1302554c39508b514061d383c286c314041b0446788ce149a235c46b0a4a112a553c25b05212a9616782c088c3110423044ed8826117a234c46909d92a8e1ca841308b52a860bb823695330df454c845a953f05dc1da4a9d87461104209823108b92a6e220840f0736117218dc2f906352a66542844e952f04640898310952b0c9c18c4a9389f214e2548c303060a0032547c41108b52a361d98a8b8a4e14a42834505948e1412544c395150f110422e4a8594f614ca27cc51d09f12a0e12f831a950306741004a7f825a06741044a7d87f6114a22dc44108b529ee29a8524894f143425341ed83da00bc25f84738a0611ca53cc24b04c529de00d81130186039253ac48314e7148c2474a71803202540244a6f8186038a536c26504f609f41484a6b8052045c0244a69812a0202533c05714cb04cc1c7836e93e327c41d789e8829b053402b4a45838a020202bc01700ad1266291849890b7044c01480c301ed20460fd81fd00911dce14480488dbb14d4261437186e221ba262c441033a104c1048a5508b90dc634287eb08822044299853708d6119c29284c506e221b41c5834f0416089411186dd0ee604ac0cd820686e30b9410b844f089a29141b8837907ca0fbc42d86dc94c7110411783a3025a118452a8204949b0bdc1f8837b149929861c683fb044a1152416c2ff061d2046220882d102210441d0845a94bf0a0c21943f387e6115a12bc2570019297606e804890b71dcc42d8a5b81be296617f825b0625295e1f7837d0436112a528c44114ad292e2208a5108d6149452584c508ce14dc52bc45f08c20f241ab844a9497080c1e78a4a94ab14dc529c5290989294622084c30a66080c1e8845e949f066c1004a4d81a20c32525c20506b2112a27fc441074604a422e83610a6e14a427f4a49833a081a523c5350a6529161be844f043e1a121a7c3fb08b10d361a68047069d) (ReplayFast.packedGroup 6 0xca433e4ba7974e0bbc176893e974f24e41758936974b0bfc182811f01c9148601c803f00de01c42904ba386020c0c1314943928624f417788dc97430064548468785fe0c0433f868d064e1a1a5cfc53714a6080a440c8811122026c45e4881813e028c4404b9d8ce20c9c3394497892e05fa08ec11d01c92e6e14483bb173301c41584b31872a101c5434aaf88022cc2239c47305b127d61c4882c81c3045c07b40c3818603821fdc3fb155d27ce0368056936727d44f981d91365153604b808087730fa42a643b787720edc1b74b97902201241a5843a972b104c5434b93874a0cfc1de4b91864a29ca5c7c379171b0ca437e434f87020d3a1e3cb0708b50f161e3836307892e2e17c851a94fb0e0453e4b898a5a13641d84ad788e22b5a5c3c33108452e161fb8aae97072a0429f8a8694b30ffc52c4617874a185a255cacd09552bf62118afd062d2e06543835b04012d8e269850881af035c3094b4d84be2bdc29d84d50539035e06b861e965b04ac10040d787ca035c29b8b2d0c3a0f9c1f6861b0c2a2c545588616965b0f94557438b87162d0a578c12b0be129b619281770765035e23383e501ae2abc30e40d787ce0fb406b861b0c2a186452dc25b15b51c061ca840706622dec54346f3871e2cb20dfc0d7037e1bcc57746fd8a7614e426b84d3061610940678af0837f035c0df86f3842e1bea217c3df039506fe06b837508960f941f383ef0dda1c4c17f825b14e60e1c5538313058a06fc2178718888f1bcc29d42cd84b60e1c18981c90589037e06f838902a5035e1ba80d7059a0b9437c844907ce1c02166c0d706ea0b34223469996c614e2223c44708950b3634c840305991a665c1860a8a9b0cc418442cd81ae0dd41668449088f0f9c30d42cd81ae0b342238375072a185430d8331080e116c29d853909b2134c1d882e908450d1e26b8b4c859b296c5c240d7859a0dd406b820b089e112c17283e514d90d161c38291052e20b40378347068a012206bc2cd06ea0fdc06b82e50df211241f68aa70df9035e1fb854f0a9a183c34c8af915de0af41608b85042209541c7860b03ea01fc53f8b8100aa012400680d7033e072a5c0c15b01b20032536caef0d311be61728217089d1bce26c83b28d332a9c30a42cd8d320dd41ca8b87079a0f241f682cd045a1bcc22782e50c191bce1e683c907da0fbc166821717010b361fb82cf0df21bf458a8a6d08b61bfc192853b0a7213ec26d850f059a07643794b8786ea112422582e517062e061058b8505be0b842a7854d0c1629fc5bfc1f5046d29761f7821108951bae282845a8d330dd45bf844f08920fb41f783f714ba085c10f86fd0dd61a6452dc38f14b529763078a5d17092dfe1ba839505ca2dfc5c08b858c1e08542f84b8197022e0e108860e9703183c52ec39504160b7c1708a5d024e13143064a5d871e153c2a6860b14fe055c0a9805514b92dfe22583c9079e2a1c29b8a530406183a5bec25b05892cc61c48b3096f714141d8484786e2211a5bcc2b1067e0992217c42f08520f8a24ac069092a0a9a000c063001e023403e848708fe2aac000804e96ef018c007802300e611b42418b7296eb0d9c14a40538136014a5b9c09b00f5010e02182e296e300f41714b6f80de0ac25b6c26f08e10ff61c683fd08b10a3e147836e856f0adc1f14b6b80e601ea244c0c701c9020e0df808080f301e4244808296d32a1c5b3ca5504012d9608d80e496c7134c21243d187a208024e7c05f00ba273a4bac06900c225d213ac27512752d8649788fd062a250224ec47508dd0ce6237849d067129e613d8a7896bf134c29c4b5d8292038a5adc21f16b30df42274b57950a113a244c48309112d561d18a8696a712cc0d74b5182162aaa5a7c3e708992c2e1678b0a969b033c1854b4b81a20fc41854b49842214325a3c183044208f25a2c4090a252d0e1fe822308a92d061e78359040d2cfe10b82110c5d2cf60998156967703440d64b3988922a1422f4b3786fa112259ac41b07f12cce0c1823c87f30fe40fa84369663037c1884b2f95262aca596c3ff14b52cae10e83ef0899124e24980b2965306741014b27964e1dec10787f4964f087410b874481f3045c07c4b2584aa0af2591c12b1643066c1034b1f85060b8a24cc12b040d0aa613b811109320aa258ec53708ce112258dc37907da112258cc0d902a52c5e27482f2962b0cf45364b13867a10ca588c1f5086913a627484e7161f119c5238b0d88920d5c22d4b0b864a10ca584c325059e108a583ca8508952c161d4831c8497092c1304b03954e29b412d828b05c6025c1624b0188962ad41014aff84a2133c0174afd89a2145a57dc1f508752be612c82bc861f0d141874af183c6072a56cc12506a12b161f4832908492af60b98175026e03da24bc49708dd29b61c38a6c830311bc24b818082070444081850e954f096c15e4189870e2a9a0c3c189030e0122539c38714e52ae61c58454955f0e2c22940e78236039a54cc12306a129fe0c7818d009129ce1ff8a6d84b620b252fc37908a1293e1698422949304b41044a458652108a4d3c3f115e114d60078ad88a4710fc54c452185fe269a187c2ff061d14760348ac48a3710545574515805629b2262c22d0989143e17c8a5e8a1b110c527450b804629ca281c013157113f60098abc89eb)) (q (ReplayFast.packedGroup 6 0x2fe29b8a53181614e426984b9096608b4206819d03ca0fac1078c33035e076c0ee8b69017e06b2123c22d166214ec26b8539081a067422182f707d2111c34c87010772144c03581e903ce0a941238afe986b0ee45c3824f059e0af25c3c3e9170d30ce116840d033a07941f5820f084e134c5f04c2588ee115a5e4c28305891a760ce820909ea04ac34e450b80fe0122245c24f058903560998152817f0b4c05f848b0a1502fe05f80d488ef30cc105822d033a10345f084b901de0fec61b8c35072a0e84612881908ee2f2417e4c35841608b42068c3498730b4c1784c379866082c116840d01de0fec36383a1186b2ef45434c33841630c65ca8a810a7e2aea23bc75304421b1a17ec133074e06140b740ef881a0f9c60f40d588ee11d407782fd01a92a962138077154930be1c28adc985b0a841784c278256309a615c3a1150d30961d18c24983f067411683570896307c6104c29826605c2613c395170530961d0870898471a941078606976b0e8c5da4995932a02944d04c2186ae2c1a60fc52506b61b742994c19825a306260ec19d0411306e1c283be9833080455a845097ef0e945fb4bc3872a2f0a60bc4b30359295e35d8a570e7d30561ba844898270a5c14082b0982304845384807872a0e844034b5396a614aa607c1ff046d30360c18c029817084c5ca4bff845a06745ff845e957b04ac5c140b981da131c25c81da816f00fc55e402d816e00b405c4c09950a2bda079c13701e5301e56e8c0582da046455e4bf786fe2fda58ec39516392f260748bc8980704cc06f4c0186522f5a5ffca5504112ff62038aa8894312844f04bfb833606ca5fcc17703c608fa258c19b0256034410384b1036514060c5850096d308bc1d1812d16d12fde19d83be97eb064411e4bf386d6055a5f8c38502a92fbe1d0837d176d2fb60c8823697d70e140ab431b87360c6a5f4c19b17cf04b41034be594ee05c200dc1bb07c5006600d801903a12f8e076831a97c3131c29c8b8097ab0e9c5ea4b4593de26b404d896e8a1b143438d4ae98652212a275c4d909d5268e17c8b44863f0c94557868281e703cc18f431d88360c721b0c0cf02810a6614c836092cf1f9455787428017002c574495986e60cc41d8485d865a2172436c38306dd10064d1896101362762053c0a70152276206dc40101b5218e431832910d920b61b1829086230e641d940db870e20b406d8310929f259c4ac809f0146253a5efc06f00ad217e193887484af0cb442f40db81b6095a1a3c33107d20dcc2238b3102ee14ec1a3815297bb064425dc385078510be096819d01da076c0b384a709750f5e1eb842e963304d458c413d89ae1364185813d07650c7e1d4816f14da0c7a5edc32517b3033c5ebc37907da0c2a34cc3310d322cc21aac12506a9111e1ca837316620cc42234bcb8a4a0d6c5e54bd582660e141b74bd387e20cc45e64239841a08e2252c4a50a612c1e5838a8697a3297455a8b48979f0c9c5594b2d833608345964239833604ac10084c9098e128c25983f101a227840d6817703c608e25e6c1e5081a1092288c2f90a21000e0468002868b0fd41a24b1d86ea2c725e1c3751799044e13481128003026c0004b8388262e0a5dbc407176d2dde0438b76969b0e845a642cd88020b32581c3ff16052e560ce8bce97170e545ca4b73811e2f0a028c06500a1233e04988ce958b02345b942fd88122b12060c2fd0181146e1ce851a8a430d9429043b986e60ee25aec39d1715273e08d8b5c80c301844e7497580d625d2081c40f02052c561fa8b14954f0ffc553450f881e143a285c0850a1513d622184f489cb0064272424b84f6092a537c01b14dd2e0e1168b830a652f3e095822d04012c7658e8b94979b2c1c5ca4bcb8dba08021abc35706b22da25e4c1e503b52b0e0908ac2978f0ea41904bc5870a0f025e1c1a900f92de65bc82e28ee7048c3b94bc1833e003225bc19d03c212dc1004a8b95160ed25b8c2bf057a100c040417580822dc20b6c17506d605b25dfc53f08c12ef629b8a5316512ece5d98290977708543264bb986ea29725dbc3e7078d2ed609684c497670e3c02b829296d702145b54bb186fe0c425d7c04b175d29661c38a58975f016c0274147828e0dba0adc3a906dd05460a8836702b502d604680b497570d0c1bf83be94d702645354b6d891e02f205ac0730169071e0138b6c818f031c0d041b7838e06dc1f145118a2213dc18d4b65850e0982089c027048a2bfa03dc1c314d1000e00880bd091e12442418471000601ea061c11301850ff60088b64844f089c1fe4051827e0142260c46f098207aa5a8c0130116008c13c8b5094eb0ac41c18296816b027c05a8a7500f51dce0388772973b00541388aaa95c30b24469405380c6014a489cb9d0cdd06960d288e3122606ac45a48a580ba2292477cbab15c223ba5b2caab090e01ea0acc01b002e05620d3c2ff060a2d920d2c1a7116e069445841a7834e06a44724bab8216041446f48e7802a004c47340d3817e034a480cbab0ce923ce479890f02022402479c10f020a23ca5d1c27f17451c061b987008d0f0bfc1808686919f021c46746878d0e1a1419683310cf5137e26f82dc975b02040198ba0823b0bfc182811c97570bfc1808671065219ba258c6dd09612ea6013802311951a1617f83010d0a) (ReplayFast.packedGroup 6 0x2aa2273c1f305c5124e0c88bea861f0dfc1a18bab140e0c3c1de8ab708690d8652c84a306c111262088aa887230fec3f785d10fb61f4c1c882d30fda1fbc273852516361f9452d87eb06ea1124249844e87231fbc3f887d308220e443f58375155214dc2338b1b0892113c3f2849387de1d0c37986bf043e19421c8c7ef0fb61fc43e984110b6616c41c882f105e601a427385170a4a2c6c3f28a5b0fda0f9c59b8423084e113435f832504ee04440488967043a124a273c7f10fa6291c57b87c68723139c2748a4707ce0fb422d87ed0fca0e441d18bab03161bfa30bc2a106ea0bc429384488ba317443ed4615880e116a2e8c2e50ca1164e1448ad88b070454064816b01e9034e07f80d28af7012c02c414b829627ca1fec077058901d603a89a280e701cc1fe40a78136029a2b0c2211819146e2088c2a8637103c18d450b86f62d2a1c0c381168514061f486fc81ab060c06a44f186f62d2c06884f089c70e0c1df44ab867629ca24ec32910c902e60ce80b9048d11de5298246888f04b457843b9841a1ba21d4c32505490dc61d283c1068f06444f9430b89b20a92173c331170e2d8c152c39705420ec2123c19d15cd01e60398078841304b410041e7872e0a844ac4189955e210a0acca1714260bb44e940df864a30ba05fcabb02b202fc06f8c25045a14dc529869c82b70a841da4159957602fc06f8c2502b604ac2bd8359024e05641f4819d081a08b429c84b909c614dc52981e708ee091c1528203074e308c436840306020f845c686de82b710345ff4159817e037c612840d02b206241d3815b17fd0626612853714a602fc06f840d0a761364152839517fe0d6409583b10db20a7c0c441598a6e294c05f80df184a05641d3815b045a30720acc53714a602fc06f8c25045a0674152832d0412049c09581590db10a963718c0b0d1d06c61ca83b082b7049c095886d05fe1b620acc2ff070e056c36f40ef895605fa05fcabb033a03bc1f4840d071e14dc529853b09ae02fc06f8c2508ee08b45ff8bb50406049c1ac861d0b061614107834703621c9c0c8815702a6015406780dd06160ee419483a50e4503be05f80ef01be30945da871e817f2aec23b813301de037c612822d083e02fc1c7815903ba0a941a68a3c854b218c1a3885c83bb0c041d48a64817f0674206822d0a7212e427180bf030604cc07780df03ce309423b876f0b260e3c123815315fe1dea05fc0bf157503be0778abb017e037c61286f303632ed437740bf87d6079406f81e7184a08b4206819d0a7212e426981db179a109c08282d3017e19aa077c477181a0bfc06f8c25045a1034077875307422a1c29d84fb17aa29943bd83a90eea0be4196851b0eb903be1c480df184a08b4206819d03620ffc07741b18a722f84543820f0742197a077c3eb03ca11dc099818302a6033c206819d0966134c55281b081bf079c06f83e7081a0a940778211042e07742f983e708ee08b4206840317fe049c0968abb0be214e426982710bfe07a430183a710da0c041f08b8f0c010a9611682e682b306441c7813302a6037422340df854a037c077821707ce079c23b840d083e0e3c3798bff024e0d640968abb02b214ec26b83710322054c0ab80cf01ba015422386150a9e0c2c1dc83290c2d111e1c781910a02055a1b8c38f0cfa18640c18153019e0c2c342832914ca0ea41b843b988060c2c1868325049e2f1416282ad0a150a9606f80ef167e064415242e797fe0d6459c42a581de085c108838f07ce11dc2068bff024e04b455d81530c1614ec29c80cf17aa135c2698301054a300431640df881a08b40f383e7163a07a4598853909a614ec26c8375072a03bc108821708ee0a9406f840d07ce03bc10b821103ce08b458e8b310a72134c0f482a5075a11dc20f85610ac60e3c5ff8127025a18540c1815702a6015406e8a67059e108c196868702b619ea152c62b04e32a9c5848a7283d32cc429c84d30e020ba45c341e7984a08b41528b310a7214dc269846703ce0fac5e98bcd064a2ee4539884283cf08b41528b310a6e294c61281e703d21b4c605867683d3079c152822d07ce2f0c0ee82170bf9079e612847705ce1da45da81e70e360fa4606884283cf309417387690ba20674206822d054a2cc429c84b909c614dc52984d30a76135c23b8bb504121c6c1ac8c0d1086111c34c83310e020ee45c3830b03d2079c0358271093a140a173c19d081a08b41528b310a7212e4271853b09b20e5423b83e717860dd410b82e70c5219bc06fc0df024e2ffa271c0250046078206fcaaf14da037a173c3e7163a2cc429c84d30a76135c20684470d321c041dc8b8700d607a40f38b9d09c60b9a533c403057a0b0412c850a854b0a9407782170ce60a94077821703ba11dc2fe8191070a2ed4309813315fe054a280c3a715ba1404144806f06a60c045334aff85fa2f54180885a854b3094152885095d303a40b642a5881a08b461282a50da60e1457f8539096614ec27d819108ee067433b8ae91086305c38d81331806054c3b480cf03ca0fac10781ac982f06745b4820f0ed22abc192833b1566212a574c40d045a309415286d3070a2bfc29d84d7032211dc1f48bff176a049c1ac871b02a62f54067830115d20c2a57fca870742202a152cc250cee084c61841dd842a03ba0d7cc17098d))) (q (q (ReplayFast.packedGroup 6 0x252413380e103fa0da41b682ff06ca0c0412b835300320efc24e886f0f7e07d4076811d11be054c1e1401986a6095c0f1830102ee0064090886f0f7e1fdc20b839f045610ba090c12104c60264133817707b20d9422a81fd03c60da417f83bd032206542618287158217642f7857f10f2166a00cc12104ce098c04c81fd06d20f8417f836506020f640fa8019093a0ef40ca8287158217b42ec435384ae099c131809903fa0da41f0836507b21484090835303ea006424e83bd15ba0654143858900910d4e133812102ee0f641b2845504c602640f182ff034e0d4c0ff85db10ca1ca43fb877d0306084425a86e48bb70d9413181fd06d20ef456e819509860a1c2c488108a43095c1ec836504ce11540fe836906da0bfc18283bf093a1c940fd81f501ca1df43fb815304220f0c472425784ae07d43bb82ff07b20d9413384550a420c042ed82110dc21fa22edc92504cf07f44a480e104ce08d40fe85db0e42240c46c89288e4b148443d472185fe0c043928729064e1c82131c1fd07ba0f64219826310a9099e1b4836d046a05ba131c1fd06ca0da41df83bd00e2064c1ec8add04c60b0c15680e114e200ac133426383fa0d941b483bd077e01c40c98add01c20c0418183d905020b04538826304cd215624e89489083211419388528b27164c496449d84ae0bfc1808225093a21ba13ac27504f209dc49b427584ea250234fc26f04da25022c9c93b062a23ea070c301060a03822c3c5ab0bbe03b42c4452185fe0c0442b43c390ca21043be435385fe1cbc3c187fd03062152133c3010b56177c2c480ed0b9623f446282c911f107f61b481fd06da0c04182812501ee05bc1a987b105fe2114133832503c60d941ec81f5046a060c3b584550daa06641f888590d4e13c21a9c1fd06020c1409280f706d20db417f816f0786062c2c941fd84ce10c41808305024a03dc17f81f503fa2e9429083c305122b6434f835311ea24a21a9c2ff0e42161c1a988f091eb0bfc180828915b20eec46cc15f12211a7e1808305024a03dc48145218602213438e87b101da23dc11587e28787099c218894286a71bc42c480d1172e148434f426786020bfc1a681250fe60d4c02283c303fe0e041458267075a21cc18280f706d22f743f5894311b21b1647386e90c12085c36248e792aa1ff410f865891b3239c46c8921123e239447a809300d2009407f802f093e0aaa4aac21504261a5a2cdc59b096a16da08dc2ff060a046a1e1c36906ca08d41e145db86d20d942ed46a78d4e21e610d82150e9121ce17f8301024a21ca43bc36906ca0f0a439c28506a5070607181c102ad0436084810d11c121a61ee83d9086d2186110824090bf24c4176892c8bdb177c19485ec90af217c435485590aa1ba410688e490ab21ac06886e88eef0bfc1808771064e1dda1c9c393072e20520d6c19b042206b2427c8f1122204fc44a404185fe0c04020803f06a1095e180825706620c9c439425785fe0c0412b886890930ebc488411b8236038a420c0d10dc912d60cd83f1025603444f084b5035900160028ac4906710dc1458a98902f0f7417f830107b20d3408c843705160d42404c28705611fce14484608fe30e0c1488297055e015a3f6c6950d060ca434547e58fca267405189548fcb027c054895e85df27bc52182ef14811f7e17682eb147d10262048a448c2b0e8430a477986f22ac4193830b0a751b861938390863b0cfc18e468d843a218a22cc18302a9089611287f2871b0e3422c42258d1a21dc370853714a6089422b468d8dc214dc233868d15de2c0c43046e190f220cc57b8816844b082c11282230dc22c8c3bc41ed8a6e294c29c84b30a76128c26b837b0256066c10683f101a2142c2998141035a01940d9830d04e6043c0f64767873e1fb2368c215025608bc35fc3a3079119d61be821f08a1117606889b2844f215c3ef86bf08ba21543ef88570cea2ae410587e50a6e294c10282030256066c36882270ecd19d642b86750fbe100c3b3819b041e080c540853f0fc91f6e1e7844a8fa710543ed40b9882e02e23d6cb2d14aa146a38cc525089d11ae235820688c30c0417f835288bb11741bc884106fa1b44379876705fe1eb4427846117aa1c62230c7df0422066c22e837910821eb4427885716d2103c255884888bb1f7c23088570fbe1afc42b845d0742202222ec8570fbe0f2422e8525148e1f4c543445d8fbe04ac3688a5d0fe21d9a1e4c45d07920f3c5b343c9950e0f2422e47ad90ae1eb41ca87df045a104c543853714a6119c5dc876712b21b443f8c6750fbe085c3f84959842a2e52438c22d1715218e1ba844a90bb104c5c047f195de1bcc42047ef879e081a3f6c22b048e03b45718166835f066c5a4821107de06ba3f5c11f01c51f9627687ac8fb70e7454147d388261eb23e3c35718422f2c22541458816097c1ce81448e87102c52740c5818a04e2393c7d5017e1e92391c0bf0f1905161948afc80cb05140328140897b1f3405f879683d7024405e84bd03d51c7e10986b68e0302fc32246ff880e2ff45af8b868dfb104433446df842a307a230c2170ce90f46230845f06b60f4235fc22d0f591a7634388708d1b085c3464699872a1182343c32716b91a162098c1e8cf70e9c4364651874e062c1e045d183220d0c1e245b384fe098a2d8c39516f6) (ReplayFast.packedGroup 6 0x24ac00782b9117d007e0a5806d060a0bfc4e7892b051a00d400782830572237400e83e107b20744025802d15861c84015801f00f2014446588991186232414d81ab0b1d014646e808d00a22daa03cc8dd0e4224e405a88cc803f00ac014801f11ba1c84046892b001e0ae41ec83e103a20c0442f808511d6247c46681ab00f2164412f858e810b2374176826b11da234447f80ff00e500b646e804b011a24ac00782b9060a0bfc4e786e1006a069403e8487005a021407182ed11da246c0848ba31262009c1358aaa81c7137c49540e184de2aaa042c92b051a1c8446e402d9256003c025803511ba023418282ff139e0ae40d2807d0906123c016405189062db2025c8dd1256003c15c828d117601a445e82ed060a0bfc4e788b1006a22bc02581a5116a0ee408488b303ae07aa025c8dd010e24ac00782b9051a22ec45e82ed00da00d4141801d158600ac45c826b092900d6495800f05722374440814b006a22f405288b6806b237404f809d124500961b682ff06ca0c1447081c10239003e46e83d904ea0b0401280351092028c050892300f6012c01288dd006a02bc058892b0602003c051893f128a246c13c8421022222a4010802f095e0b6c53c857e806b00941ec82c111ba00d400780630146028449f8923012601ec454891b0042012c4a2827908420444563404b91ba009405183d912560a9c14082c11152012c050892300f6246c031859b0232072448688ff021a23b40b0813f01de014201ac275112900961ec892b054e0a04160827511ba045c01a811901c2038c44882eb0abe00942308a7110d10096495828111ba22441758887004a166c444810110aa024c08f872515ae09b4042888c81c7237413a82a712560a0401a859b10aa046408b800f064a2374049892b05fe0d9418083d908a629e43f980e30c7a19bc32d86770ce2105c1ce837907da0c2427784d106322d7418b80eb04da11ca071c2eb128d03861578040806b045c153827511ba0c0418280e1007e01c419480f7006a05c2070c8dd022e024c49583d904ea0f74180830501ca215407180f701c203f421c831505ba29e434f8ba9038d038e072811704ea237401a8171111100d647988dd04ea215408b809312560074180800f14f21a7c3f9846d0a6a2b3409d8baf15220bfc182803501c620ca072c11704ea0bfc18083b901ca00ac2b285630aba07f435382c906560cb444640e58772045c1ec892b054e0a04160827511ba00741ee80e5065a0c546088438865b0ee446e8117012624ac13a8301001e018c53c869f0fe611b429a8acd02762ebc08d883285bb243c16e890c86530bfc1808071055e243c48682eb1225039617f830501fa23bc53380e4862b224c44882dd85d624020e3c00f05fe11c429a847d027604fc5d78a6f113505c61b6836902ee05c4448887f110e0bac0b08612822f24ac153828104ea237444781c708f2120408b859b1216229c031811911fa05842bd411784ea223c46e8063038e2b34155800f1282045c34f88fd119e0c520e3cbaf114d045e13a888f0556250449788dd114e018c0078301060a2ebc23e80f701fa045c3bb81c68557021449542a78a4209d646e892b051a1c841ec827505810a1649c809f117509d6142892b051a23745d0802b096a09d445586a70bb216e213ac02b119e09d45d382a705ba0ca424f84af055624dc49688cd05b30b2416c4329803e0bfc1968329065e150c017432d803e0bfc18085d70a8a0ccc01742dd85fe0c04198832d0bad0a9e01588cf04ea2e9c1d6849f095e0b7449b88a7125e0a6c15343ad86d200ac014801f119e09d45d3836506020eb41e088f3005e15042a38545102e164a1d6c8cf05fe0c144e7814b11de0eb401780a50026239225ac02b00520bfc18085650ac615745b085930d4e0ca4193851c875b24fc47684b511a10a16495830114f223742dd892b050a130c14685c3125a21bc1d645c38b7624ac14284c311ba0a345d3886f075a2e8446682c90b8521be01a8ba0875b0bfc180846106a2107c1d6851c8b7724ac26188dd051a2e9c5d089370056229c497829b0b75215603380631111212644782eb11211a7e34f892f04f224ca419c725175222ac45388a9113621fc44c88a304f2024c175810b00c60b242394817875e227c14d89068fe7009c01288f88aff15fc49847778126024448c47258026003c442472180d2229224ac897117222ec14d84948dc3004400988b08d4f250457089328bdb18ec05f864a839307245d245db909225222ecc93b053624ca2b6c5590ada02fc2a945a9834a1542042c30114f101ce04280728b370bfc18083bb153115fe49f82c911a114861b2829489bf0a3449e44c387b20b0225acb5109bd127604b828705c511560fa8080885f123c2418b72877f043c0e34125824a10c43f94315804a041423640fb87ba0f6440b84348033006448e83bf1252074c180830501f6006418a894906d20db417f8301023205bc0c583bd06990efe2d485ab15210ef61ee82ff06020f64419843487730c04182811501ed0d4e1ba837910c90c5600c83dd06ca0f641928add086a127208cc301060a046407b426784c61e0c3a482170c69098e131821d041e1ff2131c6970422196212bc6a70ffa0ee43c141fd918a234c18a88ca82432e84018805681f703ec481401983fa)) (q (ReplayFast.packedGroup 6 0xdf410a812b089614ac2698001031608dc0f181b9084e003416782550585000634b837d0d2a0f9c225852b09a614b425181a30d2208ec11e89dd03c606e40bb8425134a050c19a833700010fce02e898486c3118411683f30456187c0fa823703061824473869703161a441ba8177032e04ac235820707da13241b0868288e30f841ef8133071e060c0a981b7046d1186323822f0c1a118432083a70aa6067c1f0846d94ca003412a87f088c3191c31e84610c8618e4581863b027e18fa230c1f5045e18342a983c9833e0f6c0068255058a0f240de807f05be061c11b445393de02b44af4201842a04ac1be87db0401005e1fa8016885f064c11f438985fe0e241b740bd825602f2210c6dd148e0674116885c882f0e541f8401b8806006a1fec37d0da10fc6095821517050f965978a9c87930f6c15e43bf8456191a1dcca69085a0b0202cc045010201621d9c413081e10443cf41058336083408243b1825630721d6c2310c1d0e7e3c7822d10190da61b487e30f6208ac38e436986d21bec118878686d308bc11686f4869b0e84543851b1536104c3cf4345835208fa1a0c3ef04221a1219ec20b046d0cce199833d170a1b6219ec33d0bfe0b94367433d8d621af436d822d14750cce36b86b10db602fc35e4205825a08bc10242f585ea149c227432f87c60af41278002865b2ef443842d9873e2f8a136c1e5081a109a07aca9701e9042e115810a810b0214224405997920b02003c05f095a12a424d848109fa001c02c408b811609b416c41cf8422073a154c069084e108c0e382a886230e5c15083108657193c10a868086532c0c5398429154d0c761178b548633106c19e83f508690c5e20d834115c90c4617884eb076105f60be8310862b0dd45ab844880230fbc008430f86862aba153cb5d15262bda009c231054d0046009801104222fea00bc017061d0c2600b8a6681b7005c06d42e7802e2f0216ec0170ee50b6e00b8a90857f005c1a24187802e061a15dc01714fd0aae00b8ac0801b005c0064049802e0122153c0ed05090a6e245800285130fb452f42858fa62a4c28d41c186fa0702085c19b021505161f48144808304ac02041ad87de06b2141c3ef0d1902e611580b883fb08340fe405b80b615ea0e5c4030395073620181cc84eb100c280413d86e604f20f4c40703d109ae1f884f083fb0fc425841eb85122de20e8c015022505260a489f2839f119c529819b14ba0d6410041b387fe096c52c80cf07fa06ca0e3c0930122109a0e0c12b042a1fbc22541b18806073a0d5c38315da0c0453d8b930b060eda0d4c017102106961b983750f6d05c614682be82c30fdc160413f86e6102c16982e6824b102c1698b868247058c0b08a04823f26044bd815f13150476106812b033603fa08cc19903ca03da08bc01700922b0c091843482170fbc1088c18821308ac5e84105965a034436e89a681ff149436e820681f704b43b340f787e22cea077c0ed0fa503ae0cd8b6881a708bc06940e588220f1a071c3a50639034e09686be817b08541e44085950a305203ec53b09b206c203cc403162101ce20986de80770e541d9403988360cfc219401d87062b7200bc039002e007401d8a750525014e17b8ad080a30dd4227404f871e0552025c13b04510106285820d094100d615d83e2805b19241f283f70caa196432584110c9a0b4c30a853909a6100c311842703ca18da012c00f11b9007e001824f07b20af2007c05d11590016144859a800724ac46e801f00062154146807280072374495800f0572000c440802d003e00d4002804101fa043c088810b004a241201ac8dd1256003c15c8003110200b41808035009e2dac243847f175e012a027c00f1746232a002c8dd1256003c15c800311020014016808d0022009c236826f0083014446e892b001e0ae401688951102007c17f8305175e014c09d88ab0fd6213a001c94712560a3400188dd05da24f2002c92b005a23742418003000a2dac441828d119a0bb4468400391ba00b40468011003e24ac00782b900060a3442a888100820aac027848f0922001444483bf1119013e46e892b001e0ae4001828d1102007c42a802d011a02f2020c8dd1256003c15c8003051a220400f8855005a0234020804f16da2374495800f0572220400f8855005a0234241800500fa222c0d181a9174a2212027c8dd1256003c15c8003051a220400f8855005a0234449800516d901060078003024a2522002cacd090600140274003927a0d941b4801f00060f042ed85cf125600745484003801e24ac001843110e5000e03983651256003c14a88dd005a0234008828305fe0c04071834d00820d4407d80fd023e29e43f980790006027c02b891b11da23fc498813b035209ac069400391ba00b404680bd0006123c1358483010901e6016892b001e0ae446e8285122e23ac217807881c7007c43b4085805a237449888e9122a027c5b9407980e62374016808d1256003c15c8285017901ce00f88dd00d2019c484404b94f2223201ac00f1746228a00fc02d1256003c1418365003e0a542cd807111ba00745d1803510fe22ac451889904de2ddc0888105114229ac44e4035805a24ac007828306ca007c14a859b006a237402e804b175e014623e848516d62352025cba911262234441826f00e604141dc8886805b) (ReplayFast.packedGroup 6 0x294236403d80d6015c01e8081007e27cc0b08c0e816b21444258465064e210a035c04502e20b2403540ab93c626c44ef8977016901ae0b0822708da2ccc1b48995015601aa0b8c171059329a411d40b585921ffa035c9d5137a268403580b489430fbc0cd846a88a708bc52442578cae18cc1068606808b011417440a188a60284052896e813b027c4f7809d1359011612b823d1732011425044b58bda19a2258c411082618ea257c37506ee181a256c2630e92085c3c144a7964e18bc34782110ca501f603e869887670ecc22d42d785ae0b5441d4389830604cc0a8838917c907ce0f981f105590f7e1318634869f0df41ef425784ae0ba2177c21f0d41095e5fa87f104b20d3c157828d047606a411e8193061229c4160833d094e00b412b82ee8953292c1168a630c19095e12b821506c5129e05384728437085410d862289430a045b8405b92c2016c4c344738cae11cc349449f90fa20f4435887510420b4c0a2449b84da1f0223fc41108261e6a177c47f14590ba617482ee892b198c32d866f08220e84245c379078d07e655387d8826f04dc33d41f783f207da156c2af055a0122243c13500190ba63ef89eb05d227a2242c3ed078d11fe51482eb13b9109621287e088fb1cbc56787fc8183089432980c10c8111e642287d9017e1e9a239c7010d2d1096212885888e3214c3ee80bf0f5511b633c863d017e1932232c7af10960f9438d40618a1a1da200dc1a100360182231c3a7180d11861be845888bf1f8435d8bef0f89080622f853714a6119c2308463039e080435144638ed22cb4369446194ae1f821e0c28b050e0f0222cc12b08d510f61458287078910de05f8ad316d21bda212c0bf0f5d103657680fb0b9910065408bbe87ff0b9459543f38fc21c6c5da87ae83ef07dc02443df86f20cca1edc4e10f7d04161bd810487931fd411687bc875f0dd4546805087270dd4545805082bf10f40af816312f9006e00d80c686ff065c0268001040505f61bb817c86cf0dd4152436582661162013c391064e1f9a010c0270042263a1b1c6050bee02fc2fa41d383aa074c4db433b87fe2df204dc09b06750d862b6857482ff2c145e38a6f07ad05be1b1836702dd001e003817e819b031c0d080cd02a50cf64f980a68677254405189a88673104407543378052032c03a43358dd60ed20ffc1ff0665027e04f83371339027e04f833484ff1f84107876884f7059437741558fca2d1202fc05f04f609fc05a8154866f02944d243358156277218dc431062708ec0a5823e85f3127415c829282ab27344dc83af1395018609a815480bf018402f429b83ea072a08bc06d022d0a5e01b803305c509fe4cf89af075e26aa0d8c403038610d2091c2bb0451047e091811f0362282213dc9f113a107fe19386008087010c0ff426f86ca0a420ecc365052d01d603a81d8836305944fd41038046040a0cfc19f036107fe04c81fe84d7002c1304047841e08743c54043808e010a126c6290cee084432642498d26195410886308247048c08f409b8136027c4b4408380aa2eca01ac3ff05fe0ae41898097010600d2056c0ad0492258c052896c849302840518a2a815b25744ed80ad13d908c61b18bf2814f092411880a7129602b44cd42498492028404e80a512a50926200809f01462532053c0ab014e256a118c957014e264a111c38f052907a61ca839283c328d450881d51391076e3d782a10f2d053e2cf82a10b39051e0a7814683b3093400641d786ea2e240ddc3ef10c5040e0138102836f09fc17141b587b20a6a0b4c169141e270c0eb8a0282d305a44dd81d3136905a60ea81d913fd019e1b3829080170c0c005406180ce0182035c06907e5017e030806b00bd045601481150091059e51d82ed146d0186030897512fd04f614582e280bf017c4bc40b3805609ec024408d811a02ca081c02112e503d612582c481c3009c0704041833608340208bf904d5030605f8690809b088c326804d0c9e000431b865909da030432983750a7613641f083df14e6296419281bb036e2a8401d404d800218dc32c84ed0a6e119c0608653072a013429d855907be0f6c1f68b1b15de07a432a81f5036a17dc09e832508720b7c170864b030e0cd2060c04d033e15641f083a708d901d612a800c809b000431b865909da14ec26c860f0462193c19b8653009a0c9419d83e507210136118864f07b6067c32c80010c6e13b429d84d90c1e0cdc329837f01ea0e8c29c84b909f6129c209843f0aaa155c1ef819715be2abc5d883910bee033c17c80ed15660c6c1be8129018213fc0f081db02ce05a41378249020602240bd804d0672119423183e700e90cde1ba8b9102fa1bcc2fb4231833e000431b865909da14dc233855907b62bbc105800d04aa0b140dc823a836b0f845ea81dd0ca619243bc83908003000431b81b50c1e08c432c41b5800206d432642238716195a0dac0010cb2000432582230caa0b4c0da86530dfe2c0c3274335889214dc233833d10c5088e00081f50ab20f220dac00107c2067c31b86590462183c1d3855908d900060cb8461045a000410582210446182434b812b06fa06d434a83e708d506d6230822d000206d4115861f0aea0f7c1ed823f086a10dc14582e1030d0006230822d0456187c2ba819f07b60d8434a840d08ae11c434b860907ce)))) (q (q (q (ReplayFast.packedGroup 6 0xda4030806d044e02fc37a80d307fa0de435786f308f101b610b8b3500da1bd438a868507360fb455e8713061e1a6a036c21701a62da41bc819d14b61e9a030c0610336067439a406196d21f1c1f786ec80bf018442c87e3042e017c11383e710a60dd4225852b09a614b426b806d022a100c5818c3508f104563b58859044e0f9c1ba844b0a56134c3d88bd3016b2c0c422406180be089c238805f044e01b41ca80610fc20dd405a80b308062ff402d8114816b017c1138bb70fc1018602f8227084a0e5402f822706ea085c5db405f803a017c3f18859042e0184553884d104e02d44228aef0a5a13ec079cb5d1019018602f87e310b2085c42983750baa007420d81170806048c4228aef0a5a149426c86dd0f62091c030871d01e6019a08bc41b00be1f8c42c821710a60dd43b581bb0a5a136403087b102121c74079841b0baa0fdc005800c80c30e5c406405f803a018402f87dd0fa21f841c884490a7614dc27d846705061cfc3c3811701b204a43ec8561155e1bec19283e482531a1c3e241178fc22bbc0fc405f80c2007402f8851108e085c558853708ce2bbc553883e80bf018402f839508b614dc5298117104a212c09487af18161b4c40582a7064a0c9c0c4412980c2045c425882500be0e5422d853b09f604a442183f502860c943d7822d040227d4405824b04be28ca0a1c2a7101504a6343880a822f017c1ca845b022e007455341178a6e119c10b8aef14a61e9c1168b2880c3007403087dd0fa216b43f084490a6e119c141873f02461f6457780a5841600f2030c01d00c221443d582170d0a0fbc1f68765024620fa030c47f003a0e5422d853714a6018409180a50f5e302c36981dd02a1029623f839508b6085c08b80a48247100c20d8b12822f085c29b846715de1e9c1f881dd0665018623f839508b614dc2338a530166045c3d7822d04020774030411785062bbc58a8760814b0dd406980a481070fbc1f68760803b0074113808308d901b6203806c810700740ba808300ae045a041c083003a064421e82e3013208fa055c097036d020e041801d0155045e17c8154810700740ba88090106055415c8bb2810705d418980570106026458f4115960611e204fc3a7030a12ea02fc411081e208a00ec05f0c9a017c04f86790cc6104416f82e10abe0aac11f84310c7a00740ce818f0c25027e02f867300be198c17082df0c9a157c33c83fb0cee11241ba853714a6119c0e08a5d0bfa18a415d8221013e2ccc25440a9847e10f40d440a5831a1c3202fc3fb00be02a41058bf5014902a602f80a9022a1534114833d047904560fa823f03160452054c05f157e0fdc5fa8191044208fc2a683690862253c162828d0789029e12d82be813f082c5bf80b280bf0fec02f406b92ca029c516405f80be1f444128827042e292c116879a80bf0b7c170805f0b9e214c3ee885105b6104410b806b030e1c5c03fc09f063901ae3ee8171132e065c0c781730e2d017e16f82e1059e017c0bb806b0b5a1f8c3f087c5030e0aec2208807082211241ba818d014a1aec29d8539078e04a426c84db079a0f2c1da8299059501ae02f807f00d6216438d84111596063a03fc18301e215e42ea812b100e13142cf406b842e0dd416f805f17320b840c6812d035e0aec05489f3085a106c214823b06d2048c03f806a81530b6c10b837502ee0fdc16f82e1022e05ac4cb8197040e132454084a30a7e112440686d502860a4c05180a90572092c4b841af94c617520b5c21702d5017e02f87e30fc2112429b8467050613cc39f405f82e2017c42c85d308220b6c4cb8197031e1c6c0b9c17302d9063e18e8a5508a5017e0b8805f02da00a416d899702e7032c27981a080bf085c0b8818d02e60b7c11e823f06d210c403d894f16de017a0c6c71d0e0e30240df4173823e04b4014816b85b605aa0b8c42d047d05ae4cb8197040e2a042988050813f2954102409d813e02745164115832a05dc17082df055604542cf8581081a16b20aec34b091105461f9885881e30b8416f818681b719e4309863d176a1932035ca3d00d6034c05a40bb81e205b205ac8411099024e0c88c1a811703240b5813880cf2c94006405b8a72134c29d84d7186901161988274807b115c05a803d008a029451389d9137e261c50c809300ba02ec2468491090213740458a2106d2057402d89f317be092c033882d02e5029605280d981b2087c10b86ba81b31b4c10987e0816b011401e8b3306d228e44f289c51316286402e8093016602ec201849109ba022c518824b057902ce126827f015b093410b821d0e7d029e05189dc807f19dc33c85fd0c9a19cc20b863c807b011401e803f014e01140598403154e2be411d81f506aa089c236847108f20cc405640b3859202ca053c0b50592029c33c86630bfa193432d863d0c5208b43d640b587060a540f9823a8167029c0b080ab88da089a052c677177617f203fc0db070e0b7414a403f814a100c01e804505820af403f80ab030606340c782bb01660a04129800d05ce03641b481cb007e286a055c151038a08da052c03d014a06440c7838f1826088a052c231071205440678045046e078c27280a70c9a19dc33c86290c2608bc0d7406d8816209a01ec03d13e608f2035c0b510b100f601e823d00da0634184403f83ea2ccc1b482270156) (ReplayFast.packedGroup 6 0x20ac00d80ba81d30e7415081d7064a0c9c063ca731055026e17285cb0836026c41b83a5067e005c049882b017705cc366409b88360fbc172880506ea0a0c29684d902d50086256801900421ff42f788210336026c05d88750706145403a81370e5e2f9c26484fb01dd02ee2f7841b074a2bb419f801714ee024c435822915d61ba204dc021104217bc256801d10f60a841fb80c710ea097c02c8265017608a401e8a1f13ae15345ef809a817717bc03a83f700b221ec00c838f026a0dbc1d5818302da02ec42d83370f8229641b2899710ae0d445b783b903c1031e00e802107ee12b400c841b132e2c5402c886b0f82031c0d0800b01960c94074822908ba1ba2074c87b162a21ac1b988210ffa066c0ee872f17ce0c2c264400b8016068413080cb0645008600e82e5004202a602f801b045208f411d8a690679006e1c183f7003206445ea8bf5047e0ee407c8a69132e047c160801b0b120154054406d803a0b9425680190b6e0e4412f83830a2a263c5108a3100ea08a409b81910e0a058c506405f87ee106c071831704d5008603683ef003a0b94256805f023a066c010822901d21b9433a812b01fd03a61fb82e5072e0a84085839302ee0ee411b4021823a066c1fb83ef05ca10fc00c80210bc6211c20a825f073a0e3c28a8075138e28c409a836f0756060c0b680e9066e1efc288899703aa0b1c0b883b91429008609d819b07de0b941cb837517720a8430b839305ea075c295852505a20b5408780b109661b74008838f0a2a00845f38496823b0fbc17287f707220e5c150861703ae0b3c1938aa70fd1017e03683ef003a0b94256841b030e08a402f810b023a1b92085c3f70215017e1f782e50fee185c167805e830f106c00e806d07de0b942568019132e065c0ee8b1506a61144296852509b21b740b587f717ce1ca20b5c3f702d5042e1f783970542185c58581d680db0fbc00e82e50f9e01b408586c9023b047433a410b8032296c5ea880f06f21f3c385810b0f3101b63e7819b095a206c5dc85250dba061c40a841500da1264364406d9772149436e852b096614b427d819b07de06cc407806d152a060c574418790361f3c5dc8187023a1b220c3c81b0f9e2ee429286dd095a07740364173823a0a220b7c27d14e905ae1528b0b0c2d05461f5826c8287085c177408381061fe208ac129022a1d1a094c219041e087436140538a26014c1ae82070fd1046622d8411023103be07787c082472e7c28d4119880e104c3d14117959211f208ac20f04261a92079c3e70845036e0f686ca81b31c8c40040b58e6e02fc3bf40b38c2a2a145a740ad8d0a1e32052c4bd1039020e3bf872b00ff083c075406d8eaa2fa43854061843a085c39d40098012133201fc2fb0566144a00ec3fb003a193403685fd0cee19e401f83fd0c2500fe01f801d00c211b40918226807f007401f806d803a157c16d806d17aa036a036c01d00da082c03086770cf2198c33984490a76135c06d838f026615840c181dd02a619bc4898bd880db0074326806d0ce6157c16d86790cc610445ea807f0c2501b600e86770cf20dd4069861300c2007433b86790ac219bc1f6849480c3007433b862907de1934056819b00c211842fe4061803a19dc314864d015a157c030806d0c260b6c5ea406d8cf20ce43314061803a19dc3398375003a19e433186770c5202b41f784110ce60e541e3405f82c20204019803c803b0fec00e403983161f4c5ae80e9064a05bc56e401d80c2017c00e8abf01b10076030803900be00743e887e30246089c036856108bd01b63f087e300da11e200ec0390fc21f443f1801d00da2c0c3ec406d95de14945238af70f890076030805f031600e43f0873f07de0e9c3f187d1082200740a18bab07221f641cd848a80c300e437d85ad00be007403080a50fc61e1c54e853708ce1f8457787d916060d0c57d406180721bec3f187d108221f8400e80b30e7e0da41f783a3160e0de40fc403980c2216402f801d084a1ebc113822d02a200e408a884b153614dc5298c0b0da6061442c83a700da209201cc425044e0fdc3d78859045a0074059803910962ef454d406d90160a140748c2880cf0e9c0c58baa80c301843d8882700be0074041822700da02d41f38419033a00642ea821708860bdc577852b096612e4269851301e61dac201813700cd03ce20c81e504da046416386d5022e077a036c3e70f62067438e806d154e2112041c061042e017c3d880830a4a1b74123871d07ee048c079411587ee038c19f841b022a10e2079c827003a1dac01c884d0a5a13ec0798325023a30bc36a408395de296c422406d825a085c1bc846a80c3020c036847f00c2085c02f8123044e02fc1f387a9073604a41e34123831613ca08ac41b0602100c4cb81b904960b0a041c06d08fe018410b805f003a2cd411380bf07ce1e3c1d083c706fa048c2b086ae80db018402f817308fe0e9c0c5806d1756089c08a80bf07ce1e6c094816a80db11fc10b808302461a14036816b0f3505ce23f8061042e017c00e8143044e02fc1f3879b0e6a066c3e3816b0956048a0b5c217089614945238af7073d050e19f841b07ee10ca094cb0302470de41be8abf0665045e07482fc822b089c1f382170f8e01b40cd837916061d82036c7c7160e066c1cd876280c3085c02f801d08fe)) (q (ReplayFast.packedGroup 6 0x237a035c06b068e012c11e406b809600fa030c05f11ae0224460405f810e0244463404b80960f741f083050606002c201800d052e0cba025c04b0016070c02f823f062601840058403003a0be41748af9173101861db80388097014c0aa805717be012c00e405f8016017c0e1831300c1017e029806100ae002c201805e80c3002c0aa81bd03860dac0298403003a0f8c11f808b083a0184174807117360c84125816e80c3025c0db813d0641017e0ba82c080b303140cf813880a70884005400780ba058c003404b82ea0ba2023ca4113d2028c4b5403f814201aa01cc3830529009e0af8a0b13fa05944c1401b822a04a40a14019829e169200bc1db0f79004606f82a680170fec00e801100161d2c3ae875f05ca1cf410b80b30eb6005c3ac81ab0eae2ac429b8a5308ce00fa00bc75d0e7a085c3af82e500a2149421087328017004400b87470f0602d400880170ea61e0c57b853b09f6002c3bd838300be1dd428a825f00721f4c4c8827b1465002e0088017003a1d4c3c18af70a7613642ca83f705b6016400c877508362c544cb800b0edd006657b853b09f60a9c343832514e61dba00bc011003a0b9400b801915ee14dc2338b1b0036009c10b8b030e81009e58d80b316061db200dc2e515ee14dc2338b1b14a6006c013803f0416087c10b87410d422b6c1a18191012617441468230807f2c6c226844f079e0d6452d82070e81009e1728745164e008637c8b410899006e1728af70a6e119c58d853d08d20c546168217059e2a9c3a04019803a004400b82e50b32165c00c878108160f9c16986170efa0e0c2568749169e14ac292852f09a61b742348743084e0bc4179801b04ee044415180af0de2091c2604019803a005c00c877d05ca02a200cc5970b320b941cb837505420fdc256874900a20e4c17a852d0a4a14bc05880af09ae136436e846906ce0bc4192810f059e0b44539846f057a1dc423a8739049e0fb4186850309c1005e17287550b16163420880170e9e00643a883e705a613a417882f305521464587851680330b9439d806100322c6c52d874c802f0b9400b40198a4a1084398401780c20c52008c0170022006441e87271071006e1788423053e0c943284019802e004400c801d07fe1494523802101b21f0a00cc01d07fe149436e821d00321f5c0cd801b040e2f9c093867b0e21006e402883b07fe14b426c801b106d00861d0811880370d9c0f38325018d004600e801b0822004400b80a515ee14e4269802107d60b4c21381e3004e00fc0c58237157e08a201fc41107d62bdc29c84d3003a0b4c136878b008e10da013caf70a7200841f584d30e860c94169826d0f7a1bfc53987b6804314ec27d84110ff2020c2f485e70bca2c0c43382db03da1b9c5ea81dd0d3a089200dc017002221f400c801d003612b43fe819b00420e944368127040e131c269801d05a60fac24d40219606127a00dc01d0022208400b887d10f604fc581886a8023005c00e83ef043a004420883ff0a5614942698a470dba2bdc22d835b00360b4c1368b210f09006e3e586850f29004600e83ff0a5614bc23485250dba134c25980170036008410e83ef05ca10fc025840b05a61d0c13682f1064a0a7c036819b002200fc013838316060a440298203040e092c15a8233026204bc0818008804f066c013406d80da0e0c1b8829480970ffc29286dd003208743fd819b17ce081c39681270cf5006e1f7801d05ca005c1ff852b09a6006c03f804b044a1ca420582d30e86109c19281e3047e29cc0c180e7078627e2025c01d002e0b941f7821d07fe14b426c852b0a5e11a400d802100fe12cc008839706ea0a841b3861718720bd41c9827905ae17ac0588177021e125c025823c80ff0ffc292819b0dba009e10e8be680430fbc1ff852b09a6207c169826d0f31006e3fd87f70f9e0b4c30b40178036008404288030faa02b400b882f00fe1c3c1d3818b175620a42e485c50b8e107c3d280b7045a009c1a6809301b5005e3ea85c908360cfc1d28093002e1b2c11488290f4a08b411c40ad841e066c4018835015a20bc554853714a61e941168202815b0e840cd820f01361c3c41a87a5184e0774365409b845e100410440858042006c00e821d07fe149452380850742116c202841301360ecc576833f01c60e9401480930496005c11480c3143a27dc51783070f39026e00e801b07fe00842928a47010a0e8422d8413080a14b41f782e50f4213641ba816a810b08741f780ad0f85009e1a483448043007400d8021010a009c0cd820f0136017c1c18123022e062c231409b804e083c0cd809b0792048a04dc01d004e083c0cd8449054214dc529809b0246081c116835f169a1eea04dc01d089214dc529853b09b213541508027041e066c1d083010836265c103835906be0a9414e832504ba0cdc19140278b6a009c3fa805f07220e0c28a82db00ea04dc38180130f15009e224853b01360e44153832514e6009a04dc3f709b20074180841b07c62c5402c87e70017002c1b983a8810b007400d802108221f3403f8709010a20640c583a700be30142714085841e066c224853714a6080c116879680430b941f7821d010a0ffc2928a4715622bdc1f780210d0a1e4c02f879080431f2402f839080370074010883d05ca20143eb84ad013620c4074883714b6) (ReplayFast.packedGroup 6 0x18b40ee85f307e2188203fc63506ea1de40538b910c5500f601e82e1154d008e114802280df07d4031c03f047d00de015803680bb08b4196404987d2102201fc195032600fc00cc2df05c2006201fc03f08760eec174801c807f07d411a819107f6008a01bc6370c8a08542fa402f8c6e18841088644805700ac10b871e80571aa410f878a8047006c00ac015013a277401b89c1002a02344d24015807e27740248a29012e0ae450e8a2d003a0bb4512806f002a09cc1348a2f03d6288a00ac0491452025c01f89dd145a00741768a2500de0a1c00c80fd0572287400a80371382021c011802f099e00ac1288a2304862d92024c9dd003a0bac516403f92ca00fc4ee80631382021c4c4847b175d00de02e8988805709141348250803f026401b82e280130f9c22282d30816107c0048743084e0c940f1801f0cb229cc34187ed024a1a441d283830106191c093819d08d6082c473823703221822004c6590a2e00241f3843f0816107c581868305ee01fc1ea400987ce1114169840b083e196400484270a3e146426c8a5308ce07043048b03071e1a0c3308aef03ce051410583df0d221a2c0198191074a0f04273823680131964169840b083e078c00480f30a3e146426c8a5308ce07043048b030d06198457781e704162fb43484009864a002400fc37914e61a0a004c65905660ad41e983e7001200ac304812b0175002632c83e7088a15cc2b8863507be0794024801f160208cc0978131001100ae192841f08062abc110868306621a441c28191163200340158255057a02ac07a404980921962039c66d07f602bc333864b0cd601cc25a80a501b2189a039c5fb0c9619ac0578667096a085406380670cca0fb4039863a815f0e5432580af07f6035c33585fb07e218ea06cc3410c75035e110864b0c7621c429b8a53033a114c59980b0815f189c05783fb0cd502be31d83410c9502a60c2813317e1029e150840f0b6102261728b1680eb085409580a880db0834075405b8806016a024c12d003d004e0098486808f004c078403d8026029a01bc01303ed00ce009803c8063004c156402b802601d2014c01306110036009800c8043004c15d40198092004e009800b003a00ac0108033005200dc17482e303ea01b4018815906260b940e98019008d01b60b389e6806300ac010802907f6036c2f085bf054205a2015c021006200dc158402180da004c01082e500390086015801300d6038c044801d0016008429b80ae804301b4009846716b62c6c01085af061e15da010c46714a6085c01040af87662ac41d085bc811317042e585b7002600ac014806b01ae038c2c485df0b56161c115825f140101b6009802b01ae039c20f83fb01c615242da85850bba04b4077857d015e03b40d185a701b22b5408b806d0bde302c06f84b702f605e4264808903de13ec25f82d901c2143a077c0e70026029400540e781de039c2f740ef870203b6005801281d30e5419a40e78b4e16d405f85e881bf16d405c85dc81b303642c240db87f6169a06cc5dd01da169a06bc02915e5004e00983fb0add004e2ac8575002615ac1ca855306820fc45da85510a962d1c2a740138aa6156c2ba80d70aca2ac429b8a530aba004c2a78abf0a9625642ac40d78056038c1b040c786fa034c05840c5872e056a061c00b0c61003e00780b081770854235408d8176023205ec00b0d2102ee247848316d502de3118635176a1882030c6450d2e19ac32f80130d11006e00d8060816b0c9457a40a986fa02a4252814081670d5c21087188163183c05980b50be2085405840b58166183c05a860b0422298430e40b58166082c201838d0c3a02d430c83750c3e183c30680bf10e2186c29d81f509b2187c05a8619072a02cc10586130c2208dc1508a9e816b02cc30f860f14fa187410a82110be2182c30680bf014a186a059c61f0c1e035c1fd861d0d0a1832058c3fb0c3900d65538035067502be10b82130af902960fa80a4815b066c1f7821116a62ee2054c37d08950186030825680e301c430f83bf0cb101c60388637045e1832052c19110c1000e001828e8147000c09b40a1800619ea04dc003028d02560018a648127000c436409180060eda045c003056d021600189968107000c1b7408180060f8a03fc19d0c8d01ee1ca83ae80e308b41d64061843617dc10885f280bf101c37e4025872a0e8432e401f84221282007c3a30135001e1be80bc80070b6c0018297003d00161c88601042a1a22001c003001e0bfc182800507c2001c0e589cf06da0ef4249811a800f00940198081001e069c00280250006001c2d4402580c20b8400783dd07b2001421a8061051601c2007c003048200160fa8061013202040da400380c2000c12783dd001e06d404b826f000a06c4040400f87ba0f6403d8061086206d418083030b660724012893511ba000c00a800f00be044a03dc43500f606d2036c5850bba03ec2d3406190d2130c04a8454804b01fc086810711c5001e003803f000e0f84012806102920a6a030c00716fd00965d681b4800f001c001824f03b1001e04181b5010a0c0418185b3000601bc2a68ba1024201ec0a5814d034600a409d802500c201b40e888db114623a44838007124d0216001824f04dd01b6036807e81070f741fc800a80ff0434482407185560ef2036c1070202))) (q (q (ReplayFast.packedGroup 6 0x2cc00880b0800f0034208802d000e004c03e802f03360fbc5b480b10c720e841e3837506f2190403380288027001c006800100de19041ba81f504420074224853b09b218e455080c4800f0034016834100fa0004110822d08220e3c0038a890a6e294c27a80b103062cf406a801300aa037400c4007801a00b41a0807d00de00b41168006801b00040128385005a008c058822f08220e8c543853701ca073c03e822103222c64009800d003e08da012c01d082200b401180b1045e0e8c543853909a6000401280e5018200d45da8642806b104405f82d3007203ca012c02d00fa03ac06f804301b1008e01b802d004a2a3c29b8467007e01f40728a5d006a008a01fcb4700010026004801c8063106c001402386ea016200dc247150214c429f8aef153a296c3414003805a008c00d80730156030c116800300fa01e4192833f016e2a6c29d84fb16ba02ca001c06700ca02ac061822d034602141fb8105018e30bc0ae8002803702ac0618413007e00b4058806f00fa03ac00d838514f60182011c073008a012434183790c8e00b402680b1074e008c03c803115de02540734031867e1a2c192852d09f62d74330402386f200b403e802314ba14a4018404d80de042403e40498c8e00fc01683f500ce0d0c5fb80b1086a01e434581e301c602e2022c02d0092013429b8a5308ce01140148067068602c40388079169201f2026caf70c7101161bc802d14ba0112024c341008b01bc03e4037957e0002018c00317b630ba016c01d0cb212c432483a108b614ec29b84d908ce192405d802d000200d41c780310c9e19541bc8aef041600dc3298779018a0e440bb841b01020134066403784162fd40004031880e02ec1f380450a7214dc269846700622bbc138864e8063101c02280310a6e119c05d83e710c6082c0218037009a01f2022c6150c9100de05d804306ea01f437980450c9d00c632980bb07ce01cc16984070416107c0008b03157e193c05883a3151e14e426984270092078c1c883a5012600c403e8151005d00c602681cb039a026c06e803700622dd2021c04304221924021821101ae007403f80350c9d010e20f80e4800f194c34880af0086027c3018025000d010e32980af008601f204fc6410442194c3488b33176a02c2021c1cf0a6e08441e88ab514a1007e0ba80431332007a001c3a70266027c00180a8801302ac004869480470fec01140e787f61b12017c3fb005d01861fd806081cb0fec239401b87f6006a071c3fb04cd005e1fd801681c30fec42b40df87f6129a06dc3fb095d03661fd824881af0fec13140d387f621aa065c3fb0f4903261fd87cc818f0fec30340c387f6191205dc3fb0cad02de1fd868881670fec32f40af87f61a3a055c3fb0d2d029e1fd87c0814b0fec40940a387f61cba050c3fb107902661fd87fc812f0fec43a409187f61ef2047c3fb104102361fd887a81170fec374408987f61fd2041c3fb0f0501b61fd86c680d70fec361406987f61b8a032c3fb0d0100ae35785f507f61ae435b86ad05ca1aac57b853708ce00ac028cb5916362d3c02883330d6a296c359405f80de1114133405d85ca113a02dc01902c100e61928331155e00e202cc3790cf9015e2028aa880731e74014c0390f6e1e9c3dc863f05ca10442d085a300ae1ed41f382d3005213a4178808909a6071c0348423084e09dc088800b0346130202bc63f00ae1ecc037800a80af1ee431f879d003a112429b83fb08ce1edc0d286f90f1100e631f838b001500de04b8032805314ac29c8b0c804f002c03e4005807e01aa000c00107f6181c30485f90bee008c04185f4800300043f8801d07f600140138039055e00cc114802903e210ba013c28d05d100163f882b907f6096412a800d01460014157802701960324045809301220e940b8841c804f02c4011801f00b202440134005807227cc02b83c5063605d2000c06500ba005422b806d0d8a006c02d805f006e2a8c29d853709ae13ec5298005010a013400083b0800b115c00d81f508360f5c0398005019e0c9c5ae8bd70cbd01b622b832b006b0ca41c3803480bf195410a869280b7101c02d8bfc80bb019402e83fb041608a4166837708e6023c1ca805f00da023202ec20b06ee007401e83fb0452023c03984490a6e294c233837f010a106c04c805d0382191204cc6490cae0e443bc864e811f1a5c34186470cb20fb40ce8458811b1a045db867e80cb1a44012865300ca00cc1058abd0c81019632986670d220094032807d07161a3c1f8864080db0dec2424065825610442b4856703460834036819b0a9a081c19d84c9098e19f426b84a309660dec0688a4d0a1607f407b89e100ca09cc088808f0301021e116819d082602ca041c3a107e20d8c209822d150e14dc529853b09b2135401e834f1652082c26281f5024e0d7c22380a10c06007415282a1064a07fc14e825d02fd004e2018b2500260e3c0a9815701ba0154014407d80fa0fec319407d8c4e01f404183ed07ce18ac52d80c2810701f404183790c56296c58140838c6a189403e8445074203941058bf5003501fe30a850503cd01f6312862f003a0a8431a8375088a188c03f801b010618ac03e80b103ba18b45c880a680fb0dd431a822f172201f2041c6250c6a1de431681dd016e02c203fc63506ea0e8406980b100fe) (ReplayFast.packedGroup 4 0x7c0048235001a034c0458083016a0102006c01502ee004428380c50042203c062800d0ea9008606286c8801b0fb4006401f8036002c016401b80320054009841b0416088459a807900060b3c192801b05ca0c4403c832502ee0b941d78399008e1c2a00dc0990116106c03c8325166a011c051817d0a0e11dc0534019811a08d4009831910ca082c57785250dba02f411087f70dca04ac1ed4013802602f4009808d0416088434887f70dca0b940958b590a4a1b741ed4013802600561ba83770116088400580aa802705dc00980c5007a203c0f48aad1029004e284850709f2004401e809701c202845ae808e8023119c105805d00120002006c0d100e900260298002800f07d4005400380e6000c00380088007001c323802d0156000400681e303ea07ec03e80e3002a08d4001869106ea02b45dc810900ee14ac05884b3026606b4067804f00aa016a001c02d0002001c0068003002210ac61780b0801b003403186908023191c055805f00350036006868b08360c5c4c68021047d00360558647001a13dc2338bb900fa088411d400d81560dd400680b102122acc5e7831f00f900360c1823e800f001c0168011015e003400080b3018621c429d84fb002602c40ee80b70d0e00f40324013976a030a008c007001a000401880b700c2)) (q (ReplayFast.packedGroup 3 0x64400280008013002402580028013002400683950416003c1ba80110016009c1f784b1078d00461ba81770416007400182e500ba01ec2928325148e015c03c400f82ee082c0078221002200ac06583770822005c0744011954614dc529801106b20ddc299806a80230074551853b09b2031401d832500f2106c052806d09960322007c1770016009c00e80c303322a8c29d84d9001e036c06280b2801f082c0c1800f005900360048003001a082c0058221003a0b9400880510f4214945238af70f25004620980870d82148c1d087c8801b082c04880af001608840348c310111002600e823500260c6420d80190036) (ReplayFast.packedGroup 1 0x30002012c01980010096027415c8175093a2eca000c00b03ea0014000823e800b001c11d40018012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17159 : (runProg 6 (evenMask 217) (s17159,get4 s17159 0) p17159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h64 h78 h79 h91 h96 h102 h106 h109 h128
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u109 (R u106 (R u102 Z2379 102) 106) 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u13 := (R u77 Z599 77)
  have u73 := (R u109 (R u79 (R u77 Z638 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z640 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z641 77) 79) 109)
  have u80 := (R u111 (R u79 (R u77 Z735 77) 79) 111)
  have u75 := (R u111 (R u79 (R u77 Z744 77) 79) 111)
  have u71 := (R u111 (R u79 (R u77 Z746 77) 79) 111)
  have u95 := (R u111 (R u79 (R u77 Z747 77) 79) 111)
  have good : Claims4 f s17159 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5722 u103 103) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1469,(R Z7598 u95 95),Z1469,Z1469⟩,(R u121 Z2981 121),(R Z4763 u78 78)⟩,⟨⟨(R (R Z487 u73 73) u78 78),Z5958,(R (R Z487 u73 73) u78 78),(R (R Z487 u73 73) u78 78)⟩,(R u68 Z1857 68),Z3382,(R Z4892 u78 78)⟩,⟨⟨(R u4 Z976 4),Z6442,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 (R u117 Z2544 117) 121),Z3806,(R Z5232 u93 93)⟩,⟨⟨(R Z1207 u32 32),(R (R Z6978 u71 71) u110 110),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u117 Z2781 117),(R Z4228 u112 112),(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5752 u103 103) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1537 96),(R Z7750 u110 110),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z3072,(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z666,(R Z6058 u71 71),Z666,Z666⟩,Z2038,Z3530,(R Z5074 u93 93)⟩,⟨⟨(R u68 Z1013 68),Z6550,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2662,Z3866,(R Z5302 u127 127)⟩,⟨⟨(R (R (R Z1282 u73 73) u91 91) u93 93),(R Z7128 u95 95),(R (R (R Z1282 u73 73) u91 91) u93 93),(R (R (R Z1282 u73 73) u91 91) u93 93)⟩,(R u53 Z2820 53),(R Z4345 u91 91),(R (R Z5477 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5840 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7839 u64 64) u110 110) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4809 u78 78) u91 91)⟩,⟨⟨Z833,(R (R Z6174 u75 75) u80 80),Z833,Z833⟩,(R (R u106 (R Z2185 u105 105) 106) u110 110),Z3586,(R Z5111 u93 93)⟩,⟨⟨Z1098,Z6682,Z1098,Z1098⟩,Z2700,(R Z3930 u103 103),(R Z5334 u93 93)⟩,⟨⟨Z1325,(R (R (R Z7256 u64 64) u75 75) u128 128),Z1325,Z1325⟩,Z2908,(R (R Z4552 u103 103) u127 127),(R (R Z5508 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5857,(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1813 u103 103) u107 107),(R (R Z3235 u47 47) u64 64),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨Z911,Z6354,Z911,Z911⟩,(R u106 Z2284 106),Z3732,Z5187⟩,⟨⟨Z1135,(R Z6844 u110 110),Z1135,Z1135⟩,(R u53 Z2736 53),(R Z4026 u78 78),(R Z5397 u112 112)⟩,⟨⟨Z1367,(R (R Z7455 u80 80) u95 95),Z1367,Z1367⟩,(R u121 Z2943 121),Z4716,(R (R Z5570 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5735 u103 103) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1473 u13 13),(R (R Z7656 u95 95) u110 110),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u57 Z3001 57),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u4 Z554 4),Z5982,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1863 68),Z3424,(R Z4896 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6470,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2581,Z3828,(R Z5266 u103 103)⟩,⟨⟨(R u96 Z1216 96),(R (R (R Z7000 u64 64) u71 71) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u117 Z2786 117),(R Z4252 u127 127),(R (R Z5425 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5805 u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z7762 u64 64) u128 128),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,Z3086,(R (R Z4792 u78 78) u112 112)⟩,⟨⟨Z670,(R (R Z6086 u71 71) u110 110),Z670,Z670⟩,(R Z2053 u38 38),Z3545,(R (R Z5088 u91 91) u93 93)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2668,Z3875,(R Z5309 u127 127)⟩,⟨⟨Z1302,(R Z7154 u110 110),Z1302,Z1302⟩,(R u117 Z2845 117),(R (R Z4366 u91 91) u127 127),(R (R Z5489 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5844 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u1 Z1672 1),(R Z3179 u64 64),(R (R (R Z4815 u78 78) u93 93) u103 103)⟩,⟨⟨(R u65 Z849 65),(R Z6194 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2198,Z3594,(R (R Z5147 u103 103) u127 127)⟩,⟨⟨Z1114,(R (R Z6710 u64 64) u128 128),Z1114,Z1114⟩,Z2709,Z3966,(R (R Z5339 u93 93) u127 127)⟩,⟨⟨Z1331,(R Z7281 u75 75),Z1331,Z1331⟩,(R u57 Z2914 57),(R Z4616 u107 107),(R (R Z5538 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z5861 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1822 4),Z3337,(R (R Z4873 u78 78) u107 107)⟩,⟨⟨Z917,Z6374,Z917,Z917⟩,Z2465,Z3759,(R Z5192 u127 127)⟩,⟨⟨Z1155,(R Z6865 u110 110),Z1155,Z1155⟩,(R u117 Z2742 117),(R Z4035 u78 78),(R Z5401 u112 112)⟩,⟨⟨Z1404,(R (R (R Z7478 u64 64) u80 80) u128 128),Z1404,Z1404⟩,(R u57 Z2948 57),Z4724,(R (R Z5576 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5743 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1507,Z7721,Z1507,Z1507⟩,(R u57 Z3011 57),(R (R Z4773 u78 78) u103 103)⟩,⟨⟨(R u4 Z563 4),(R Z6014 u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R u102 (R Z1971 u101 101) 102) u110 110),Z3471,(R (R Z4900 u78 78) u127 127)⟩,⟨⟨(R u4 Z990 4),(R (R Z6490 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2608,Z3835,(R (R Z5284 u107 107) u127 127)⟩,⟨⟨(R u96 Z1223 96),(R (R (R Z7021 u64 64) u71 71) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2806,Z4296,(R (R Z5459 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5810 u107 107) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1571,(R (R Z7778 u95 95) u110 110),Z1571,Z1571⟩,Z3098,(R Z4796 u78 78)⟩,⟨⟨Z773,Z6114,Z773,Z773⟩,(R (R Z2081 u103 103) u112 112),Z3563,(R Z5096 u91 91)⟩,⟨⟨(R u53 Z1043 53),(R Z6638 u110 110),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2677,Z3879,(R (R Z5316 u91 91) u103 103)⟩,⟨⟨Z1312,(R (R (R Z7193 u75 75) u80 80) u95 95),Z1312,Z1312⟩,(R Z2880 u64 64),(R Z4401 u93 93),(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R Z251 u38 38),(R Z5848 u112 112),(R Z251 u38 38),(R Z251 u38 38)⟩,(R (R Z1734 u38 38) u42 42),Z3183,(R (R Z4821 u78 78) u93 93)⟩,⟨⟨Z882,(R (R Z6218 u75 75) u110 110),Z882,Z882⟩,Z2247,Z3620,(R Z5175 u112 112)⟩,⟨⟨Z1123,Z6741,Z1123,Z1123⟩,Z2715,(R Z3988 u78 78),(R Z5370 u103 103)⟩,⟨⟨Z1339,(R (R (R Z7433 u64 64) u80 80) u128 128),Z1339,Z1339⟩,(R u57 Z2922 57),(R Z4665 u112 112),(R (R (R Z5552 u93 93) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z379 68),Z5866,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u4 Z1833 4),Z3353,(R (R Z4884 u78 78) u112 112)⟩,⟨⟨Z944,(R (R Z6398 u64 64) u128 128),Z944,Z944⟩,(R (R Z2475 u47 47) u64 64),Z3778,(R Z5207 u127 127)⟩,⟨⟨(R Z1178 u71 71),(R (R Z6886 u71 71) u80 80),(R Z1178 u71 71),(R Z1178 u71 71)⟩,Z2753,(R (R Z4045 u78 78) u127 127),(R Z5407 u127 127)⟩,⟨⟨(R u96 Z1431 96),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u57 Z2955 57),(R Z4751 u78 78),(R (R Z5580 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5748 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1517,(R (R Z7737 u95 95) u110 110),Z1517,Z1517⟩,(R u57 Z3015 57),(R Z4780 u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R Z6034 u71 71) u75 75),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1978,Z3489,(R Z5059 u93 93)⟩,⟨⟨(R u68 Z1006 68),Z6514,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2635,Z3859,(R Z5295 u112 112)⟩,⟨⟨(R u57 Z1239 57),(R Z7076 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2810 53),(R Z4311 u127 127),(R (R (R Z5463 u91 91) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5814 u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z7787 u95 95) u110 110),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z3102,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6142,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,(R u106 Z2177 106),Z3575,(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z6658 u110 110),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2692,Z3883,(R (R Z5326 u91 91) u127 127)⟩,⟨⟨Z1317,(R (R (R Z7237 u64 64) u75 75) u128 128),Z1317,Z1317⟩,Z2901,(R (R Z4520 u103 103) u107 107),(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R (R Z5852 u112 112) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,(R u106 (R u102 Z1749 102) 106),(R (R Z3209 u110 110) u125 125),(R (R (R Z4825 u78 78) u93 93) u127 127)⟩,⟨⟨Z895,(R Z6310 u80 80),Z895,Z895⟩,(R Z2264 u42 42),Z3696,Z5181⟩,⟨⟨Z1127,(R (R Z6784 u80 80) u95 95),Z1127,Z1127⟩,(R u53 Z2725 53),(R (R Z3996 u78 78) u93 93),(R Z5386 u107 107)⟩,⟨⟨Z1358,(R (R Z7449 u80 80) u110 110),Z1358,Z1358⟩,(R u121 Z2932 121),(R Z4690 u127 127),(R (R Z5566 u93 93) u112 112)⟩⟩,⟨⟨⟨Z461,(R Z5870 u127 127),Z461,Z461⟩,(R u4 Z1838 4),Z3372,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R Z968 u91 91),Z6422,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3787,(R (R Z5226 u93 93) u107 107)⟩,⟨⟨Z1183,(R (R Z6940 u71 71) u80 80),Z1183,Z1183⟩,(R u53 Z2758 53),(R Z4164 u112 112),Z5412⟩,⟨⟨Z1436,(R (R (R Z7563 u64 64) u110 110) u128 128),Z1436,Z1436⟩,(R u121 Z2976 121),(R (R Z4757 u78 78) u103 103),(R Z5584 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5723 u103 103) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1470 u13 13),(R Z7599 u95 95),(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4764 u78 78)⟩,⟨⟨(R Z515 u15 15),(R Z5962 u75 75),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u68 Z1859 68),Z3413,(R (R Z4893 u78 78) u127 127)⟩,⟨⟨(R u4 Z978 4),(R (R Z6446 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 (R u117 Z2550 117) 121),Z3823,(R Z5233 u93 93)⟩,⟨⟨(R u96 Z1210 96),(R (R (R Z6981 u64 64) u71 71) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u117 (R u102 Z2782 102) 117),Z4246,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5797 u107 107) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1539 96),(R (R Z7753 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R Z3073 u64 64),(R (R Z4785 u78 78) u93 93)⟩,⟨⟨Z667,(R Z6074 u71 71),Z667,Z667⟩,Z2039,Z3531,(R Z5081 u112 112)⟩,⟨⟨(R u68 Z1015 68),(R Z6554 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2663,Z3868,Z5305⟩,⟨⟨Z1288,(R Z7133 u110 110),Z1288,Z1288⟩,(R u53 Z2821 53),(R Z4347 u91 91),(R (R Z5478 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5841 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1659,(R (R (R Z7845 u64 64) u110 110) u128 128),Z1659,Z1659⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4810 u78 78) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z6178 u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u106 (R Z2186 u105 105) 106),Z3589,(R Z5113 u93 93)⟩,⟨⟨Z1100,(R (R Z6686 u64 64) u128 128),Z1100,Z1100⟩,Z2703,Z3950,(R Z5335 u93 93)⟩,⟨⟨Z1326,(R (R Z7259 u75 75) u95 95),Z1326,Z1326⟩,(R Z2909 u128 128),(R (R Z4596 u107 107) u112 112),(R (R (R Z5533 u93 93) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5858,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1814 u103 103),Z3317,(R (R (R Z4869 u78 78) u107 107) u112 112)⟩,⟨⟨Z913,Z6358,Z913,Z913⟩,(R (R Z2293 u107 107) u112 112),Z3746,Z5188⟩,⟨⟨Z1137,Z6846,Z1137,Z1137⟩,(R u117 Z2737 117),(R Z4028 u78 78),(R Z5398 u112 112)⟩,⟨⟨Z1394,(R (R Z7456 u80 80) u95 95),Z1394,Z1394⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4720 u127 127),(R (R (R Z5571 u93 93) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5736 u103 103) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1500,(R (R (R Z7659 u64 64) u95 95) u128 128),Z1500,Z1500⟩,(R u57 Z3002 57),(R Z4768 u78 78)⟩,⟨⟨(R u4 Z555 4),Z5986,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1864 68),Z3428,(R (R Z4897 u78 78) u127 127)⟩,⟨⟨(R u4 Z986 4),Z6474,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2582,Z3829,(R (R Z5267 u103 103) u127 127)⟩,⟨⟨(R u96 Z1217 96),(R (R (R Z7005 u71 71) u95 95) u110 110),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u117 (R u102 Z2787 102) 117),(R Z4269 u103 103),(R (R Z5429 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5806 u107 107) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1564,(R Z7764 u110 110),Z1564,Z1564⟩,Z3087,(R Z4793 u78 78)⟩,⟨⟨Z671,(R Z6094 u71 71),Z671,Z671⟩,(R Z2056 u38 38),Z3546,(R (R Z5091 u91 91) u103 103)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6626 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2670,Z3876,Z5310⟩,⟨⟨Z1305,(R (R Z7162 u64 64) u128 128),Z1305,Z1305⟩,(R (R Z2857 u103 103) u127 127),(R (R Z4368 u91 91) u127 127),(R (R Z5490 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5845 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u65 Z1689 65),(R Z3180 u64 64),(R (R (R Z4817 u78 78) u93 93) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z6206 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2210 u47 47),Z3596,(R Z5163 u107 107)⟩,⟨⟨Z1116,(R Z6733 u80 80),Z1116,Z1116⟩,Z2710,(R Z3980 u78 78),(R (R Z5364 u103 103) u107 107)⟩,⟨⟨Z1336,(R (R (R Z7282 u64 64) u75 75) u128 128),Z1336,Z1336⟩,(R u57 Z2916 57),(R (R Z4620 u107 107) u127 127),(R (R Z5539 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z5862 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1825 4),Z3341,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨Z926,Z6378,Z926,Z926⟩,Z2467,Z3761,(R Z5194 u93 93)⟩,⟨⟨Z1156,(R (R Z6873 u64 64) u128 128),Z1156,Z1156⟩,(R u117 Z2745 117),(R Z4036 u78 78),(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R Z1415 u32 32),(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u57 Z2950 57),(R Z4727 u127 127),(R Z5577 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5745 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1508,(R (R Z7722 u64 64) u128 128),Z1508,Z1508⟩,(R u57 Z3012 57),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u4 Z564 4),Z6022,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R u102 (R Z1972 u101 101) 102) u110 110),Z3472,(R Z4901 u78 78)⟩,⟨⟨(R u68 Z999 68),Z6494,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2611,Z3837,(R Z5292 u112 112)⟩,⟨⟨(R u96 Z1226 96),(R Z7072 u80 80),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u53 Z2807 53),Z4305,(R (R Z5460 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5811 u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z7781 u64 64) u95 95) u128 128),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,(R Z3099 u128 128),(R Z4797 u78 78)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6118,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u57 Z2097 57),Z3566,(R Z5098 u91 91)⟩,⟨⟨(R u117 Z1053 117),Z6646,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2681,Z3880,(R (R Z5318 u91 91) u107 107)⟩,⟨⟨Z1313,(R Z7205 u75 75),Z1313,Z1313⟩,(R Z2881 u64 64),(R Z4403 u93 93),(R Z5495 u91 91)⟩⟩,⟨⟨⟨(R Z254 u38 38),(R (R Z5849 u112 112) u127 127),(R Z254 u38 38),(R Z254 u38 38)⟩,(R u106 Z1740 106),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R Z4822 u78 78) u93 93)⟩,⟨⟨Z885,(R Z6226 u75 75),Z885,Z885⟩,Z2248,Z3641,(R Z5176 u112 112)⟩,⟨⟨Z1124,(R Z6744 u110 110),Z1124,Z1124⟩,Z2716,(R (R Z3992 u78 78) u91 91),(R Z5371 u103 103)⟩,⟨⟨Z1346,(R (R (R Z7443 u64 64) u80 80) u128 128),Z1346,Z1346⟩,(R u57 Z2928 57),(R Z4668 u112 112),(R (R Z5554 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5867 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1834 4),Z3355,(R (R Z4885 u78 78) u112 112)⟩,⟨⟨Z956,Z6402,Z956,Z956⟩,(R (R Z2477 u47 47) u64 64),Z3780,(R (R Z5208 u91 91) u93 93)⟩,⟨⟨(R (R Z1179 u71 71) u95 95),(R (R Z6910 u71 71) u75 75),(R (R Z1179 u71 71) u95 95),(R (R Z1179 u71 71) u95 95)⟩,(R u53 Z2754 53),(R (R Z4047 u78 78) u127 127),Z5408⟩,⟨⟨(R u96 Z1432 96),Z7491,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u121 Z2973 121),(R Z4752 u78 78),(R Z5581 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5749 u103 103) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1518,(R (R (R Z7740 u64 64) u95 95) u128 128),Z1518,Z1518⟩,(R u121 Z3027 121),(R Z4781 u78 78)⟩,⟨⟨Z663,(R Z6046 u71 71),Z663,Z663⟩,Z1984,Z3491,(R Z5066 u112 112)⟩,⟨⟨(R u68 Z1008 68),(R Z6518 u110 110),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2639,Z3860,(R Z5296 u112 112)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7078 u80 80) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2817 53),(R Z4312 u127 127),(R (R (R Z5474 u91 91) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5815 u107 107) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R (R Z7793 u64 64) u95 95) u110 110) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,(R Z3103 u128 128),(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6146,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u106 Z2178 106),Z3577,(R (R Z5108 u93 93) u112 112)⟩,⟨⟨Z1076,Z6666,Z1076,Z1076⟩,Z2693,Z3884,(R (R Z5329 u93 93) u103 103)⟩,⟨⟨Z1319,(R Z7242 u75 75),Z1319,Z1319⟩,Z2904,(R (R Z4528 u103 103) u112 112),(R Z5501 u91 91)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5853,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u106 (R u102 Z1755 102) 106),(R (R Z3232 u47 47) u64 64),(R (R (R Z4852 u78 78) u103 103) u112 112)⟩,⟨⟨Z899,(R Z6322 u80 80),Z899,Z899⟩,(R Z2266 u42 42),Z3719,(R Z5182 u127 127)⟩,⟨⟨Z1128,(R (R Z6789 u80 80) u110 110),Z1128,Z1128⟩,(R u53 Z2729 53),(R (R Z4008 u78 78) u103 103),(R Z5387 u107 107)⟩,⟨⟨Z1363,(R Z7451 u80 80),Z1363,Z1363⟩,(R u121 Z2934 121),(R Z4692 u127 127),(R (R Z5567 u93 93) u112 112)⟩⟩,⟨⟨⟨(R Z462 u42 42),(R Z5871 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u68 Z1848 68),Z3373,(R Z4889 u78 78)⟩,⟨⟨(R Z969 u91 91),Z6426,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u57 (R u53 Z2524 53) 57),Z3789,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨Z1185,(R (R Z6967 u71 71) u110 110),Z1185,Z1185⟩,(R u53 Z2760 53),Z4181,Z5413⟩,⟨⟨(R u96 Z1438 96),(R Z7574 u110 110),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z4759 u78 78) u107 107),(R (R Z5585 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1471 u13 13),(R (R Z7601 u95 95) u110 110),(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2999,(R Z4765 u78 78)⟩,⟨⟨(R u4 Z548 4),Z5974,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1860 68),Z3415,(R Z4894 u78 78)⟩,⟨⟨(R u4 Z980 4),Z6450,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 (R u117 Z2551 117) 121),Z3826,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1212,(R Z6995 u71 71),Z1212,Z1212⟩,(R u117 Z2783 117),Z4248,(R (R (R Z5420 u91 91) u93 93) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5800 u107 107) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1541 96),(R (R Z7758 u64 64) u128 128),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R Z3074 u64 64),(R (R Z4788 u78 78) u103 103)⟩,⟨⟨Z668,(R Z6078 u71 71),Z668,Z668⟩,Z2047,Z3534,Z5086⟩,⟨⟨(R u68 Z1016 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2666,Z3873,(R Z5306 u127 127)⟩,⟨⟨Z1299,(R (R Z7136 u64 64) u128 128),Z1299,Z1299⟩,(R u117 Z2833 117),(R Z4356 u91 91),(R (R Z5479 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5842 u112 112) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u1 Z1663 1),Z3158,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z6182 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3591,(R (R Z5114 u93 93) u127 127)⟩,⟨⟨Z1101,(R Z6694 u110 110),Z1101,Z1101⟩,Z2706,Z3954,(R Z5336 u93 93)⟩,⟨⟨Z1328,(R (R (R Z7261 u75 75) u95 95) u110 110),Z1328,Z1328⟩,(R Z2910 u128 128),(R Z4613 u107 107),(R (R (R Z5535 u93 93) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z5859 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R Z1816 u103 103) u107 107),Z3319,(R (R Z4870 u78 78) u107 107)⟩,⟨⟨Z914,Z6362,Z914,Z914⟩,Z2364,Z3756,(R Z5189 u127 127)⟩,⟨⟨Z1146,(R (R Z6847 u64 64) u128 128),Z1146,Z1146⟩,(R u117 Z2738 117),(R Z4032 u78 78),(R Z5399 u112 112)⟩,⟨⟨Z1398,(R (R (R Z7457 u80 80) u95 95) u110 110),Z1398,Z1398⟩,Z2946,Z4721,(R Z5572 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R Z5737 u103 103) u112 112) u127 127),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1505,(R Z7669 u110 110),Z1505,Z1505⟩,(R u57 Z3003 57),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u4 Z557 4),Z6002,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u102 Z1963 102),Z3469,(R Z4898 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z6478 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2585,Z3830,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨(R u96 Z1219 96),(R (R (R (R Z7008 u64 64) u71 71) u95 95) u128 128),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u117 Z2788 117),(R Z4271 u103 103),(R (R (R Z5455 u91 91) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5807 u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1566,(R (R (R Z7765 u64 64) u110 110) u128 128),Z1566,Z1566⟩,Z3088,(R Z4794 u78 78)⟩,⟨⟨Z672,(R (R (R Z6098 u64 64) u71 71) u128 128),Z672,Z672⟩,(R u102 Z2068 102),Z3547,(R (R Z5093 u91 91) u107 107)⟩,⟨⟨(R u53 Z1038 53),Z6630,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2671,Z3877,(R Z5311 u127 127)⟩,⟨⟨Z1310,(R (R (R Z7169 u64 64) u110 110) u128 128),Z1310,Z1310⟩,Z2859,(R (R Z4396 u93 93) u112 112),(R (R Z5491 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z5846 u112 112) u127 127),(R u1 Z188 1),(R u1 Z188 1)⟩,(R (R Z1706 u101 101) u105 105),(R Z3181 u64 64),(R (R (R Z4819 u78 78) u93 93) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z6210 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2212 u47 47),Z3608,(R (R Z5164 u107 107) u127 127)⟩,⟨⟨Z1119,Z6738,Z1119,Z1119⟩,Z2713,(R Z3982 u78 78),(R Z5367 u103 103)⟩,⟨⟨Z1337,(R (R (R Z7292 u64 64) u75 75) u128 128),Z1337,Z1337⟩,(R u57 Z2917 57),(R Z4656 u112 112),(R (R Z5540 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u68 Z372 68),Z5864,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1827 4),Z3351,(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨Z935,(R Z6386 u110 110),Z935,Z935⟩,Z2469,Z3762,(R Z5201 u112 112)⟩,⟨⟨(R (R Z1176 u71 71) u95 95),(R Z6879 u110 110),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,(R u117 Z2748 117),(R Z4040 u78 78),Z5405⟩,⟨⟨(R Z1419 u32 32),(R (R Z7484 u80 80) u110 110),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u57 Z2951 57),(R Z4728 u127 127),(R Z5578 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5746 u103 103) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1509,(R Z7723 u110 110),Z1509,Z1509⟩,(R u57 Z3013 57),(R Z4778 u78 78)⟩,⟨⟨(R u68 Z586 68),(R (R Z6026 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R u102 (R Z1974 u101 101) 102) u110 110),Z3475,(R (R Z4902 u78 78) u127 127)⟩,⟨⟨(R u68 Z1002 68),Z6506,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2623,Z3854,(R Z5293 u112 112)⟩,⟨⟨(R u96 Z1228 96),(R (R Z7073 u80 80) u95 95),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u53 Z2808 53),Z4308,(R (R Z5461 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5812 u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1643 96),(R Z7785 u95 95),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z3100 u128 128),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨(R Z780 u15 15),Z6126,(R Z780 u15 15),(R Z780 u15 15)⟩,(R u57 Z2099 57),Z3568,(R Z5099 u91 91)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6650 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2683,Z3881,(R (R Z5320 u91 91) u112 112)⟩,⟨⟨Z1315,(R Z7221 u75 75),Z1315,Z1315⟩,(R Z2883 u64 64),(R Z4416 u93 93),(R Z5496 u91 91)⟩⟩,⟨⟨⟨(R u102 Z270 102),(R Z5850 u112 112),(R u102 Z270 102),(R u102 Z270 102)⟩,(R u106 (R u102 Z1743 102) 106),(R (R Z3206 u125 125) u128 128),(R (R Z4823 u78 78) u93 93)⟩,⟨⟨Z887,(R (R (R Z6230 u64 64) u75 75) u128 128),Z887,Z887⟩,Z2249,Z3684,(R (R Z5177 u112 112) u127 127)⟩,⟨⟨Z1125,(R (R Z6747 u64 64) u128 128),Z1125,Z1125⟩,Z2718,(R (R Z3993 u78 78) u93 93),(R (R Z5372 u103 103) u127 127)⟩,⟨⟨Z1347,(R (R Z7444 u80 80) u95 95),Z1347,Z1347⟩,(R u57 Z2929 57),(R (R Z4672 u112 112) u127 127),(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5868 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u4 Z1836 4),Z3357,(R (R Z4886 u78 78) u112 112)⟩,⟨⟨(R Z964 u91 91),Z6410,(R Z964 u91 91),(R Z964 u91 91)⟩,(R (R Z2478 u47 47) u64 64),Z3784,(R (R Z5215 u91 91) u112 112)⟩,⟨⟨(R (R Z1180 u71 71) u95 95),(R (R Z6934 u71 71) u80 80),(R (R Z1180 u71 71) u95 95),(R (R Z1180 u71 71) u95 95)⟩,(R u53 Z2755 53),(R (R Z4048 u78 78) u127 127),Z5410⟩,⟨⟨(R u96 Z1433 96),(R Z7522 u95 95),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u121 Z2974 121),(R (R Z4753 u78 78) u91 91),(R Z5582 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5750 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1519,(R (R Z7747 u64 64) u128 128),Z1519,Z1519⟩,(R (R (R Z3050 u91 91) u107 107) u127 127),(R Z4782 u78 78)⟩,⟨⟨Z664,(R Z6050 u71 71),Z664,Z664⟩,(R Z1998 u47 47),Z3495,Z5071⟩,⟨⟨(R u68 Z1010 68),(R (R Z6530 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2660,Z3861,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2818 53),(R (R Z4328 u91 91) u103 103),(R (R Z5475 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5816 u107 107) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R (R Z7796 u64 64) u95 95) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,(R Z3104 u128 128),(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨(R Z784 u32 32),(R Z6154 u110 110),(R Z784 u32 32),(R Z784 u32 32)⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3583,(R Z5109 u93 93)⟩,⟨⟨Z1087,(R (R Z6670 u64 64) u128 128),Z1087,Z1087⟩,Z2694,Z3885,(R (R Z5331 u93 93) u107 107)⟩,⟨⟨Z1320,(R (R Z7248 u75 75) u95 95),Z1320,Z1320⟩,(R Z2906 u128 128),(R Z4536 u103 103),(R Z5504 u91 91)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5855,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1765,(R Z3233 u64 64),(R (R Z4855 u78 78) u103 103)⟩,⟨⟨Z901,(R (R (R Z6346 u64 64) u80 80) u128 128),Z901,Z901⟩,(R Z2268 u42 42),Z3727,Z5183⟩,⟨⟨Z1129,(R Z6791 u80 80),Z1129,Z1129⟩,(R u53 Z2732 53),(R (R Z4016 u78 78) u107 107),(R Z5388 u107 107)⟩,⟨⟨Z1364,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1364,Z1364⟩,(R u121 Z2936 121),Z4704,(R (R Z5568 u93 93) u112 112)⟩⟩,⟨⟨⟨(R Z466 u42 42),(R Z5872 u127 127),(R Z466 u42 42),(R Z466 u42 42)⟩,(R u68 Z1851 68),Z3375,(R Z4890 u78 78)⟩,⟨⟨Z970,Z6430,Z970,Z970⟩,(R u57 (R u53 Z2525 53) 57),Z3799,(R Z5229 u93 93)⟩,⟨⟨Z1186,(R (R (R Z6970 u64 64) u71 71) u128 128),Z1186,Z1186⟩,(R u53 Z2762 53),Z4184,(R Z5414 u127 127)⟩,⟨⟨(R u96 Z1439 96),(R (R Z7577 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u121 Z2979 121),(R (R Z4761 u78 78) u112 112),(R (R Z5586 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5734 u103 103) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1472 u13 13),(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R u57 Z3000 57),(R Z4766 u78 78)⟩,⟨⟨(R u4 Z551 4),Z5978,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1862 68),Z3417,(R Z4895 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6466,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2576,Z3827,(R (R Z5261 u103 103) u112 112)⟩,⟨⟨(R u96 Z1213 96),(R (R Z6997 u71 71) u110 110),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u117 (R u102 Z2785 102) 117),(R Z4250 u127 127),(R (R (R Z5424 u91 91) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1544,(R Z7759 u110 110),Z1544,Z1544⟩,(R Z3075 u64 64),(R (R Z4790 u78 78) u107 107)⟩,⟨⟨Z669,(R Z6082 u71 71),Z669,Z669⟩,(R Z2052 u38 38),Z3540,(R Z5087 u127 127)⟩,⟨⟨Z1023,(R Z6574 u95 95),Z1023,Z1023⟩,Z2667,Z3874,Z5308⟩,⟨⟨Z1300,(R (R Z7141 u95 95) u110 110),Z1300,Z1300⟩,(R u117 Z2836 117),(R Z4364 u91 91),(R (R Z5488 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5843 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u1 Z1668 1),Z3177,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6190 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2193,Z3593,(R Z5146 u103 103)⟩,⟨⟨Z1108,(R (R (R Z6698 u64 64) u110 110) u128 128),Z1108,Z1108⟩,Z2707,Z3958,(R Z5338 u93 93)⟩,⟨⟨Z1329,(R (R Z7274 u75 75) u110 110),Z1329,Z1329⟩,(R Z2911 u128 128),(R Z4615 u107 107),(R (R Z5537 u93 93) u103 103)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5860,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1818,Z3331,(R (R Z4872 u78 78) u107 107)⟩,⟨⟨Z916,Z6370,Z916,Z916⟩,(R (R (R Z2370 u38 38) u42 42) u45 45),Z3758,Z5190⟩,⟨⟨Z1151,(R (R Z6852 u95 95) u110 110),Z1151,Z1151⟩,(R u117 Z2741 117),(R Z4033 u78 78),(R Z5400 u112 112)⟩,⟨⟨Z1403,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z1403,Z1403⟩,(R u57 Z2947 57),Z4723,(R Z5575 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5742 u103 103) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1506,(R Z7699 u95 95),Z1506,Z1506⟩,(R u57 Z3010 57),(R (R Z4770 u78 78) u93 93)⟩,⟨⟨(R u4 Z560 4),Z6010,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u102 Z1966 102),Z3470,(R Z4899 u78 78)⟩,⟨⟨(R u4 Z989 4),Z6486,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2607,Z3833,(R Z5283 u107 107)⟩,⟨⟨(R u96 Z1222 96),(R (R Z7018 u71 71) u110 110),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u117 (R u102 Z2789 102) 117),(R Z4272 u103 103),(R (R (R Z5457 u91 91) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5809 u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1568,(R (R Z7768 u64 64) u128 128),Z1568,Z1568⟩,Z3092,(R Z4795 u78 78)⟩,⟨⟨Z771,(R Z6102 u75 75),Z771,Z771⟩,(R u102 Z2072 102),Z3550,(R (R Z5095 u91 91) u112 112)⟩,⟨⟨(R u53 Z1041 53),Z6634,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2675,Z3878,(R Z5312 u127 127)⟩,⟨⟨Z1311,(R (R Z7172 u64 64) u128 128),Z1311,Z1311⟩,Z2878,(R Z4400 u93 93),(R (R Z5492 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z250 u38 38),(R Z5847 u112 112),(R Z250 u38 38),(R Z250 u38 38)⟩,Z1712,(R Z3182 u64 64),(R (R Z4820 u78 78) u93 93)⟩,⟨⟨Z864,(R Z6214 u75 75),Z864,Z864⟩,Z2242,Z3613,(R Z5172 u112 112)⟩,⟨⟨Z1121,(R Z6739 u95 95),Z1121,Z1121⟩,Z2714,(R Z3984 u78 78),(R Z5369 u103 103)⟩,⟨⟨Z1338,(R Z7428 u80 80),Z1338,Z1338⟩,(R u57 Z2918 57),(R Z4660 u112 112),(R (R (R Z5541 u93 93) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z373 68),(R Z5865 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u4 Z1828 4),Z3352,(R (R Z4883 u78 78) u112 112)⟩,⟨⟨Z940,Z6394,Z940,Z940⟩,Z2472,Z3775,Z5206⟩,⟨⟨(R Z1177 u95 95),(R (R (R Z6880 u64 64) u110 110) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z4044 u78 78),Z5406⟩,⟨⟨(R Z1420 u32 32),(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 Z2953 57),(R Z4732 u127 127),(R Z5579 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5747 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1510,(R (R (R Z7729 u64 64) u110 110) u128 128),Z1510,Z1510⟩,(R u57 Z3014 57),(R Z4779 u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z6030 u71 71),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3481,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z6510,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2634,Z3858,(R Z5294 u112 112)⟩,⟨⟨Z1235,(R Z7075 u80 80),Z1235,Z1235⟩,(R u53 Z2809 53),(R Z4309 u127 127),(R (R Z5462 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5813 u107 107) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R Z3101 u128 128),(R (R (R Z4799 u78 78) u91 91) u93 93)⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z6130,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,(R u106 Z2176 106),Z3574,(R Z5100 u91 91)⟩,⟨⟨(R u117 Z1062 117),Z6654,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2684,Z3882,(R Z5325 u91 91)⟩,⟨⟨Z1316,(R (R Z7223 u75 75) u110 110),Z1316,Z1316⟩,Z2895,(R (R Z4420 u93 93) u127 127),(R Z5497 u91 91)⟩⟩,⟨⟨⟨(R (R Z275 u69 69) u78 78),(R (R Z5851 u112 112) u127 127),(R (R Z275 u69 69) u78 78),(R (R Z275 u69 69) u78 78)⟩,(R u102 Z1744 102),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R Z4824 u78 78) u93 93)⟩,⟨⟨Z891,(R Z6306 u80 80),Z891,Z891⟩,Z2261,Z3691,Z5180⟩,⟨⟨Z1126,(R Z6783 u80 80),Z1126,Z1126⟩,(R u53 Z2721 53),(R (R Z3995 u78 78) u93 93),(R Z5385 u107 107)⟩,⟨⟨Z1349,(R Z7446 u80 80),Z1349,Z1349⟩,(R u121 Z2930 121),Z4676,(R (R (R Z5558 u93 93) u107 107) u127 127)⟩⟩,⟨⟨⟨Z440,Z5869,Z440,Z440⟩,(R u4 Z1837 4),Z3359,(R (R Z4887 u78 78) u112 112)⟩,⟨⟨(R Z967 u91 91),(R Z6414 u95 95),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3786,(R Z5220 u91 91)⟩,⟨⟨Z1182,(R (R (R Z6937 u71 71) u80 80) u95 95),Z1182,Z1182⟩,(R u53 Z2757 53),(R Z4136 u93 93),(R Z5411 u127 127)⟩,⟨⟨Z1435,(R (R Z7530 u64 64) u128 128),Z1435,Z1435⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4754 u78 78) u93 93),(R (R Z5583 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5751 u103 103) u127 127),Z88,Z88⟩,⟨Z1520,Z7748,Z1520,Z1520⟩,Z3052,(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z665,(R Z6054 u71 71),Z665,Z665⟩,Z2030,Z3505,(R Z5072 u127 127)⟩,⟨⟨(R u68 Z1012 68),Z6546,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2661,Z3862,Z5301⟩,⟨⟨(R u121 Z1270 121),(R (R Z7117 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u53 Z2819 53),(R (R Z4344 u91 91) u112 112),(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5839 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z7836 u64 64) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4807 u78 78) u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z6166 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3585,(R Z5110 u93 93)⟩,⟨⟨Z1088,(R Z6674 u110 110),Z1088,Z1088⟩,Z2697,Z3886,(R (R Z5333 u93 93) u112 112)⟩,⟨⟨Z1322,(R (R Z7253 u75 75) u110 110),Z1322,Z1322⟩,(R Z2907 u128 128),(R Z4548 u103 103),(R (R Z5505 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z5856 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1782,(R (R Z3234 u47 47) u64 64),(R (R Z4857 u78 78) u103 103)⟩,⟨⟨Z908,Z6350,Z908,Z908⟩,(R u106 Z2282 106),Z3729,Z5185⟩,⟨⟨Z1134,(R (R (R Z6792 u64 64) u80 80) u128 128),Z1134,Z1134⟩,(R u53 Z2735 53),(R (R Z4024 u78 78) u112 112),(R (R Z5389 u107 107) u127 127)⟩,⟨⟨Z1365,(R (R Z7454 u80 80) u95 95),Z1365,Z1365⟩,(R u121 Z2938 121),(R Z4708 u127 127),(R (R Z5569 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u106 Z482 106),(R Z5954 u71 71),(R u106 Z482 106),(R u106 Z482 106)⟩,(R u68 Z1853 68),Z3376,(R Z4891 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z6434 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 (R u117 Z2538 117) 121),Z3803,(R Z5230 u93 93)⟩,⟨⟨(R Z1203 u32 32),(R Z6976 u71 71),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u117 Z2780 117),(R Z4188 u127 127),Z5415⟩,⟨⟨(R Z1444 u91 91),Z7582,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4762 u78 78),(R (R (R Z5718 u103 103) u107 107) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17159 ok17159)
