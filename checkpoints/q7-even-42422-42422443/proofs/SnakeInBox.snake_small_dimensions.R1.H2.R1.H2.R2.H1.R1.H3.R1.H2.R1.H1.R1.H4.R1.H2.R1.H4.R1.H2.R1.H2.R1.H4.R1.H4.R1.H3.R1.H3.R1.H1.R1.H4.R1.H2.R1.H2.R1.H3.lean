import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 7969714093854136991758) (lf 90117)) (node (lf 18144022421519) (lf 963882479369502796) (lf 18144022421519) (lf 18144022421519)) (node (lf 1107989974287270038) (lf 810742499248603180) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106488855) (lf 138003474382860) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1187973) (lf 3309881) (lf 8560145015501272629268) (lf 1187973)) (node (lf 125906229436579) (lf 15301640197) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 1859683) (lf 124809334964250) (lf 1859683) (lf 1859683))) (node (node (lf 7600842271574581174406) (lf 3408231) (lf 6936723457217891975200) (lf 7600842271574581174406)) (node (lf 24741897609229) (lf 98964502642716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 125356808634426) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 120958896332860) (lf 909411) (lf 909411))) (node (node (lf 14429708439) (lf 918821190502694917) (lf 990906279847919676) (lf 14429708439)) (node (lf 11216124826914795094032) (lf 7896017198347805163550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707800064226900869260) (lf 15301640276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7010483400919983849484) (lf 974931) (lf 974931)))) (node (node (node (lf 1204357) (lf 3195157) (lf 7674521155976508391444) (lf 1204357)) (node (lf 88521357615255) (lf 1035941170838618117) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576115739) (lf 94566456393772) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108003719927611542) (lf 124809334865934) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 2885902347) (lf 3227973) (lf 7231844335302459260950) (lf 2885902347)) (node (lf 15503532199) (lf 1089660) (lf 15503532199) (lf 15503532199)) (node (lf 12416589985) (lf 7600896326860307644468) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132901) (lf 124809335013408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026940559) (lf 3539313) (lf 7969840204539308245024) (lf 14026940559)) (node (lf 97318390243469) (lf 981897974504865820) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 117661435084876) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1022435875957178438) (lf 1859755) (lf 1859755))) (node (node (lf 14563877015) (lf 10604290078) (lf 14563877015) (lf 14563877015)) (node (lf 1482931) (lf 112160789856286) (lf 1482931) (lf 1482931)) (node (lf 113813078204559) (lf 1035945570361720918) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056419) (lf 7969822179145682452492) (lf 2056419) (lf 2056419)))) (node (node (node (lf 172037) (lf 3178785) (lf 6936696429023057936404) (lf 172037)) (node (lf 1318945) (lf 1089620) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 11543756844) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 138003474448404) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 24740957921293) (lf 3457359) (lf 6936696432321592819738) (lf 24740957921293)) (node (lf 7046897705) (lf 963857187447488540) (lf 7046897705) (lf 7046897705)) (node (lf 55530505183301) (lf 963869284760207412) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 846767996055027750) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3359103) (lf 990910676015448096) (lf 14161191059)) (node (lf 26941189316623) (lf 14362001436) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 1035941170838667342) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 7969633027961332547596) (lf 15906676941) (lf 15906676941))) (node (node (lf 85232590957989897477251082) (lf 11543085061) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337364) (lf 8043744273325080887326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448525) (lf 119855224160346) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 5682263785514463297550) (lf 2023543) (lf 2023543)))) (node (node (node (lf 204807) (lf 3375405) (lf 990888684977258516) (lf 204807)) (node (lf 11208532131) (lf 117656804884566) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8486421103894734667822) (lf 1564735) (lf 1564735)) (node (lf 5839118367) (lf 1130491477735243802) (lf 5839118367) (lf 5839118367))) (node (node (lf 43432789811215) (lf 3359067) (lf 990895282449776666) (lf 43432789811215)) (node (lf 3020251147) (lf 11543085084) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 112162668904506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 1044959919931719728) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 810731505810817156) (lf 113258757996572) (lf 7010609521500759752752) (lf 810731505810817156)) (node (lf 105015105872015) (lf 1032220) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 125358150811726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 7010438364923710062604) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 12080021509) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424645268) (lf 86869875228702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 1022398488668962828) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065690684) (lf 7305586271203111387150) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 7305658328797149446158) (lf 90119)) (node (lf 2214846479) (lf 13690830853) (lf 2214846479) (lf 2214846479)) (node (lf 1515577) (lf 8043618180232095678508) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1022401787338113038) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1253521) (lf 3440955) (lf 5903651740395191353366) (lf 1253521)) (node (lf 6641602578041397330052) (lf 126451354222597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819308721) (lf 981880384600621102) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 1022407286104293408) (lf 811043) (lf 811043))) (node (node (lf 2214731791) (lf 3260777) (lf 7674638256163890004000) (lf 2214731791)) (node (lf 33538124849165) (lf 981886979388424220) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 102262903799866) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 1044959920737026108) (lf 614443) (lf 614443))) (node (node (lf 2214797335) (lf 927828393717252126) (lf 7969930296323065118788) (lf 2214797335)) (node (lf 11879702697) (lf 98966650126366) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 917588) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 8560009903114404757516) (lf 811059) (lf 811059)))) (node (node (node (lf 1204359) (lf 3326229) (lf 5903651739295679725588) (lf 1204359)) (node (lf 105014166282391) (lf 13825515598) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178115550791936065562) (lf 963864886579478572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 1022407285298987028) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 11476770955) (lf 3162439) (lf 990879889018322966) (lf 11476770955)) (node (lf 15503581351) (lf 1089662) (lf 15503581351) (lf 15503581351)) (node (lf 855787295642878112) (lf 837768494254080052) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134705543946405) (lf 1022413883442593828) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879587985) (lf 3539315) (lf 7674701306558673305632) (lf 11879587985)) (node (lf 103915460010125) (lf 113258154016796) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 981896877275037772) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 124809335406672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416458905) (lf 86870479306782) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 7896134291938117009438) (lf 1532083) (lf 1532083)) (node (lf 8781587041621250719886) (lf 14362312790) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 7674692288364302270476) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1220741) (lf 3326241) (lf 990879888884105236) (lf 1220741)) (node (lf 1297054836638056472) (lf 981902375437156438) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 33539064438813) (lf 7896017207143898185774) (lf 33539064438813) (lf 33539064438813)) (node (lf 1126020867820175514) (lf 1022407285433204758) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 81000833945388945089052676) (lf 3260753) (lf 7969714100451206758426) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 86868935032860) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 981883683135504436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 1022431475763118118) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3473791) (lf 7674638258362913259556) (lf 12013756563)) (node (lf 91277957943850287122169894) (lf 119854284357660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198019) (lf 113258154065998) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 120407194820747) (lf 963865986829303854) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916265447589) (lf 963857189998084126) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 15301836900) (lf 14027432137) (lf 14027432137)) (node (lf 16577781975) (lf 6936642382528994508814) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598021) (lf 3359023) (lf 7969822183543728963604) (lf 598021)) (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 7896134300734210031662) (lf 69823216607263) (lf 69823216607263)) (node (lf 1576309353374924830) (lf 1130500273828397082) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 81605370723245044590043142) (lf 3162463) (lf 990899680496353306) (lf 81605370723245044590043142)) (node (lf 11745468587) (lf 95665028186140) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 113262180548666) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608659657) (lf 1022435875017654328) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10256524826167014998022) (lf 119855827861532) (lf 7969840213335401267248) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 7600833264370896437278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 13825343566) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 5903651734897633214476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537319477269) (lf 98964973010996) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819308695) (lf 6641611587432091074604) (lf 12819308695) (lf 12819308695)) (node (lf 981902380672499858) (lf 1022407284762116108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735103) (lf 8559964868217642598414) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 7010609502809062080526) (lf 155659)) (node (lf 2080595991) (lf 112158642372613) (lf 2080595991) (lf 2080595991)) (node (lf 1405154423310975000) (lf 918828889500385324) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415255) (lf 1022407284896333838) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1646745) (lf 3162431) (lf 7674539171474529533974) (lf 1646745)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 1026916381008625710) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 846764697520144416) (lf 1859747) (lf 1859747))) (node (node (lf 3288473613) (lf 3506539) (lf 7010591498306157215776) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 102263037575196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 102263038115898) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 138003474792510) (lf 2056429) (lf 2056429))) (node (node (lf 3825410069) (lf 963857190736281630) (lf 990906280519008326) (lf 3825410069)) (node (lf 797232803100295312) (lf 8412553054010376405022) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5302214727) (lf 8456732756) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 6936723446222775697420) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335435) (lf 3277079) (lf 7010456383720266088468) (lf 1335435)) (node (lf 105014032031887) (lf 113258758389838) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399583387) (lf 981879285088993324) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 1022418280415428628) (lf 14564384969) (lf 14564384969))) (node (node (lf 13624270987) (lf 3293511) (lf 7010609507207108591638) (lf 13624270987)) (node (lf 3288670247) (lf 8926511228) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 8486430114392524308532) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 1022424878559035428) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3219847) (lf 7674728328156437577760) (lf 1204243)) (node (lf 6936768500368374268044) (lf 7516880924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996995) (lf 126457528238156) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 127558584336488) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269787) (lf 810742499852582956) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 927828392979054622) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 1026940569324912730) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 7231979437793722482700) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 188423) (lf 3309861) (lf 990882087907393556) (lf 188423)) (node (lf 10805829785) (lf 1035945571099918422) (lf 10805829785) (lf 10805829785)) (node (lf 68723570810925) (lf 7600896323561772761134) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832845004) (lf 1022424877619511318) (lf 14832845004) (lf 14832845004))) (node (node (lf 112711552835723) (lf 3490133) (lf 6789149501329412243482) (lf 112711552835723)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 1035926878664048692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 846773493613166640) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 86863432089607) (lf 990895283120865316) (lf 46731190542357)) (node (lf 105015240155307) (lf 15301640220) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698504331) (lf 963883577471844430) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 7231790286609372577804) (lf 7584210991) (lf 7584210991))) (node (node (lf 837756402512576650) (lf 11677319175) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 134702591025301) (lf 981871588507598878) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 15436054630) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 990873291411587086) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335897) (lf 3309873) (lf 7674692292762348781588) (lf 335897)) (node (lf 55528894308389) (lf 119854284357639) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 927837189206294574) (lf 12819325103) (lf 12819325103)) (node (lf 1810641) (lf 1130506870898262042) (lf 1810641) (lf 1810641))) (node (node (lf 113811198713999) (lf 3514795) (lf 1044956070164627482) (lf 113811198713999)) (node (lf 11745452195) (lf 837768490630152220) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 12482936890) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 1130507972691607612) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10256777031044682629126) (lf 229383) (lf 990906279042613296) (lf 10256777031044682629126)) (node (lf 8781505959233624260750) (lf 774706005648179230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 113258154393678) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992432) (lf 7010456379322219577356) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478020867438799962124) (lf 1035930177802911802) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819259543) (lf 95669054717996) (lf 12819259543) (lf 12819259543)) (node (lf 64327403610133) (lf 846753702403866636) (lf 64327403610133) (lf 64327403610133)) (node (lf 3227907) (lf 6051252710184853962766) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3260687) (lf 990906276760911886) (lf 548883)) (node (lf 34636696838159) (lf 963883579015348302) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515673) (lf 7896134299634698403884) (lf 1515673) (lf 1515673)) (node (lf 972895731106496662) (lf 1022420479036063758) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1006739467) (lf 3350935) (lf 6493974572352735019030) (lf 1006739467)) (node (lf 10847144907794660253702) (lf 1089648) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1548473) (lf 95665968250926) (lf 1548473) (lf 1548473)) (node (lf 107598678076773038304280644) (lf 1022424878290599968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436219409) (lf 3441009) (lf 8560118000500578123808) (lf 5436219409)) (node (lf 103915460059301) (lf 13690830876) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 13690896460) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1022435875822960708) (lf 2056431) (lf 2056431))) (node (node (lf 5973155865) (lf 1035914782559158277) (lf 5973155865) (lf 5973155865)) (node (lf 3557187603) (lf 837756400565698590) (lf 3557187603) (lf 3557187603)) (node (lf 114912858300559) (lf 981902374967394390) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 7674638245168773726220) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597603) (lf 3277083) (lf 8559982885914686996500) (lf 1597603)) (node (lf 855771900802187414) (lf 125353251864660) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9224227824150620029082) (lf 1035922480751755308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107586635) (lf 1022425976996937748) (lf 6107586635) (lf 6107586635))) (node (node (lf 1155085) (lf 3440973) (lf 990910675344359446) (lf 1155085)) (node (lf 3825541157) (lf 837756396002066460) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 98964502904884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 124809335046180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3441021) (lf 990900780410650656) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 981902372551442460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 13691224140) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 6789041407241773760524) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738740763) (lf 94566926155820) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 86868935475230) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 14630649946) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 8560145011103226118156) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1237127) (lf 3227943) (lf 6789194534027151147028) (lf 1237127)) (node (lf 1319057) (lf 14362386518) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 837765195719196718) (lf 12685107373) (lf 12685107373)) (node (lf 8523571279) (lf 124809334931478) (lf 8523571279) (lf 8523571279))) (node (node (lf 7527046280383705464964) (lf 3227993) (lf 990893083426488346) (lf 7527046280383705464964)) (node (lf 1400875) (lf 94563637493788) (lf 1400875) (lf 1400875)) (node (lf 1026932878649892996) (lf 12080611380) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498665) (lf 882802290632196144) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840614172431630340) (lf 98959536390151) (lf 8560118003799113007142) (lf 83418980840614172431630340)) (node (lf 131403519221927) (lf 917532) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 981897975981359182) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 8559955859918876213260) (lf 8523735119) (lf 8523735119))) (node (node (lf 981886983751221386) (lf 963869285229969460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9002857885867424759972) (lf 1026907584915603486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 1032316) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 6789077437138304417806) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3178809) (lf 7231979442191768993812) (lf 1187975)) (node (lf 88255274414891845003001860) (lf 119855693922394) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 95665833803822) (lf 12819226783) (lf 12819226783)) (node (lf 14564335777) (lf 1022425977399590938) (lf 14564335777) (lf 14564335777))) (node (node (lf 113811198828687) (lf 3457381) (lf 7010501426313609642016) (lf 113811198828687)) (node (lf 12550758539) (lf 1035926877187244060) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 8412697184591615311930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 936852083230507068) (lf 909421) (lf 909421))) (node (node (lf 14429659287) (lf 774706006386376734) (lf 7969849227131725791292) (lf 14429659287)) (node (lf 62125695672361) (lf 783713204902936606) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886822541) (lf 117656066375764) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 8559982881516640485388) (lf 958563) (lf 958563))) (node (node (lf 18144022454295) (lf 102263507894330) (lf 18144022454295) (lf 18144022454295)) (node (lf 16577454231) (lf 7600869300864496861228) (lf 16577454231) (lf 16577454231)) (node (lf 12544308436063486509076) (lf 1022425976460066828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3514795) (lf 6936696425724523053070) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 990879888481452046) (lf 155653)) (node (lf 34636831121431) (lf 981896877879017548) (lf 34636831121431) (lf 34636831121431)) (node (lf 1107986675349635222) (lf 810742499382820908) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5839151175) (lf 1044959917515800588) (lf 5839151175) (lf 5839151175))) (node (node (lf 1253509) (lf 3326265) (lf 7674737328758622568468) (lf 1253509)) (node (lf 99517413531813) (lf 125353252061284) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341489) (lf 963865986091106350) (lf 12819341489) (lf 12819341489)) (node (lf 827491) (lf 138003474497562) (lf 827491) (lf 827491))) (node (node (lf 7600842271574514024582) (lf 3424615) (lf 6789194540624220913696) (lf 7600842271574514024582)) (node (lf 33538393350181) (lf 918836583665713180) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 1026922978078392378) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 124809335242812) (lf 909387) (lf 909387))) (node (node (lf 7895918115861830975622) (lf 918821194328277022) (lf 1044956072446328892) (lf 7895918115861830975622)) (node (lf 11216124826914660876304) (lf 8412526032412612132894) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8707854109071898132620) (lf 125352782102612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899)))) (node (node (node (lf 1335429) (lf 3227925) (lf 7969669061156398088212) (lf 1335429)) (node (lf 88521357615247) (lf 1035941172919189582) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 8043744281021662281772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1044959917650018318) (lf 1777753) (lf 1777753))) (node (node (lf 5033385995) (lf 3260741) (lf 7305631311597431685142) (lf 5033385995)) (node (lf 11745419427) (lf 1015815) (lf 11745419427) (lf 11745419427)) (node (lf 1515697) (lf 837768492375031860) (lf 1515697) (lf 1515697)) (node (lf 134705812644037) (lf 138003474546720) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805715085) (lf 3359091) (lf 990895282852429856) (lf 10805715085)) (node (lf 130304007577765) (lf 113257214492700) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 963882478765523020) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 124809335324742) (lf 2056395) (lf 2056395))) (node (node (lf 10805780629) (lf 10603446279) (lf 10805780629) (lf 10805780629)) (node (lf 12550840499) (lf 918821193724297246) (lf 12550840499) (lf 12550840499)) (node (lf 131405532684431) (lf 14362214486) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 990893082486964236) (lf 2056403) (lf 2056403)))) (node (node (node (lf 303109) (lf 3211553) (lf 7010483405318030360596) (lf 303109)) (node (lf 18144022470673) (lf 1106004) (lf 18144022470673) (lf 18144022470673)) (node (lf 33539064504365) (lf 94566456721452) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733373595) (lf 1044959918052671508) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 42333143965709) (lf 3178833) (lf 7010483408616565243930) (lf 42333143965709)) (node (lf 11342766245) (lf 981871586225405980) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 8412697181293080428596) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1022420480646676518) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3383707) (lf 1044956070567280672) (lf 10403111059)) (node (lf 34637904994319) (lf 117656066375708) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 113257214541902) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 990869992742436876) (lf 15906676909) (lf 15906676909))) (node (node (lf 102815008776339) (lf 11543814188) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025196665124454420) (lf 8412679154799943008286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858316945) (lf 126459138850916) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 5903624714399380570126) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 139269) (lf 3457325) (lf 6936804515414115024916) (lf 139269)) (node (lf 12013838499) (lf 117656200593413) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 112161863598126) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523538463) (lf 1022407285701640218) (lf 8523538463) (lf 8523538463))) (node (node (lf 43433863553039) (lf 3473755) (lf 7231979445490303877146) (lf 43433863553039)) (node (lf 3959808043) (lf 94566321848348) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 918836587021303866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 846777891659677752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 98966046916740) (lf 8926167068) (lf 7231970450385677025328) (lf 98966046916740)) (node (lf 131403384938639) (lf 8456732700) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531386380) (lf 1035941171509903438) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 7674521151578461880332) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 12080685108) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416606375) (lf 10604216350) (lf 12416606375) (lf 12416606375)) (node (lf 14430134419) (lf 1022399588180606988) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 7674521152677973508110) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 6936768483318561112078) (lf 155655)) (node (lf 4228128799) (lf 13691297868) (lf 4228128799) (lf 4228128799)) (node (lf 1405154423310975000) (lf 102266124582956) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311441748119) (lf 1130488178395004942) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1384593) (lf 3473723) (lf 6493947550754970746902) (lf 1384593)) (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819308705) (lf 981880384734838830) (lf 12819308705) (lf 12819308705)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195))) (node (node (lf 3288473615) (lf 3342697) (lf 990888685782564896) (lf 3288473615)) (node (lf 59926403915789) (lf 102262098051100) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 102263038017594) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 1022424880303865918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410071) (lf 86867055984647) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 11879702673) (lf 810734802667208734) (lf 11879702673) (lf 11879702673)) (node (lf 5436465223) (lf 8456634452) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 6936714439023520940044) (lf 679987) (lf 679987)))) (node (node (node (lf 1335431) (lf 3162391) (lf 6493947549655459119124) (lf 1335431)) (node (lf 105014166282383) (lf 13825064967) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 963864886713696300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 1022408384810631188) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624254603) (lf 3211591) (lf 8560009908611962896406) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 1032199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 102266661453876) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022418281489170468) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14027071633) (lf 3252619) (lf 7969849211738563002400) (lf 14027071633)) (node (lf 130304812884133) (lf 117653516222492) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 981896877409255500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1044959922079203408) (lf 1941613) (lf 1941613))) (node (node (lf 14563942553) (lf 86870345105438) (lf 14563942553) (lf 14563942553)) (node (lf 1466531) (lf 8412643126002923978782) (lf 1466531) (lf 1466531)) (node (lf 1071971074416656526) (lf 14362329174) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 7969840193544191967244) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1351813) (lf 3178789) (lf 8560009907512451268628) (lf 1351813)) (node (lf 1297054836638056464) (lf 981902375571374166) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 68723570860077) (lf 8486313017503677579310) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224362949183415074970) (lf 1022408384944848918) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 81000834017446539126980612) (lf 3293521) (lf 990879889286758426) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 10603446300) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943860034904068) (lf 125356405981236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 124809335062566) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 3539327) (lf 8560081973902582349860) (lf 14161240211)) (node (lf 91277957943850287122169870) (lf 14630469660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 6789068428839538032652) (lf 7584211047) (lf 7584211047))) (node (node (lf 120409073901723) (lf 1035923578652311557) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 963857190132301854) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 15301853284) (lf 14027432081) (lf 14027432081)) (node (lf 2023655) (lf 7010429358823966933006) (lf 2023655) (lf 2023655)))) (node (node (node (lf 204817) (lf 3457327) (lf 990893083023835156) (lf 204817)) (node (lf 29140078338083) (lf 1035947767908483077) (lf 29140078338083) (lf 29140078338083)) (node (lf 1432179320012783646) (lf 8043708253324154880046) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832836817) (lf 1022418280818081818) (lf 14832836817) (lf 14832836817))) (node (node (lf 96216999387275) (lf 3277151) (lf 990900780007997466) (lf 96216999387275)) (node (lf 11611234467) (lf 11677319196) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 927843786141843514) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 124809335210040) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 84023517438318590189256710) (lf 126450682527749) (lf 990895283926171696) (lf 84023517438318590189256710)) (node (lf 8781442908838841073806) (lf 7895981169550786134046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 113258154295374) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722499121) (lf 6493947545257412608012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537319477261) (lf 927843786745823290) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416508055) (lf 7600842279266732589100) (lf 12416508055) (lf 12416508055)) (node (lf 48933972369429) (lf 1022408384273760268) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529086) (lf 5903651735997144842254) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3162383) (lf 7674701296663068655630) (lf 286731)) (node (lf 34636696870927) (lf 112159112544332) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515701) (lf 112161729380396) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1022413881966198798) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1646761) (lf 3211583) (lf 990876590483390486) (lf 1646761)) (node (lf 10846892702916925472774) (lf 126452159528965) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1564833) (lf 1035923579323858990) (lf 1564833) (lf 1564833)) (node (lf 1876069) (lf 1022420480244023328) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3539307) (lf 7674674284960909033504) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 927853678659469340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 7896134317226884448332) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1044959920871243838) (lf 1941707) (lf 1941707))) (node (node (lf 5972893717) (lf 981871589245796382) (lf 990910678565584966) (lf 5972893717)) (node (lf 1466419) (lf 837756399626174494) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 981902374027870294) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 7010510422517748121612) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597579) (lf 3293463) (lf 7674539170375017906196) (lf 1597579)) (node (lf 105014031999119) (lf 117656670355540) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 981879285223211052) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 846758100450377748) (lf 14564384921) (lf 14564384921))) (node (node (lf 11476885643) (lf 3342663) (lf 990895282181341206) (lf 11476885643)) (node (lf 3825541159) (lf 9060728956) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 113261777895476) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1022425978070679588) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3375485) (lf 990899680899006496) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 688156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 1035940072937799756) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 5534662810227242549260) (lf 7584194605) (lf 7584194605))) (node (node (lf 32437673631771) (lf 810742494416699399) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 927828393113272350) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 125358956118106) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 7674701295563557027852) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 319495) (lf 3326245) (lf 6789149498030877360148) (lf 319495)) (node (lf 10805829777) (lf 117656670568534) (lf 10805829777) (lf 10805829777)) (node (lf 68723570810909) (lf 837765193840148526) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107619407) (lf 1022425977131155478) (lf 6107619407) (lf 6107619407))) (node (node (lf 112711552868493) (lf 3424599) (lf 990883187821690906) (lf 112711552868493)) (node (lf 15637815465) (lf 837764092583575580) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 12080513076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1022420481317765168) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 86870478536732) (lf 6789194543922755797030) (lf 46732801187861)) (node (lf 97318524510351) (lf 125352782102556) (lf 97318524510351) (lf 97318524510351)) (node (lf 8043708269824413548682) (lf 117661569302606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 7674512144379207122956) (lf 8523735143) (lf 8523735143))) (node (node (lf 981871590588432522) (lf 918833288956182580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103915996881045) (lf 8486529181489698734110) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 15436071014) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 5682272792713718054926) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598041) (lf 3162419) (lf 7969840197942238478356) (lf 598041)) (node (lf 55528894341157) (lf 14630469637) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 963865983540953134) (lf 12819325087) (lf 12819325087)) (node (lf 14832771233) (lf 1022421579353014298) (lf 14832771233) (lf 14832771233))) (node (node (lf 96217938911371) (lf 3375461) (lf 6493992592248802672672) (lf 96217938911371)) (node (lf 12550791339) (lf 927840484519739420) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 102263037788218) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 882808887701962812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893331) (lf 8926494748) (lf 990895284463042616) (lf 10268893331)) (node (lf 1450033) (lf 774706005782396958) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 1035945568885194836) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225344864161882050265136) (lf 7674539165976971395084) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10478020865789331144716) (lf 1035930177937129530) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12013854871) (lf 783720901484331052) (lf 12013854871) (lf 12013854871)) (node (lf 12544308436063486623812) (lf 1022420478901846028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 6125039686479826386958) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548899) (lf 3293455) (lf 5903633724897170210836) (lf 548899)) (node (lf 2080563215) (lf 981897977390645326) (lf 2080563215) (lf 2080563215)) (node (lf 1531963) (lf 8043708252224643252268) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068054) (lf 1022424877082640398) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1812045835) (lf 3547567) (lf 6789122477532624715798) (lf 1812045835)) (node (lf 10847144907794593103878) (lf 1106032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685025441) (lf 11677958190) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280612) (lf 1022425977802244128) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9731956877) (lf 3457393) (lf 7010609512704666730528) (lf 9731956877)) (node (lf 95119232770189) (lf 112158508154908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 112158642438220) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 124809335308356) (lf 1958091) (lf 1958091))) (node (node (lf 10268893333) (lf 1035914782559158279) (lf 10268893333) (lf 10268893333)) (node (lf 3959840803) (lf 7600977379558972555294) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 8486529212276024311894) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 990888684440387596) (lf 2023651) (lf 2023651)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 6051252713483388846100) (lf 7158066364012550996100)) (node (lf 855771900802187406) (lf 126450682986501) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224227824150619963546) (lf 11543642156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107521051) (lf 1022431474555158548) (lf 6107521051) (lf 6107521051))) (node (node (lf 15944059559947) (lf 3457357) (lf 6051252716781923729434) (lf 15944059559947)) (node (lf 7046766629) (lf 918821190502694940) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 8486466143189543338036) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3473789) (lf 7969930276531855818784) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 1026938369496236060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214667) (lf 13691240524) (lf 5302214667) (lf 5302214667)) (node (lf 8389501005) (lf 6936615359831718608908) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738707979) (lf 963864887183458348) (lf 50031738707979) (lf 50031738707979)) (node (lf 33538930286613) (lf 10603888670) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 119855224062042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852433461) (lf 990906276626694156) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1368199) (lf 3260711) (lf 6936768486617095995412) (lf 1368199)) (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 102266258800686) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107553823) (lf 138003474464790) (lf 6107553823) (lf 6107553823))) (node (node (lf 918828891447050372) (lf 3277145) (lf 7010609509406131847194) (lf 918828891447050372)) (node (lf 3154485291) (lf 981879282806915100) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 12080627764) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1022424879364341808) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516071190675) (lf 98965106622492) (lf 6936804530807277813808) (lf 99516071190675)) (node (lf 105015240155279) (lf 8322416668) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 119860592590926) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 5682272791614206427148) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236565) (lf 981883683739484212) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002857885867424759956) (lf 126454441230366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 138001326563388) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 6936651389728249266190) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1253511) (lf 3211577) (lf 7674701299961603538964) (lf 1253511)) (node (lf 88255274414894044227608580) (lf 119855693938778) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 95665968021550) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 1022431474957811738) (lf 1777825) (lf 1777825))) (node (node (lf 6420178585566483398790) (lf 3506533) (lf 7674584212968361459744) (lf 6420178585566483398790)) (node (lf 6862972516324592599178) (lf 98963563118620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 119859250413626) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022431477239513148) (lf 893027) (lf 893027))) (node (node (lf 10671546515) (lf 783713205641134110) (lf 990896384243122236) (lf 10671546515)) (node (lf 62125695672337) (lf 783713205037154334) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960629901) (lf 117656200593492) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547))) (node (node (lf 18144022454287) (lf 927853682350473292) (lf 18144022454287) (lf 18144022454287)) (node (lf 16577257623) (lf 7896017206044386557996) (lf 16577257623) (lf 16577257623)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7010483402019495477262) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 8560009904213916385294) (lf 286725)) (node (lf 2214846487) (lf 1035940071326973957) (lf 2214846487) (lf 2214846487)) (node (lf 1107989974287171734) (lf 7600896322462261133356) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5839052823) (lf 1022398488803180558) (lf 5839052823) (lf 5839052823))) (node (node (lf 1384581) (lf 3359035) (lf 990906277163565076) (lf 1384581)) (node (lf 125905692598437) (lf 125353252077668) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341473) (lf 963865986225324078) (lf 12819341473) (lf 12819341473)) (node (lf 843875) (lf 1044959918455324698) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3457383) (lf 6936768493214165762080) (lf 1187857)) (node (lf 26941055082509) (lf 927843783054671900) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 126456320278586) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 138003474776124) (lf 909355) (lf 909355))) (node (node (lf 1253401) (lf 927828389891653637) (lf 7674737355146901635140) (lf 1253401)) (node (lf 97318524526761) (lf 8486313008707584557086) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854107422429315212) (lf 15435874388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 7969714092754625363980) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1597573) (lf 3277077) (lf 990874391325884436) (lf 1597573)) (node (lf 105014166282395) (lf 113258624057422) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 8486466138791496826924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1022401787740766228) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9597722763) (lf 3293509) (lf 7674566193072293806102) (lf 9597722763)) (node (lf 127005338427555) (lf 1106044) (lf 127005338427555) (lf 127005338427555)) (node (lf 1515681) (lf 7896044232040197341236) (lf 1515681) (lf 1515681)) (node (lf 134705812644005) (lf 1044959918857977888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456909) (lf 3424627) (lf 8560136014899087638560) (lf 11879456909)) (node (lf 103915728511117) (lf 13825064988) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 963882478899740748) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 1044959921408114758) (lf 2056363) (lf 2056363))) (node (node (lf 12416393365) (lf 10604306462) (lf 12416393365) (lf 12416393365)) (node (lf 12148170915) (lf 918821193858514974) (lf 12148170915) (lf 12148170915)) (node (lf 1071971074416656582) (lf 117656066588758) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 7010609501709550452748) (lf 2056371) (lf 2056371)))) (node (node (node (lf 565253) (lf 3244321) (lf 7674566191972782178324) (lf 565253)) (node (lf 10625473221738958618640) (lf 8456404997) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064504349) (lf 6862999539014284247086) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241098) (lf 1022401787874983958) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 42334217805837) (lf 3211601) (lf 7231844337501482516506) (lf 42334217805837)) (node (lf 11879653543) (lf 1026907583170199580) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 981883682330198068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1022424878693253158) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013723795) (lf 3408255) (lf 6789194542823244169252) (lf 12013723795)) (node (lf 34637770743847) (lf 117656200593436) (lf 34637770743847) (lf 34637770743847)) (node (lf 14698520779) (lf 13825114190) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407194820755) (lf 94566926483500) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 963857189192777758) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 1035953267077333092) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 6124985643284297842702) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204805) (lf 3506477) (lf 7010591491709087449108) (lf 204805)) (node (lf 11476983971) (lf 117656670683222) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 918829989951537198) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523472927) (lf 1022408385213284378) (lf 8523472927) (lf 8523472927))) (node (node (lf 81604190059559036492267526) (lf 3490139) (lf 7674701303260138422298) (lf 81604190059559036492267526)) (node (lf 3959775267) (lf 94566456066076) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821735768226848774) (lf 7896134307331279798330) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 1022420481854636088) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 98966248267908) (lf 117656670355484) (lf 7305757426680649449520) (lf 98966248267908)) (node (lf 131404458745999) (lf 6641602572536254922782) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124496039062568972) (lf 126457662455886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407076245678) (lf 990874390789013516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 33537051025421) (lf 12080701492) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416606359) (lf 10604232734) (lf 12416606359) (lf 12416606359)) (node (lf 14698569923) (lf 1022401787203895308) (lf 14698569923) (lf 14698569923)) (node (lf 1711436585663037500) (lf 7969669057857863204878) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 7010555459613533536270) (lf 286727)) (node (lf 17044242358287) (lf 13691314252) (lf 17044242358287) (lf 17044242358287)) (node (lf 1405154423310975000) (lf 837764097012875308) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415303) (lf 1022405085873045518) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1646737) (lf 3506491) (lf 6936669408524805292054) (lf 1646737)) (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564857) (lf 8486529190285791756334) (lf 1564857) (lf 1564857)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579))) (node (node (lf 5435957263) (lf 3359083) (lf 8560081971703559094304) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 12482723868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 12483264570) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1022431477373730878) (lf 1958125) (lf 1958125))) (node (node (lf 5972893719) (lf 86870478979102) (lf 8560262135479863541828) (lf 5972893719)) (node (lf 11879686313) (lf 810734802801426462) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 1015892) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597575) (lf 3211543) (lf 6789095454835348815892) (lf 1597575)) (node (lf 87421577519247) (lf 113258624155726) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 981879284283686956) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205854838808) (lf 792714904921833492) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 10403045515) (lf 3227975) (lf 6936768487716607623190) (lf 10403045515)) (node (lf 1384489) (lf 1106046) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 837768495059386420) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 846766896543399972) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027202705) (lf 3449251) (lf 990896382364074016) (lf 14027202705)) (node (lf 130303739076749) (lf 125351037141020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1026932872743518284) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 124809335472216) (lf 7584194661) (lf 7584194661))) (node (node (lf 14564139161) (lf 86869874556935) (lf 14564139161) (lf 14564139161)) (node (lf 1466515) (lf 927828392173748254) (lf 1466515) (lf 1466515)) (node (lf 1071971074416623758) (lf 117656200904790) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056518695862450) (lf 990895281510252556) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1613957) (lf 3195173) (lf 6493992585651732906004) (lf 1613957)) (node (lf 1297054836638023696) (lf 1026938371710943318) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570860061) (lf 98967723868206) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020317460381850) (lf 846759199962005526) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 81000834017453136398098436) (lf 3342673) (lf 8560009910810986151962) (lf 81000834017453136398098436)) (node (lf 12416524453) (lf 86869740339228) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 1026919679543509044) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1044959919260631078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 126452897726469) (lf 990893084097576996) (lf 7748434236364146507923)) (node (lf 91277957943849737030778894) (lf 119855089664028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197963) (lf 8412679181188222074958) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 6936642381429482881036) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073868947) (lf 11677319173) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 8412697169198452523038) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 15435956326) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023639) (lf 7674512145478718750734) (lf 2023639) (lf 2023639)))) (node (node (node (lf 335889) (lf 3244337) (lf 7010609506107596963860) (lf 335889)) (node (lf 55528894275619) (lf 1035947769988956250) (lf 55528894275619) (lf 55528894275619)) (node (lf 1432213954964701214) (lf 8412643134799017001006) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1810649) (lf 846761398985261082) (lf 1810649) (lf 1810649))) (node (node (lf 96217938927759) (lf 3318163) (lf 990906277566218266) (lf 96217938927759)) (node (lf 12550774955) (lf 95665833492508) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 927843786276061242) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 1044959920468590648) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10256777027746147745798) (lf 229381) (lf 8560136023695180660784) (lf 10256777027746147745798)) (node (lf 8781505959783715651726) (lf 8043555122140730982430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 13825441870) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 6789095450437302304780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537050976269) (lf 102263507550266) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577405095) (lf 783720898799976492) (lf 16577405095) (lf 16577405095)) (node (lf 64327403610181) (lf 1022413881831981068) (lf 64327403610181) (lf 64327403610181)) (node (lf 3162371) (lf 6936669404126758780942) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3211535) (lf 990896381156114446) (lf 548875)) (node (lf 2080595983) (lf 113258623828046) (lf 2080595983) (lf 2080595983)) (node (lf 12416622745) (lf 918828890305691692) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1022418280012775438) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454317793767374980) (lf 3244351) (lf 8559982887014198624278) (lf 7379454317793767374980)) (node (lf 88859811084653856798556166) (lf 126452293746693) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685090993) (lf 126455514972206) (lf 12685090993) (lf 12685090993)) (node (lf 57731139018789) (lf 1130506871300915232) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3285391) (lf 7969822190140798730272) (lf 3288604689)) (node (lf 97318390292645) (lf 963882476215304220) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 8043708269816829296716) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 1022425980218163268) (lf 1941675) (lf 1941675))) (node (node (lf 3825475609) (lf 1026907583170199557) (lf 1044956073117417542) (lf 3825475609)) (node (lf 3959857203) (lf 102265185058846) (lf 3959857203) (lf 3959857203)) (node (lf 100949364581849158054887438) (lf 119861129461846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007251) (lf 6936768482219049484300) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335443) (lf 3326231) (lf 7969687075554907602964) (lf 1335443)) (node (lf 7010483411371519295630) (lf 117656804573268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 102816351084699) (lf 125355869110316) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311374549144) (lf 1022420479438716948) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13624369291) (lf 3375437) (lf 990896381692985366) (lf 13624369291)) (node (lf 7046766631) (lf 783713199668314140) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 927840487606960180) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1022431475628900388) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3391869) (lf 7674737335355692335136) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 8322187292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996939) (lf 13691125836) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 5903597691702104670220) (lf 8389501029) (lf 8389501029))) (node (node (lf 50029859676187) (lf 918828890909671468) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638579237) (lf 963857187447930910) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 126458467762266) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566517) (lf 7969849200743446724620) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 581639) (lf 3162407) (lf 6936723450620822208532) (lf 581639)) (node (lf 10805829777) (lf 117656804786262) (lf 10805829777) (lf 10805829777)) (node (lf 68723570745373) (lf 7896044228741662457902) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523571287) (lf 1022431474689376278) (lf 8523571287) (lf 8523571287))) (node (node (lf 774698310208405636) (lf 3178841) (lf 6936768489915630878746) (lf 774698310208405636)) (node (lf 15637881001) (lf 918828887084204060) (lf 15637881001) (lf 15637881001)) (node (lf 1026930679425286276) (lf 98964368916532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 846773495223779376) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83417800140907063963435012) (lf 94566925828124) (lf 6936768496512700645414) (lf 83417800140907063963435012)) (node (lf 105015240155303) (lf 15435874332) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 963883578277150798) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 7969660049559096819724) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983952621714) (lf 927840488210939956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702322458773) (lf 125354929586206) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933443) (lf 1015920) (lf 5704933443) (lf 5704933443)) (node (lf 1007675) (lf 5903633721598635327502) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598057) (lf 3424565) (lf 990895282047123476) (lf 598057)) (node (lf 88253503491431971867082756) (lf 14630821978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 1035923578652622894) (lf 1564847) (lf 1564847)) (node (lf 1810593) (lf 1130507970409906202) (lf 1810593) (lf 1810593))) (node (node (lf 113810124955787) (lf 3391845) (lf 6789140497428692369440) (lf 113810124955787)) (node (lf 11745452171) (lf 98961684070428) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 117660227125306) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541313192) (lf 1022424880169648188) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118207768879251) (lf 8926511132) (lf 7231979464182001549372) (lf 118207768879251)) (node (lf 62125695688749) (lf 783713204097630238) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 117655261069396) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510795824) (lf 7969687071156861091852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478020867438799912972) (lf 12482723845) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819161239) (lf 783720901618548780) (lf 12819161239) (lf 12819161239)) (node (lf 12544308436063486623764) (lf 1022421578413490188) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326211) (lf 6493974567954688507918) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 6936651393026784149524) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 981897977524863054) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399003) (lf 113261241024556) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 1022431474152505358) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 5033271307) (lf 3178821) (lf 6936696430122569564182) (lf 5033271307)) (node (lf 11342766243) (lf 8926511216) (lf 11342766243) (lf 11342766243)) (node (lf 1548465) (lf 11677974574) (lf 1548465) (lf 1548465)) (node (lf 107598678076771388835266596) (lf 1022431475360464928) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715087) (lf 3482023) (lf 7231970441589584003104) (lf 10805715087)) (node (lf 103915460059277) (lf 112158642372636) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 8043744298613848326220) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059))) (node (node (lf 10805780631) (lf 86870479208478) (lf 10805780631) (lf 10805780631)) (node (lf 3959840787) (lf 7896125284738862252062) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 125358687682646) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 6936804511016068513804) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1089541) (lf 3490077) (lf 6493974571253223391252) (lf 1089541)) (node (lf 855771900802154638) (lf 8926396500) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224218816401005428890) (lf 94566456623148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 1022435872601735188) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 24740957888523) (lf 3490125) (lf 6493974574551758274586) (lf 24740957888523)) (node (lf 3825606697) (lf 927828389891653660) (lf 3825606697) (lf 3825606697)) (node (lf 55530505150531) (lf 117659824472116) (lf 55530505150531) (lf 55530505150531)) (node (lf 108202919607636519910162470) (lf 1022413883576811558) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 10403094675) (lf 3506557) (lf 990906277968871456) (lf 10403094675)) (node (lf 1433647) (lf 1035945568885194780) (lf 1433647) (lf 1433647)) (node (lf 6107521091) (lf 112158642765900) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 7010402336126691033100) (lf 8389500973) (lf 8389500973))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667397) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 31339638464533) (lf 86869740781598) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540187664) (lf 14630748250) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16443547829) (lf 990910674673270796) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1630343) (lf 3309863) (lf 7010555462912068419604) (lf 1630343)) (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (node (lf 12685058221) (lf 837765196524503086) (lf 12685058221) (lf 12685058221)) (node (lf 8523571231) (lf 1044959918186889238) (lf 8523571231) (lf 8523571231))) (node (node (lf 918828891648401540) (lf 3293529) (lf 7674692296060883664922) (lf 918828891648401540)) (node (lf 3020251171) (lf 1035922479140667420) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 98964503232564) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 1022431476434206768) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 810731505810817156) (lf 102263507337244) (lf 7674674293757002055728) (lf 810731505810817156)) (node (lf 131403519221903) (lf 8456634396) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386436) (lf 981897976786665550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 5903633720499123699724) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888236557) (lf 1035926877187244037) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 10604118046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586579) (lf 127558583541864) (lf 6107586579) (lf 6107586579)) (node (lf 14020088513050675347516) (lf 7010438366023221690382) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3227961) (lf 7969849205141493235732) (lf 1384583)) (node (lf 99517413499043) (lf 1035953265466703877) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 8043744282121173909550) (lf 12819325087) (lf 12819325087)) (node (lf 1712289) (lf 1130517866014703642) (lf 1712289) (lf 1712289))) (node (node (lf 7600770206283894702214) (lf 3539301) (lf 990882088712699936) (lf 7600770206283894702214)) (node (lf 1417261) (lf 12080021532) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 981886981670387770) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 972880880249536572) (lf 893003) (lf 893003))) (node (node (lf 118208171532435) (lf 810734803271188510) (lf 8560145037491505184828) (lf 118208171532435)) (node (lf 11215841098488869093392) (lf 6862999530218191224862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 14630469716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515))) (node (node (lf 34636831121435) (lf 112159112200268) (lf 34636831121435) (lf 34636831121435)) (node (lf 855785096216887446) (lf 8043591158634331406380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973401671) (lf 1022435872064864268) (lf 5973401671) (lf 5973401671)) (node (lf 3178761) (lf 7231844330904412749838) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 6936723447322287325198) (lf 548869)) (node (lf 34636831121423) (lf 1035940073407561804) (lf 34636831121423) (lf 34636831121423)) (node (lf 1107989973884518550) (lf 7896044227642150830124) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511405016791359471638) (lf 1022399588314824718) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 1646725) (lf 3391803) (lf 1044956069761974292) (lf 1646725)) (node (lf 125906229502117) (lf 125353386295396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 119858445107246) (lf 1564861) (lf 1564861)) (node (lf 811075) (lf 1130531060154433562) (lf 811075) (lf 811075))) (node (node (lf 1140973581) (lf 3211625) (lf 7010555469509138186272) (lf 1140973581)) (node (lf 33538393350157) (lf 963872580610506780) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 12483166266) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1044938474623098940) (lf 811051) (lf 811051))) (node (node (lf 1677910037) (lf 927828389891653639) (lf 8560181070686570725444) (lf 1677910037)) (node (lf 11879702701) (lf 810734801861902366) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 126452293746772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 990879888347234316) (lf 811091) (lf 811091)))) (node (node (node (lf 1138823) (lf 3293461) (lf 8559964871516177481748) (lf 1138823)) (node (lf 88521357582479) (lf 13825064965) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550600218) (lf 117659287601196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603545) (lf 1022405086275698708) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 10403029131) (lf 3342661) (lf 7969714098252183502870) (lf 10403029131)) (node (lf 15503515811) (lf 1032197) (lf 15503515811) (lf 15503515811)) (node (lf 1450145) (lf 8043618184630142189620) (lf 1450145) (lf 1450145)) (node (lf 128108474179749) (lf 1022408385884373028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 3473779) (lf 7231979448788838760480) (lf 14026940557)) (node (lf 130304007577741) (lf 113258019799068) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 119860458373196) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1022435876628267088) (lf 1663147) (lf 1663147))) (node (node (lf 14563877013) (lf 86869740339205) (lf 14563877013) (lf 14563877013)) (node (lf 12148170899) (lf 927828390294700062) (lf 12148170899) (lf 12148170899)) (node (lf 936862535504150670) (lf 117656200806486) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859795) (lf 7231970430594467725324) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155205) (lf 3277089) (lf 7969714097152671875092) (lf 1155205)) (node (lf 10625473221738958618640) (lf 8926511188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860085) (lf 7600869301964008489006) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020867820241050) (lf 1022405086409916438) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 7674566195271317061658) (lf 80999653353768227677749252)) (node (lf 12416524455) (lf 1035914782559158300) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 119858847760436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 1022425978204897318) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161207443) (lf 3441023) (lf 6936768495413189017636) (lf 14161207443)) (node (lf 34637770711055) (lf 1035947767908483100) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 113258019848270) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 5903624713299868942348) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 102815008776331) (lf 94566926499884) (lf 102815008776331) (lf 102815008776331)) (node (lf 103915996995733) (lf 117658348077086) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448465) (lf 125352782200932) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 6789068429939049660430) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335877) (lf 3522861) (lf 7674674278363839266836) (lf 335877)) (node (lf 8338730055520019054755) (lf 117656804900950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 927837186387722286) (lf 69823216705567) (lf 69823216705567)) (node (lf 1576329144852725838) (lf 1022413882771505178) (lf 1576329144852725838) (lf 1576329144852725838))) (node (node (lf 81605370651179753903570950) (lf 3539291) (lf 990896381961420826) (lf 81605370651179753903570950)) (node (lf 3959775243) (lf 963865983540641820) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768159698950) (lf 8043708259921224646714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960348811304) (lf 1022424879901212728) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1237015) (lf 117656804573212) (lf 7674692308155511570480) (lf 1237015)) (node (lf 7010555477762724118670) (lf 6862963501421172195358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124497688531337228) (lf 1035941172449427534) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856913489) (lf 8559964867118130970636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888187405) (lf 98964972994612) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308711) (lf 86869875327006) (lf 12819308711) (lf 12819308711)) (node (lf 14698569875) (lf 1022405085738827788) (lf 14698569875) (lf 14698569875)) (node (lf 8523800639) (lf 990874390923231246) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 7674638246268285353998) (lf 548871)) (node (lf 34636696870935) (lf 112159112527948) (lf 34636696870935) (lf 34636696870935)) (node (lf 171527639466008) (lf 837764097147093036) (lf 171527639466008) (lf 171527639466008)) (node (lf 119311441649815) (lf 1130491476929937422) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1384601) (lf 3522875) (lf 7010456384819777716246) (lf 1384601)) (node (lf 8412526040113556504708) (lf 15435874311) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819243169) (lf 125356003328046) (lf 12819243169) (lf 12819243169)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779))) (node (node (lf 2214731789) (lf 3457387) (lf 6936804522011184791584) (lf 2214731789)) (node (lf 90673421184014633310388236) (lf 102262903357468) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028805) (lf 12483280954) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 124809335259198) (lf 1941731) (lf 1941731))) (node (node (lf 2214797333) (lf 963857187447488519) (lf 7969930297422576746566) (lf 2214797333)) (node (lf 11879686289) (lf 7896044219945569435678) (lf 11879686289) (lf 11879686289)) (node (lf 5436465167) (lf 1032276) (lf 5436465167) (lf 5436465167)) (node (lf 2023669) (lf 990882087370522636) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204363) (lf 3227927) (lf 6936669407425293664276) (lf 1204363)) (node (lf 105014032031895) (lf 113258624172110) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648923) (lf 119858310889516) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549287205720621080) (lf 1022413882368851988) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 11476787339) (lf 3260743) (lf 7010555464011580047382) (lf 11476787339)) (node (lf 2751782949) (lf 8456732677) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 837768495193604148) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1022420480512458788) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 8560145022098342395936) (lf 7674638256168252850316)) (node (lf 130304812884109) (lf 126450682986524) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 125358016593996) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1044959922616074328) (lf 8389533805) (lf 8389533805))) (node (node (lf 7969822190145161576596) (lf 86870479323166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 113260301500446) (lf 12550824099) (lf 12550824099)) (node (lf 1071970524325265550) (lf 8486529214475047567450) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 8560136003903971360780) (lf 2007157) (lf 2007157)))) (node (node (node (lf 122887) (lf 3260709) (lf 6936714443421567451156) (lf 122887)) (node (lf 1297054836503805968) (lf 1035945570965700694) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 33538661785629) (lf 810743598760230958) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853197) (lf 1022420479572934678) (lf 14832853197) (lf 14832853197))) (node (node (lf 95117487743115) (lf 3424597) (lf 990882088310046746) (lf 95117487743115)) (node (lf 15637749925) (lf 86869874556956) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 126455917625396) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1022418282294476848) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 8926511111) (lf 8560118002699601379364) (lf 1220629)) (node (lf 97318524510375) (lf 119855223881756) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698504387) (lf 8486466157483194499150) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 7010429357724455305228) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073868939) (lf 11678031918) (lf 120409073868939) (lf 120409073868939)) (node (lf 134702591025317) (lf 119857371365406) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 126452293828710) (lf 1728595) (lf 1728595)) (node (lf 1024123) (lf 7969660050658608447502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3260721) (lf 7231970434992514236436) (lf 598033)) (node (lf 29140078370853) (lf 119855693824090) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564859) (lf 113261375242286) (lf 1564859) (lf 1564859)) (node (lf 14832836769) (lf 1022420479841370138) (lf 14832836769) (lf 14832836769))) (node (node (lf 113810124972175) (lf 3342687) (lf 990910675612794906) (lf 113810124972175)) (node (lf 11611234443) (lf 95665967710236) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 963872580610719802) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542568) (lf 855787289937690684) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10256777031044749778950) (lf 1089564) (lf 990896383437815856) (lf 10256777031044749778950)) (node (lf 8781505959783715618958) (lf 94568603549726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 13825458254) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 6936669403027247153164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10478020867438799962132) (lf 963872583764852794) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16577405079) (lf 8486285994806401679404) (lf 16577405079) (lf 16577405079)) (node (lf 48933972254741) (lf 1022418279878557708) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7010456380421731205134) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 990900779202691086) (lf 286739)) (node (lf 4228112411) (lf 963883578881130574) (lf 4228112411) (lf 4228112411)) (node (lf 1515689) (lf 918828890439909420) (lf 1515689) (lf 1515689)) (node (lf 1108004270019068102) (lf 846754801915494414) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 1138699) (lf 3277119) (lf 6125039690877872898070) (lf 1138699)) (node (lf 10847144904496058220550) (lf 126452763705446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12685090977) (lf 11677859886) (lf 12685090977) (lf 12685090977)) (node (lf 64328208785445) (lf 1130507970812559392) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5436088337) (lf 3408241) (lf 990893083829141536) (lf 5436088337)) (node (lf 97318390292621) (lf 112157702848540) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 113263388508236) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1022431477776384068) (lf 1958115) (lf 1958115))) (node (node (lf 5972959257) (lf 1026907585385365534) (lf 8560262142076933308496) (lf 5972959257)) (node (lf 3557187619) (lf 837756400431480862) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300615) (lf 981902374833176662) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 7010555458514021908492) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597587) (lf 3162395) (lf 990876590349172756) (lf 1597587)) (node (lf 720663361889681550) (lf 119855693643860) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9224227824150620029098) (lf 1035922480617537580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1022424877485293588) (lf 1794139) (lf 1794139))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 990900779739562006) (lf 7453250302387237781643)) (node (lf 3288670245) (lf 810734797835190300) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 12080283700) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1022435873675477028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422724115) (lf 3416479) (lf 7969885240535582031904) (lf 3422724115)) (node (lf 8707709976289488486540) (lf 8456405020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214723) (lf 112158642667596) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 6124958620587021942796) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738724379) (lf 927836090164428844) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 1035914782559600670) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 1035947769519194202) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564565) (lf 990896381021896716) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1171591) (lf 3211559) (lf 7010510426915794632724) (lf 1171591)) (node (lf 1319071) (lf 14362001413) (lf 1319071) (lf 1319071)) (node (lf 12685107381) (lf 8043618181331607306286) (lf 12685107381) (lf 12685107381)) (node (lf 6107619359) (lf 1022435872735952918) (lf 6107619359) (lf 6107619359))) (node (node (lf 918813498284261508) (lf 3211609) (lf 990888685379911706) (lf 918813498284261508)) (node (lf 8560118009301034123428) (lf 927836086473162780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026932878448541828) (lf 98964503134260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1130506872374657072) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 98964972404764) (lf 8560081975002093977638) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 126452159528988) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 963883578411368526) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 990873291277369356) (lf 7449927727) (lf 7449927727))) (node (node (lf 981886983952621706) (lf 98964972666932) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 6936804533563976614036) (lf 1026907584781385758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 1032304) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 6493929531958414721038) (lf 2056411) (lf 2056411)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 8560136008302017871892) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 11677630510) (lf 1564831) (lf 1564831)) (node (lf 1777873) (lf 1022424877887946778) (lf 1777873) (lf 1777873))) (node (node (lf 113811198697611) (lf 3424613) (lf 6936714450018637217824) (lf 113811198697611)) (node (lf 12550758563) (lf 1026919677798285340) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 963872583160873018) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108407095464) (lf 891816086956720188) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10671562903) (lf 9060728860) (lf 7674701321951836094524) (lf 10671562903)) (node (lf 62125695688721) (lf 95668115193886) (lf 62125695688721) (lf 62125695688721)) (node (lf 121509793800333) (lf 14362001492) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 990876589812301836) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (node (lf 16577454247) (lf 6862999537914772619308) (lf 16577454247) (lf 16577454247)) (node (lf 12544308434414017740820) (lf 1022424876948422668) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 6789122473134578204686) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 7010438369321756573716) (lf 1138821)) (node (lf 4228112399) (lf 1026933973664432206) (lf 4228112399) (lf 4228112399)) (node (lf 34638576115755) (lf 927836089694666796) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004270018969750) (lf 1022435872199081998) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 1812062219) (lf 3195205) (lf 7010483406417541988374) (lf 1812062219)) (node (lf 11745435815) (lf 1015813) (lf 11745435815) (lf 11745435815)) (node (lf 1548449) (lf 95665968349230) (lf 1548449) (lf 1548449)) (node (lf 134706081112293) (lf 1022435873407041568) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11879456911) (lf 3506545) (lf 7674692299359418548256) (lf 11879456911)) (node (lf 103915728511141) (lf 963883575726948380) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 8486466156383682871372) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787))) (node (node (lf 12416393367) (lf 10603446277) (lf 12416393367) (lf 12416393367)) (node (lf 11289668610479358230546) (lf 8486421095098641645598) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 131405666967695) (lf 126458199326806) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023603) (lf 7674674273965792755724) (lf 2023603) (lf 2023603)))) (node (node (node (lf 106501) (lf 3522845) (lf 6789122476433113088020) (lf 106501)) (node (lf 855771350710796430) (lf 688133) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227823600260169882) (lf 11543740460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 124809334915092) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 42333143932939) (lf 3539277) (lf 6789122479731647971354) (lf 42333143932939)) (node (lf 7046832169) (lf 86867055984668) (lf 7046832169) (lf 7046832169)) (node (lf 46734412161093) (lf 963869284625989684) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 1022418281623388198) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3539325) (lf 8560226086891635212320) (lf 12013707411)) (node (lf 34637904994343) (lf 117655261069340) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521035) (lf 963883575726997582) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 7674485122781442850828) (lf 7315497005) (lf 7315497005))) (node (node (lf 85232590957989897477251090) (lf 94565516541959) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 33538661720085) (lf 86869874999326) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226405969936) (lf 14630764634) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443539636) (lf 1044956069225103372) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 139271) (lf 3326247) (lf 7674638249566820237332) (lf 139271)) (node (lf 3422855203) (lf 117656670666838) (lf 3422855203) (lf 3422855203)) (node (lf 103916332548268) (lf 7600977388355065577518) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523538511) (lf 1022405086678351898) (lf 8523538511) (lf 8523538511))) (node (node (lf 1171471) (lf 3342681) (lf 7969840201240773361690) (lf 1171471)) (node (lf 3959791659) (lf 94565516541980) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 7600977394952135344186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 124809335144496) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83572884127876) (lf 112159112134684) (lf 8560118009296671146032) (lf 83572884127876)) (node (lf 96218744414351) (lf 1015836) (lf 96218744414351) (lf 96218744414351)) (node (lf 12248998395249496195084) (lf 981897976920883278) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911055) (lf 6936651388628737638412) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 1035926879268028468) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857884217955877012) (lf 86869741010974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1022395190134030348) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065756220) (lf 7231799294908138962958) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1646727) (lf 3277113) (lf 990896381558767636) (lf 1646727)) (node (lf 125905692565667) (lf 1035953267547095140) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911243935) (lf 963865985285799982) (lf 105015911243935) (lf 105015911243935)) (node (lf 120960776274080) (lf 1022435873004388378) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 7600842263877932630150) (lf 3359079) (lf 6789149504627947126816) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 98964368424988) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489704943750) (lf 981886981804605498) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1022435875286089788) (lf 892971) (lf 892971))) (node (node (lf 14429642899) (lf 837756401169678366) (lf 7969876248729490063420) (lf 14429642899)) (node (lf 91882494582086001678942224) (lf 7600869293167915466782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117504253868195217548) (lf 119855223881812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 6936696424625011425292) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 112155823800327) (lf 2214846491) (lf 2214846491)) (node (lf 1107989974287270054) (lf 8486313016404165951532) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973401623) (lf 124809334849548) (lf 5973401623) (lf 5973401623)) (node (lf 3211529) (lf 7674566188674247294990) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p34055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dda015c07d00560a32447c88f11364b7a3fdc7cf0ff54b8e17184650eb642063e79080a5c31ec439a87dd8f9e1f72431c91d10c5486e0f08e5ea35342f481e81e11ef51f7e3e787dea1a30b8c8d45053a1a2414c0ed90fea1031f744a0d21b1281230648e88c09f7342047dc81e7225d449e0248047009a3dfe83c912703ce3ec27b7c8851efe0784860488583b6079c7b747fb8ff6221295fc5ef257d4b7e4a59258a5bb3fdc1de8fc2a5b70abc76652bda57a01da96cc35306b610fa96bc077257a033247cc91d11f14b563a986b8a5a716f412688c9122a211a400c92b100201da968c8cd048e226442452cf8b7a4a8e9518076a54f01dc9538274a59b1ec439a868307ba0f6c13484410d361f74965c8f7125a24e2964c19f01290d561aa82aa91b3093446c862ca58f2354415c92f10554ab60d492aca58b091c959d2b3105d4afe95f81572587235c410c93110414b066018447181d4afe286862ea57b4ac43ff52bb908a093a907c13302d520269078808a573016402d8406a56f1ee4492c92d124a1e3295ac841102724bc40948d991b24ace4958844a53f4acc94f8d96a567195432f8d5ca56324c440452af83564ab60948094a557016402d8402a55304ac04a52a7909a1ffa951d2a310014a9646c92a39256231a543ca85150e0252950c1210129075e0d6809483ab075c01781d4a53f19646aa529d85be112c213529b8bbe12d427b5299880e0ffc0a1819f0305239e447889b11cd4a5e16f82e504e9234e49688d2a52b04b404a48898faa06dc44452939136223a948c38706d9241648e8904a51f177c65e4941928222143f5c7d10fd61e0c211528da39a24ca945c77106e60da2914c68524514a2608f80fca50f1c7c3d3864aa50b0bcc922528389ba1ae2940d07f03d244b238cc3a90e3149fe2a0857ca4fb148c04a4837925e20da93dc8471007200c03b5279908a21f6495887ca4ef2374440c8ed110149d636486f2a4e705dc04a490f921e1c2a926c7d90f560ebc1d8924d0c9924d62f2803a8fef1fdc49a52718b661dd2937c3a924611fee3fd89330fb949b62a18728a4d703e42d548e1928623828e3c7d9039e15448e392698fb20be40e7843ca4cf13d437751a78fb2469a932c14303a5498e17c81c724c311f492152278fb20ea4913525f88e6468e3ec91a2a4bb060411c4869a43621a28cfc7d9233d496e3e68181080d187e0c086198c3e1e7430c45498a9a152401d47db8fa21f6c91792598fa21f0c3a987ea8d7f1a1435f52578d1a1d7c27a87c90da132de3d98cb6a4ab1cec3f2c7b30fc9494e16482c30d5924363468691055523963fd890d0e15219645e88f110c91fe63fc88e4a4a31544926524f816a0734926c54f007546e617685478fb20ea48dc45438a8e150c01d524b806e074a924c6d50d75240e4818946a48f1a3c348803aa48b11bc921c7d9075210fa920d23d247f24ec45dc91d117548f639985b30a5e03142b1523b8ee248e649a8937122d48de3a692358fa21faa919c0f905e611fc1b651ef8d161d0c8f752318f9a0604200519f8396467a917d21b128148b63d58620920724b4481522b85b60dd41a4522989ba1afa38cc71d0e3246e2913c47d086d489639792238f9e1f6a910c5df0f9a0604310521f8cde08f290ec8e12437250c499486b923a21aa90cc40f00ee21fc401c9151005485e1d687ad028e100290ac4ad09f10d6602d86c306b20aaa1f0c04b0586098414643d787ae1e5c1f040d5808e0c9406a5213831e04d40aa824924232084907c931108507062ef8646837f070400881bea41b043c122520b828204fc3d6520980da019c04d80c6a40f0e8c21b52058f9a060a89dc3a108011bbe3e586eea26f480c89b850522754436902910305824432902c2bd057e4462901c5070a2244d2900c26105160a248ffc7bd07b547f6130828aa3f70f6c1eb87bd059e1bca8fcc05d0966150427b51f780b60ba417582aaa3eb0b141618332a3e73a6c2828e9c85f7099417d51f18a2e14642be51ef8fb20bb4394432d808e0cb42b980d8a3db016c163809482bb04f40ae51eb857a102a8f4c13d034a05728f3c2e90e8a151439451e580ba147404a51e3808e478609e83cd02b9477e8ec80d70e8a0cca8eec42d03a1476e29386f4a3b3011c06a484d92622132000c013000209d439c82788917122c250849722c1475e00a8009000201dc26f87fd115324bc45451d58b920252444c4290f1618f23f1c52701291bee37d87e312661fec442892308461c1c3c646fb8df61bfc3c68423124a24b444451c3839611cc8e151d38276058a8dac7d72369244645e870b0ff224428e8c7630b5d473e0e281c9007546862ef87d7234219342a784f8a39b250c44251cb8756105c14e83fe84a309440bb823ca393060411f51c78f5619328ccd1990c9947168ba8fa50ab645da8e1c7d905da116421d51ab8e7e46aa8e0c1810c3546fe1d183de8d571a2c35551bd8f9a1eb28ddc3a90f5946e62378436a36f1f5c2ef91b58a9619128d9c7d7234146c63da873d08a21f728d7c7d9075210da8d6c945110f24dc44351ab818a0c4a8d4c3950845469e1d482f3086d4696409892f1185468e1d48438a343152c8cfc5df0c9946763e981b9084d466e4a18940a33317942f3803a8ddf1a343b082a90da11bb637680930ddd) (ReplayFast.packedGroup 6 0x114c9b2c7b50fbd4d8e3d98d88900b2014499527ba4f60912684c801102d33563938336995332a466a84451a1132a6229844d19514d8604684d2a6bf13c401d535d836610929adc3a307b54d661958728a6af0a1c9aac7430d654d4e1ca8428a6a31d8c394534f8ba217ca9a6c2ed086d4a8e1d187ac8b774a8c2dd534b928a1fdc91153498e6a1ec49115347815e040a9a2c2ed26794d0e05491d8a53b151494e5341927a20f40f8533f89ea169299ec457240d4cee25884d0a67311c498753378f76249299ac89b118d48be91787dca667098c14448d182a6114c2fb87dd11a224f2998c7470e514cbe223932aa65b12b427b532b8fba4a34212532983664b32993c5290d954c9636886cb05921bda075c2f501d60db2991c0910bbe46cc27486310c2e1864990c14324094c7e22987dca63b1ecc96a531b898a229c03b531985e60dc298bc0ad01f54c5616a86f0a6270b5437a531190e21ffa987c2f3086d4c360568102a617482c0b043818ffe21c41c052838e6e4a0a984c28707b14c1e90e87dca60b1cf43ee48158fde2052981c16d260320ac3fa52fd815a03f297bc14303a14ba62e085410b494b661c5838901294b5e34c85f311a223ea96ac73b24454b36171844d0fba4a3421352ad8242040294ec64f0c894a6615e9218871b0e3c1c6809487071ffc4388382a52f177c322528389861a62915c2e30855484e16986f4a41f047c08045a78e36169a900c4ad09f547863f687f4a3bf00fc96b51dd8f9e4b3237dc7cf0df5470602b92fca3431a2c97448898a6622228ccd2b9253143460ed921292871f5c8cc493780964802498c04723bd24be3e39282925b01748d0492b8d0a4bda494c7cd2381249e3ec92d8910b07a444249238faa434248ec051241d246e34292d486ab016c1aa491585a24ab2489c043252d243e3ea929c92171d449154909834a478247fc0a723b9094623b82508d7b1a1435e44278faa109a34cc6830d31055602081548d731a1435c4277808609da13cc04304f109d60218274898f011426344c5808a1312264c0450991032e01f80ca818f00fc06340c9807e0322066c03f019905b6028816c82d701440b5417180a205c20b7c05102dd05a6028816882b301040ac40e5809e0392073c04f01cd03a602780e8852b014c14a429780a60a5a149c05305250a6e029829a89970114265427b808609ea14cc0530531055e020815689c3015427044e380aa138a26fc05509bd139e02a84e689cb015427246bb8d0a1aea45bc937116d23d649b88f4900b250c40248f1928623fa3f9c9150fe5228e48a88a290b7245442d484f922a213a406c9151019232648a890890df24544374819922a2062457c915119122b648a88ae8fe324ac3f848a19256228242cc92b10b120be495882e904724ac411489b925622b243bc89b10ed219e44d8866907f226c41f48d191e2234245ec8f1117920f6478883c91ef247448748ef923a246a43ac92d10e9233e49688ce91db24b447b4899913223ba453c899114d23a644c890a91bf226446f48cd91322332459c899116521c6476887090bb23b442e485191da21423f7c9310fdd227e498889e873f24bc1cf47ed925e1fb2448c92f11d121ce497889090ab24bc42a478d92521e32403c9270f192016491878c8e17244c385439f90e60e7a03bc80700ed1ffe40280768ffb1ffc03b47f58ffa01da00ec7f500391fce3f9801c8fe31fc400e47ef8fde007297fc4c30e6e1edc2b280b9067209a434e52498e961a1492444238faa108a215c7d5085510963ea842488531f5421447e18f9e1f8231ec7d30c791a6e341869a8d3b1a0c34e52f380ba4bca1a8c05706a14b9634792e4a513015c944529b80ba4a6a902c05924090d66162835881ab049406a52538d16494a90ac05d242948ce3b1923283831f5c0e052078fb2481a8fec2c323f947a602491e882bb01240ae432d824e0cb28f1c1a523c5476e16a91da8557016c15544fb80ba13ea27fc05d09fd13e602e84f889ef017427b44fd80ba13f2145c04b051519263eb86488c8f1f5c323443f8fb210fa326c7d70c9919163eb86448c971f5c32540db808e036a06bc04701ad099e348826689731a3c25c41638092058a0afc04902bd03fe02b80fe8207015c08146d18d1a1b428e9c04923a5060e02c81828203015c08040fb80ae03ea07ec05701f9036602380d881bb011c06e4161809205820b2c04902c91ab634586ac8d631a2c35846cf8d1a1b3a366c68d0d991b2e34686ca8513012c144428d80960a32147c04b051d134e02684d289a3013426844d7809a135a26ac04d09a9136602684d8886f1f6421b44398fb210e221dc7d9087510f63ec843ca3631f3c8d846af8d161aba359c68b0d654bd602b92f48057012c01552878fae4a1a486c05b12191fb63f6801ca5fb03ec05780b181621ca225ac4fb0d1e12d43d640b78f5a053405b52fb8e420be417b87ad25f317842f1803a816f1c8405b52bf8326011495f40b78e3e02dc9234553896e154c01785e8a5ef1d4c35d52f5824216641a852f38b2e12cc27c4351816203f21a7c351069e0ffa978c6631aa94bbe39c827306194bb61d4847d24b54bae02e8618a5d31a44390828d066936863e187c51b414b9e7db907f03ce44b22a6c54d01ea02da972c51b0a4212e296fc1db03ce)) (q (ReplayFast.packedGroup 6 0x4b5aa7fce990bde3a7aa7ec68b0d1e1352a7dc0810116049c09691a086ff0d041bf495b92ae256c04a54f98ada147c26952ab8f361ea495554e580925392a7bcebb1c860ef47764b318d161a345a88b590daa2d52597c1a502c92cb6345868d16622cbc36a8b2ca9eb1a2c3468afb15f21b5457b54e7a9ce2bd2a79c945110e1092a78cdff03ce38faa77d31106f953b61f08368a9d707240e29246a9d30b3414654e79d1e3a241de8e26a9cb04f40539246a6e3024404786f0a4ef1ef49b852758a3a49d2315c40f24ee18aa99ad3350b71538e3ff888123d55386386871506d9537e28384ab0bde138ca6ec62b115a236a441c6e511d2220c20754db87c2532ca6cc7430d55497e22b925ea9af0684a6ac60f29a7146c31a5275859249d2a68c4ad09a9533e2a585aaa99b184c30a87aca997098414454c9824a4762a63c3a90f961002a62c3af05ee10daa61ce6d1be207840ee8e331d22068c0b054c18d660b3c35554bf8e82133435954bd8e8a0ce2a5dc11d262d52e602c8057047d52de23994b383964934a5949358e4e0bdc49a8644a96b15143278648a967072ca58843ea49b1eac92654b18e4e0bdc17c8942a6ff1f249bf492f8d0a24baa57c19d030552b649d88ef0edd49363268551249952ae2ef8616a95313d43e48616a94f0a9c20152bb90024aeaa52d19f03961c9c21f534b8e5e4d2aa51c0a7087552860e58438a93f0a9c01d549d8882151a8ddc7d92375526e17684590a8d52663de8287292f11741ec549585560ffaa49c3a724160f7aa48d2350e0a108aa47c7c90d95523647b880691f71a642ae88bd11f5522e36983730ee152263e587aca90f0a1ca42c33306720e3c06b527f8b8249fa5f6c72f17da1f84911844d0f66314a5f6c72f17da11043f051b9874646fc1ec81a502bd2fb639787e1244611543d991b917d9520e1438743066523d647a8916a9031cbca3e8c769243219c490547f8f6a111c3ee53718e864dc29bfc7d926fd51f63d99222a85350a4268547b806a00bc0ba93d2a8f30d1c1495477877a09d2a3ac4fb09ee47e49da54738286060c11787cb07560a9c1ff5471828e05143d6546f814a046c8ec80d727f203eca36c5410ec64e22a35c8b31039226e08680c91016226c2c684dea8d31d841b4546783a24da407d5465a8a21fd2a31c1a10c1e060aa30c5ef0b0f04cc0ac457f8e1a1c6c2c0457b8b0e1c4c2bf456b8af615ac39452d1822e4b442dc545f82aa51762058881104d50f628184ab02ae50f4262545b8346057aa2cc6b70529515e08b8845118e091c2dc81f70b124fe2a2ac6b7052d514e35b829509ca22cc42f5451905621540b4829303ee0cf407d544f807e044c3fa544d8d8a183427d544b83ce055aa24c13503b6055aa23c3cd02c109c613884c8a88b1ef43595443916620d22d6c5ef095613122d3c5a70b590dfe3ff887106fd510626288a7102113f628e84fca87f1c3438d8582a7131d149c4543d914e20a2a1dc6d51b3d50e642a8292a4771cbc91d54378a122002916c7cd030248b492d54358f961d8415486cc8ad31c4c3938332880b15a42b9872887fb10143cf83fca867064c099860102d950c6035806d081950be50a8659146d50b62ce80fea8570524053842f03b150a62e084f6a84f05243d654258266055aa11c3a10f59098e131828c87ab0b3c01a920b07aa5086352828ca83f1a9c37b541d80e601bc03a827510a2209c407941b82aa00440635419827a057aa0bc3ef07ca1eb2a0ac6a709a9504e3e6861aa82315b4268540f826a07840ab540d814e035aa05c0b303a5502613c9407852e2154425540590a2209aa01c81f10aa0a5aa00c82b02d94ede0aa93b702d54ffe1d6803aa7bb4f7440b53fd8d4613529fdc85d05314fe6052811b01f91fae8cd91cd0fd54fde3d4879b08054fd63bf878927e748d48d6d1ad08454fc605493ef824e035a9f6c54b0c994fae165828ca47748ec91153e9859a0a2a93ec04d24f94f9e4018077106222cc0b6801909bd136635384d8a7cb04e40b453e38216042488453e1813e039a9efc117021a3fd29eec82f02d14f6e3e586d0a7b3144479553d784b60a5a9eaccdb0f76363a9e9d2f90c3523463da88d0a7a31f0c92c890312354f3e3d5861aa403145c90053cd85d61ca29e5c25b04e94f26190828aa78f390c1df8ebaa78b1cf43f053c38fb20ea48de53c1834e05929dfc2ed087507d606281f4a77b047408053bb8ebe0a9c36853b982aa4ede410882ca76b1d7c39453b3814e074a9d8c11b01b94ebe1d4846f08714eb622a93ab8f664c129c1c73727054ea62998564a74f054c2fb53a58552101a9d1c73b0fc14e860a18182a33b0b8c8ce539f818a07ca9cec0c52737054c0f953998112057a3dcc75f0f9213d4365427384e61ee434d5397888e248a9cad3630fbd4d3622c934ca7271ecc3ef53918dfe10a29c7c2e9066d4e36174836ca7171ef43d6538985d21ca29c3c1b908514e16252840098231cec608538389861a729c0c28707bd4dfe1d192fb240d4df634984c6a6131ef498448cb90e2232a9bdc7c90f594de62e08541267f1d7c99f53778f7a1aaa9bac0a50075324e3ad8c92a6d311c49b4531f8f6a4c7a9b9c73d08aa0c329b8c2870d59304639e8c10a6df12741b6536d85f210ea9b5c6d30d994da6179933ca6cf) (ReplayFast.packedGroup 6 0x20d446f95f7215a01d40388f4520b617bcb0ac5ff0c51583e336916aa41345b415a915507ce4584afb90ad00e20ab409880350f2a05042f1814b20b643541078169105a208490491692c1e58441d9815503b64414b09c66f22d5584614494d90519583e0d6960b8a4218d2904c0712bee42b40988169105a20840179209076651840aa916303b64414b06916aa41301c4afb90ad026205a44158841105a4ac403682ad005e00d4144828d05fa1d0c355916b241244140ed8246a4135834904960aac1b0784b05cf95024654662bb80d6882b0eb4afb90ad00ea01c41568131005e00d47698ed707aa416c20a828d2a321a4c35286a70f5a458c2f1814b21aa083c0b4882d1042227cb0391690bde5124a0784cb220a580eb018f94ac0f06b4b0444159da63b5c1ea905b006e0ecc1e284150bc650548b1960722d258262948634ac0f57dc8568071026257e6a30881f105657562ff816caa333b4c76b83d520b60eb4afb90ad00e201b41568131006a0a3435287ad02964354245910503b65754a8c55f7855a3b4c76b95f722b60fac1f79155056a0abc8b695f1228d57deafb8ed31dae0acc15c82c122aa451c8b683fb2bf1581601480210a3e4aa2b01c5552c03048c06b55fb83b64412afcd59128e157de09d95f7028a0f6c3de95fb22da0ecc82d82ad2bf21bdaafbd5fb22da57dc1568ed31dae0fac3e591552be20abc8a355ff82464762afbd5f722da57ee15a82c122aa0fac8ad55f7876604ec82d807500e20ab4098802f1da63b5cafd94710f7a57dc37955fd81fa402aafdc13b028a1e3c1f783daabf301d40388131005e57de046851d0a4e14a4291916522ce45a48b185ef02b2209445185ad2beb15542ad95f381ae3e52af8c147006a51c41e29420abdf08040fd90ad02864352af6c5ef2bd713448b155e9895a145c26855e78226156c06455e581360322af1c4a522b5578628284deabbf06240fc92c502d557764408832abb71c4c2d755d984424e82aebd471030557560fc81fd215a574e1f49160aba30fc41fc87acab9f210c12755cd9da63b5c0fb820128de402aab5d105049a2104415956aab97029408d80d6ab9308b4acf55c78c0a137aae2c13b0466060aae1c2cf23c926be0fb81ff040a42b4acf90d4935726bc4d58094ab83029c4985583827a560aa1bc055286d56fe0108029012956f600f802701290f3e905815e878b0f3c1e287aca8374ac4a0d55bb895e134aadcc57709a14c6e02a84ab263556de102950eab6b1d7c3665449831e5122ad9c0a901561ca2ad8c58f0412039aa0ac523282956be1a380e4a9970b0ca6555ad8b1a039aad5c20d27c155860209560ab5301040c985112ac1569e113946eab4b12ac35b84e0ab4708c498b55a18132156c065559f83424e82561cabd15861964567559d823647622cfc047024602522ccc5990b3e1ca21aec4b109ad0d4e1a9835d0e51566e280808d113a16b42aa80d6ab3318040b55597826a0ef40aa5595860a032aac9c08f01221b2437a541f8a46507aac8c6a507c1563e0299546ab1b2204205558b90ba0a5aaadc1892ab556260ab92c3a58618a2ac3c2b90815561601980feab07069c0af5581855600c407d557f855e096c13c4007915a200c00384dea423091c90881568fc704b43f1537d8a4e1734378855526f955f6022850d100555ee28f9410aaf3027c0724f4587a22cba442c8851e8a077c7a64ab5959e2ae42328ab4aaef180472e5573a3ea0d542005549815a491a772c7212ae538c6aa48eab1dca0efc718557582123872ab9c33927d60cdaab8c76d1d392cb62f78b2caadf389c0c98e9eaadb061cab5c13302d155a63cd87a90456089c20355418daa34c2a9fd53f1e3a142c79552dbaa824b6c75d5567802e09d2ab2c3bf2795558e0cb818f1c795586401882502ad557e08d80a501f555760ca955b827207e4a8cd5190489556634586912a8a0a32aabc04b008e0ce2aa7c7210f521a2c3488793066e0ccca72954eaa8f200caa34e6b9dca077c7355555821e554e04d80c6a7d71a2c34893eaaaa3057c1ed554daa9a0f6aaa7c3db05195536aa58400a8771a2c3468da328763672aa5c19b0276057a667c68b0d1a333aaa4d5491c6a0ee4714554987760ef4757554790fe1032aa2c08f05060592aa1c57101ad550615d82b51d4d54fe289850f1e2d4a9e12d92a6aa7b54f40f481df1c4954f671a81db1cdd54ee08781171bf5506e410941aaa7315dc26b552baa5637cc0f38e34aa5707a4a955537804e01e406b553596623a126b1c7170e3e16946b14d3f8f361e9c30b87170e3e16947138e9d1d363a7ca7f8d3eaa670f34a745531aa2e057aa97c41329d154b605280feaa5707ac6f04ebd918e16e21bfc76d06fd38ae7158ee105623b32715c2bf056a3af26b1c68d1c8638ec7178e2b0eda38e42c586b71ac554a674c81db1ced549e74e81db1cf554961a08e22aa471db476f4d3f8b1617f469f5521844a0884200551f83460592a8ecd810daa3612963c16b258e18a2a8dc13d02c5333e6678ccb0daa334aa8cc841105605a2a74c68b0d2253a2a8bc02f01ad54562ce84f8aa271a5474c551187c24fdaa87c18902d554364518830aa1701540288e52aa131e6c3d3861aaa0f03bc2d555058e1218f2a81c68b0d220b3c1465501859e0cd296bc7370986))) (q (q (ReplayFast.packedGroup 6 0x1844b03459b806e0154029916522aa05fc28e86c909f505ce01b9619065a42b401480210b3647ec8b3852702e602528fdc32d215a050c86a905b022e48448b481a10a5247ea908c11703b6063c09892108b37416c19690ad028643540ed818f097e04c40468089020a166c8b391fb22d248462f791ff83fe48428fdd05b031e0cb48568ed31dae12fc0a2905b008209c401a94d70c6a45942fd861100aa51c4af887f5284247ec2c588a90d6a13922cdc105028643540ed818f04e204c4090900b009e55842cbc5ef22d219ac8b544bf865a42b401b850126fa4594a0991630a1a142c8b491670342183cadf85c709ed0cb682d8271026200bc0108037030e4b0c8b2851d2826458c8ff850d0a1645a48b3942d220a512c8f2962d10662174196900b0b3a13e407f86b50d920cf414c9154865b061c2869169004204c401b850b22ce1474a16910528964794b168831103220b4a26806f005e00d47698ed7097e3e5419694610b12165c2cd95ab0e52435418d814b02920a249c5828aa8c300848f2851d006e518225fc099097d512e102850b22ce01bc0c38121024e402c7ca81e7013212fc4218246897f079c03792b11042032425f944aa85b06ac09595bea3ff4b0c8b2941322c6147482d818700a201041388029006a50b4afc8089020a1fd4400882b1016556cb1591050b3e04ac08e8f9522ce402cad082fd05120a2c1d391feabf3061c028804104e2008401b91e52c5a20c4afc8802ac5b06ac882962b826208140b455f98356441428e81170212459c805859d28c318cc27b542da5864594a0991630a3a416c01a91692bf21a4ca3082892c561a8434985ef0a3a061c028804104e204c401780371da63b5cb1684cb113a227c41587fd285a0c6c06b94752c5f17ec0b6542d9f2a0cdc089810705d2459ca16900aac5b00bc2aa80d71f2a156c8b5867122cd58ae2f7818700a201041388131005204143fa80772ac220ac45384cb2c52589c88256298112167c0958f950ab6459ab13c1e71f2a588eae68168a8c357e4352869320b64b0c8b2941322c617bc0c38051008209c4017802107660e9c143946107b620944518803099604142aa91e501b206a47ca810f220957e6a09916320b6061c0988035051a0eccafc560f8226459a070c60100a209c4098802f103e2094454882b1006137cacc81050b120384afbc1f72bf94b0e961937d8a06504c8b152c3a0b6061c02092c322d2504c8b1860526f954362b8916aa6fb12ac294805104e204c4014802102da543441688310d6a227c456880309be04142c480950356441408b937d22cd556e294805104e204c40d695bf2c0e04142fd9302aa1b05b4a6fd44309c5504e01b9414a58700d401b9619286620b441081872a1a518434983b305190f560c3805104e200bc293852322ce458ca27959b1f2909c6afb90ad04e2456c160916d07aa14748b2852922d2180429191630956149c8b3807500e204c40b68831115a0fde2c584de87ab09c48ad82c122da0ae48a382b322aa57dc856807500e201b41568131006a00dc7698ed7258604f40a083d521aa1e3c3639489067a1f341fb86f309f6458434986a10d4e45941079163095605a44168831113e206426395790aaa402c1af95cb1f2a0cdc2ad828922ce056c09095bea58709c48ad82c122da0ae48a382ad006a00dc82d941522c64b0c146869329be583c138915b006a0b048b695f7215a01d40178029004200dc8b4950d22ca1aa497c9412aa1b17bc25594332a1a1322a6fc03704e2456c15c9147058245b4a0a916320b60acc8aa95f7215a01c435a86c922ca556c8b4860129bd556e01b827122b60ae48a382c122da50548b182b322aa1b248b284ab006a0ab496186c70d6a508482d95f7215a01b47698ed72c4618d40d591052c4e1eb40a5955aac4f57dc856806d0292556e86a81db2ab5588e138915b058245b415c9147006a0ab414686a128420a2415991552bee42b403a8071026200bc01480211da63b5c2fd92f909c6588c3d688b3066e052441a90d502d607e488296258356167a961c03704e2456c15c9147058245b4a0a916320b60acc8aa95f7215a0ecc1d391fb0d924594961960f22d1522601a82ab075a5222b11d1f70d8e0eb43d65621863615ac06b561f8d861bd2a49c84124154b0e300807500e251842f792c2a567088ca37520b849e09340f395cd1f294826a8783c5a5660932138c3c5228e0abc15d915522da09c4364851d262509c61e29147055e45541f682bb22da57dc0178029004200d4138960725f21882138d16522d204c4afb90ad00e218040b6882d113e208495883c5228e0abc8aa83ed057645b41d694932416458c255920900ea01c4a3085ef04e1482e03680371da63b5c29184d509a21a8c2aa920b0f5a416c0a590d522d658762bb8f952c370784af25493878a451c157915507da0aec8b695f7215a01c401b8ed31dae0ecca4987bd07a2416ca3091632c2f148c26a43c5abee42b40388131006e0f143e583ed0f9a455415a916d2c0e45a435491650c0205b44168821113e585c1d983cd20b65184b0cd41522c5585e03a82ad006a0a3434986a722c612ac26485ef24132cbc82d46a98a3a13ea20ac4a522090f1676b8ed3075a105490487ad078a57dc85680710262583c8b495d5006a0ab414686a922c6) (ReplayFast.packedGroup 6 0x1ff444f8803104a04c4017803507aa56fc2909163095657d426386930d2a13048a390ad051a050c1d990d503b60552260c05504e200548b6850902e6416c0208117100620943fa882b026200d43498695228e0a341d9962702a90f56138801522da05cc82d80412c26441408b9437108a02341ea920b215910560ed81f9048d0f56b09910502e6416c908824e86771554268430b8a4a50b20b9d05b0322456c0c78414813b0fac8aa4015a0b600a400a809d031e064c88293f122d1027600a859b067605cc8a3905b008209c40148021013a45a429493f1220a0c2c04a8635020a046c09385fb2016459caf792c5123a42b40a1860f21aa459404f85051a1256b2185c02927e206840d690ad22b60ef40988155103e20acb119104813b005419d905b04e204c401b809d02ae207c412885511460c2c2aa941322c614342d684cb098a4594349801b0a3a49d437991550d6a0a5a185d05b0676166c00a8037013a545c1388131020a049cad49166813b17bc8b1916b0a4656e200ad05b0676166c7ca809d002a0c2c8b481930d8a04c40ab88250f1e09c42f885eb2b7e45a40878113020e44148b3900b033a0f5426091648d8b09c409885010a4e583cab045f18262064c0ab88250b3609c408285ebaafa458c35186f68617166c13881310052008401b852927fa458c18590ad030e055c40f882b0bd6025431a81050bf655842859167285a56dc88245eb830e58b2185c5290b3609c409880290042068404a81050616558428194d722c90c2e0a190d501360084294802903420254039818f032244148ad942d2c520474b039167201617ec30791650956226a00ad05b1da63b5c00a818703260644856916922b647eca3840159f2a027419d905b026200a4010803702ae0054082810f0226041c88291672016149ca16809522d2067426091650b3a0c2c1ea44c1a15a207c415943287ab00a401080370b3a51ec27b40159f2a027419d813120b6166c0b9914704e200dcab08501002a15541ea850d2bd50f5682d8173228e0cec7ca809d002a15542cd813104e255842808157103e20ac01b91692bd6140401b8ed31dae140c285916522ce5134a169471220a58ac85640e18aaa140434984c109a6458a00ac59b026209c4ab0850102ae209c4408825101a00a401080371da63b5c06480150136026486a900b0286052c0a490ad0f5a03848b4944d22ca14148b38121012a06b48ad83b7877a561a070c13104e255842808157008200dcad480e122ce45942ce830b8d8a13e204ec59b067605cc8a3905b008209c409880371daa3b447698ed707aa45a40c985ef0be217ac8b1916b0a46135426886a30aaa15b48b381130a22200c3fe880123be209495888c706160c040aa80c9076e026c04e90d5029605243d687c1291a16fc3a785b88b3701442cd90ac87ab0cec0b9914720b60f548b54611a8e2184431a43d58a5200dc7698ed707aa42b40a181a121aa18d433794d70c2219ac882916528e2459c0c793fd0b1607fc28291630ab64b421eac1870a5204c43379105021e51840aa83bd22b606b41ea882b292551862948131103e20acb1683d58cde441431a85fb2b6d0cee0b9914720b60cec0a8815327de51847ca81e121aa45ac0a1814b029242b496183d500a2010413880371da63b5c2f795ed22c615b426a91670d261a8c08985110f5a200c3fe8831109a55fc8aa86c70f9a50cc3549164a8c300bc014812301ae4fc48b485ef22c6504e2bb916aa7e314a4b1253ef82a20104138802f006e44140ed81e721aa3e548b58143282642b402883d52b72458c8fb91670a16200c423920aa3ef049c2b893f1126112fe2f795ed0aee458a19dc173228e416c01784bf242242b419d910503b6079c86a8f9522d657348fb916928265184288850d22ce458c2b693eea8c3061c0288041289709c4098943d900620c40b45413820a045ca06857122cd47de88295cd030e04c48fb962d035a20b48ad8821077a05628fbc1872b7e0414ab5433ba0b612fc90890ad02e6451c8b5833b2b7e47dc961c66f22d147de0959167020a061c028804104e204c42888803104a05641de95e28677416c0b984bf242242b48fb8f9522d6061c0289147008209c409881ab035245a48ad83bd02b22094427833b04ea09ec9e5801b0d264554070927522c9038628380e0867709c406088030a2219cc8b3433186621c5419d51f7830e451c1388131005e00a42cf812323b206ac0d4893105fa45a48ad83bd02b2207c412882b109e4f2c8aa91f70d9250cc8b252118052050c86a81db03c244147ca819d0b3d12fe04685010a3a149c294852322ca459c8b4916303260f548568143065a57ec86a43d58a5245a40c9852322c614748b284ab0a4e459c280808d026200bc30083d5115220acaf095990b121634afb432d808209c40178ed31dae050c86a81e11f2a569c06b900b0aaa50f20b9d05b008209c401780291da63b5c19690ad0286435425f8173220a06749089413258607847ca916b0b3e048cad380d70ae2583428e900b0aaa459c8b19165287b043498d5413806e50548b1938b8bde4df6b099168a587416c19690ad2422166c0b99105033a12fc1388131005e00a401094132ac2458c082809523ca149c8b29167287a044c2aa95f2a4233b4c76b8193032245a48ad95f123f7)) (q (ReplayFast.packedGroup 6 0x13da2cfc015220a16b48058109001204ec8568189027a43540fc805104e204c4acc88312afa167c8b1462f802a44142d6900b0212132c8b38009027642b40c4813d21aa07e4028827102621464292851f22ca45a48b195992afa20c22d6c4cb22ce04842d68f952a1a572a2d6c009027642b400a9105031204f486a81f9021e07742d68246804300a401081a70a4a02522d6c59f22c60114004813b215a0054882818900a209c44228847100255f42809169034e56fa2cfc4cb22ce166e01b957b22d5132e00a9105001204ec856813d21aa050409f8271026200bc01b809d04263e54265804522c6166c08d85ea8b37002400a9105022e04ec8568189027a43540fc81312016166c8b293dd0615166e265804522c600dc28b84d1099601148b1813104e2002409e90d5027642b400a9105006e04fc0a0809d0426504c7ca44cb806e002409f8141013a00548828117027642b40c4813d21aa07e4028944a8677146c04a430b813e56b204ec5010a2614148b6809d22c9084e01f8117031207e4028943c813b3b4c76b850b0a22458c1859168802b00240a0813f005200dc7698ed7034600548b3809d2b7e167c7ca82130a26142c288850522da458c8b4916506174ff4a2687ac842704f486a813b215a0474805820d013600fc082805104e2084c8b295ad102e45ac400818d2585084e09e90d5027642b4106803f00a209c409880372c2645a40c687f5102620ac0b9d3e102d616242fd84f6813b4df42808009027642b409e90d5042217fc09d90ad031a04c40b5883511be18b200ac009034604ec856827100520084185812b22d202540c6851922ca180400a88792a3e0ecc208841322b50056004813b215a04c4a00400984e204c401780290042416c020801522da05cc19d91690a2a16b40a190d50b3618bc0ce800922ce04acb02809522c614642f7916500aa4c6cab0855503c257ca004c5ad0c5e067419d916920b600242f79163013a015402791652016145c08e95be813b00bc82d85ad02864354317833b22d200242f7916322d658342cd801522da14540b9804104e200dc3fe92b1013a023409195ed1f2a1554af2409da0b604c401785ad02864354317833b22d200242f7916322d658340b9801522da1454138859b0082200c412815507661ff495887f510aa204c0ce8029004200d404a95190a2e3e548b2809b018e0bf41449147077a09ac8ad95d30426402c11380fb067a516404e4213842656b2004c62f0b3616b40a190d5002a45b419d91690a2a05cc82d804104e204c401780351da63b5c004921103c202347ca916b2c02569ca8c85552016458c02788030ffa209444f84cb02b100262d6862f033a166c00a916d067645a428a817320b609c4098802f00520084ab0815700aa013c004800f104a4594805880d1146047404a851722c6579cb0184c48c5f166c2d6814321aa00548b6833b22d205cc82d8131220a076c31792bf22c518be0a190d503b604c48ff814321aa076c28a804104e218bc28b916523f7015495d462fa2d6050c86a81db006e57b425f85551f2a026c06492b1108618ae0ff82468b3716b419d916920b600dc2cd85ef22c645ac3159105022e043c8b38f950a3e12fa315c105005e0674b0295190c5d166e2cd91650b5a00548b6833b22d214540b9905b026218ac90885fd2b1118ae2d691fb0b3645942d6814321aa00548b6833b22d214540b9905b04e200bc28f91630956482c7ca959b11524fc427186b722aa0fac315915aa7e30cec8b4859b258b17f48b2520b820a043c083940f220a402c40f822701fa22a42c485fd09bd47ee7698ed722ce045c089810d220a3e54ad3900a8b370cec8b4905b006e166c76ac5ef22c645ac28b95e9097e15b4317d60f1f29166e2d6814321aa05cc82d81311da63b5c31781572892503c90891051f2a569c28c859a8c5f00548b6833b22d214540b9882911be18ba684c5190b3a13da4d7d401103d254640188db0c59226e2b6916a8f83459c339916a8d8b15bc06b45f19f2a17aea8c916a8997132c1d986930d2a0a348a345ada15a16b419d916902e604c4aea45ad802a45b419d916902e620d446f85ff0a2a18b22cdd167021a402a19dc173002a45b482d804104e204c4b0991050676459428d859b22ce045c28985ad2422079c8568f9500a25734a1e45ad802a45b42cd91670a26584c88281170676459428d817320b6010413880370be213dc2c485ad215a050c0d090d52b7e17ac805804f2bde34249f045ad808209c408b85ac8be3045c30785ad215917ae882811720b6010413880ef0b5a42b430789af12a249ea2d6c051040a49ea2cdc33b22ca146c00a802f006e166c090859d09f250d407f459bac260cec8b28173002a45b4882900b021257bc0278037005e416c260851b04e245ac2cd850f2822458a2cdc04124f50cee19d867722cd13060f38f9522d60f56093954286770154138801522da14240b9905b0082584c882811710062094a1b880b006e0f540488089034206b4856915b0982458c2cd833b0b59166e0f3859a8b5b584c882811702e6416c0988035006e05541d983bd228e0a2417e80cd0b373e54adc916a8983416c0208055002a45b4284827102e6045c3fe889f005e12acafa84c1098d0f5682d804100aa00548b6850904e205ccb099105022e) (q (ReplayFast.packedGroup 6 0x22c01781e10be10a6600a90ad02fe03848b48015215a04ec82d81458bde35da070c01b0532459204ec015215a05140a38009012600dc04e916701c245b428a850f22d2458c307942881c300dc00a90ad028e051404e916700de055c09d905b02864354004808b04e204c401782c9059e0b548aa914722b60ef414c916906360564412880d109e4f2cabf82fd01c2586c2868f9522c603662b780d885330054a6b90ac803700548568009011e024c01b8ed31dae006c28385030a1245a48b1916d27fa184200dc157002a42b409d905b02864354004808b005e006c8aa82c30532076c0f0910522d63e54b0691f722c6459c9c5832c85330054856813b20b6002400d9155058e456c1619147077a055c0a190d504e25174acb401b8af2456c00d900b02ae0054856813b20b6050c86a800902623b4c76b84e5059e451c1de82992b2e05640f093ef2b4e3e5214cc00909ca0b3c8a3825b0036402c045802f00aa0a6407d833d04e250e440f44e58036402c004808b005e015414c80fd01f60cf42c4827122da1adc2728597a7f622c22bcc01b201600bc004808b00aa0a6407d833d01fa162413882cd05aa451c8b6825b28a50a660ab8015215a04ec82d80410286435413881f7044e44140ed916b24f64414004808b005e045c087829922cd006e2c98015215a01540ab813b20b6010413885790036137c45487f5021204343e091048af301540ab8015215a04ec82d804102864354004808b04e200bc2cb84e509be1adc255916d22c60b3c16a914722b615e440187ff104a2144acb85ad03c23e522bcc009011600bc08681070af1165e00a90ad0286435404f805502ae04ec82d80410012022c1388131005e22ac45487ef0fea12ac086810722c615e68b386c51f29055e00a90ad0276416c0a190d50012023c045809304e200bc039806b032606448b4915b058e535416682d522aa45948a3916d0d6e096c31a85fb02fa055c8058215013e164c073946b09c9055e07e80fb0b120cf4a294015802a002404985fb011e055c245c63522d10f4627b95b509f505ce0a5942682af17fc00a4141813205ca00ac015220a05040ab915a828305048b4818d026205b44198881028245a40c68271081d0c6e0048093006e17bcaf6889b22c5050600a91050cf2050214cd5431f2905ce08380c882af122c00482c722aa0b348a3825b05aa45b40a0809304e200dc0ab883310ba0a5ca2a94790d6a4594a8a900a82af04c40b68171030e083c82d813d21a905068b38141030e416c0c5915b002a44140ab813d21aa04c40b8820f0915055e00482d522da0b348a382c722aa024c01b883310a2055c8b186952afe0ecca8f4157aa3e134426a83d10e821ab20a0c0510012022c1388131005e00dc0ab905b027a04fc0a090d5013a05cc14c831b02d620c44158803289e010c7ca91d92a8a451a18dc009011600bc0fb820d2bf90a660b9803702ae416c09f8141013a04f486a80510012022c1388131005e3b4c76b85890532458c2cb816b106220ac40c8803000e513cad5804322ca3e548ec80d72016451c2d185a10af20c6c3944597827a084486a429982e601441388131004213020b9c03702ae416c09f8141013a00240458271026200bc7698ed7022604347ca900b28de4764ae581f705fa15540b58833105a214444f817322aa0b0c164914722da45aca8c91630d2a131c00d827682e704c476b810d2016044c7ca8ed302ae416ca3781f702d620c4456883310a22174004808b005e476417e808f04e205cc2c4916b2a32458c14c91650b4658848a393cb0766059214cc4ab2bc105ce004808b005e47640498271006e54b419e82e9053224c435a82cf09f205ca0abc0090116024c1388131006e055c2cb8113021a3e5480593f92a5a07dc19e816b106620c442e8881115a167c8aa829905261ad400d84f922ca166e2c595e08b2f055c02885971062010413880211006458c0048093006e144c282916d22ca13e4375961682af0104028800904e200dc2cd884f02ae008440191630a2645b416482cf05aa45548a3915b04b60ef413c86932c2d055e00a91051da63b5c089810d1f2a402c0ab92b321a9055e086900b02263e54037859b109e22b4004808b026200bc108816b106622048b5951922c6055c2cf915482af0024045802f23b20bf42c48ed31dae055c8a382cf2c4245b42d195a522c9055e004808b04e200bc12d85ad04ee456c34a81568b5b0ef49e582fd23b1167e00482c70586456c8a383bd2861166e4188597826205b20abc2d522d900560288271026200dc0c4801521aa052c0a4813d20b601040ab9167022e027498144c1906205b20abc01521aa04f482d8189026200bc10284c12a1e20b441081570b2e166a00ac18900a204c40fc950f106220ac42080150b3d166e2cd91628b3f062412444cb84b60a4a0b9d1650d6e45b2010c0450a16200a00ac009011609c4017803703b6077482d8f9522d604fc0a085eb01ae458c2b8804522ce045c04e8802801300548828009027a4354265916702e645a401081271f2a07740d3862f0b5a402c09d90ad0262167c2fd86348b3f0424aef41738c5e005488285ad201604242659167001204ec8568189027a43540fc805104e204c401b859f22ca45acabd9163008a1434abe87f51062204c0b948358b12) (ReplayFast.packedGroup 6 0x4e063de9380abe708b41fe55f1907a07caaf7c0c50e7e0c42af6c52f0ac9428683a8fad03ce448a7fecffd04364282af5d0a704364002af1cff904364272af0c1ed2245577e801821b2151426e10282091fb53f667ec909b04363fda7ecc20504123f62aeac1a52831574e17683a308b610f2938c74f24e157361048fd6a96317042d5524da962493421e55c58ba656b2adcd0d9222e07747d155b183d207ac7ac55ad8a6618f2ad4d5b301ad56960f481eb1e9523d647a8770ab431504471559d824a0372acdc70d0e3615f2accc47b251512be25784d6ab2f1d443b85595850200eaac4c47b234d492e019924aab0f01dc46685b8aaf7069c0b0556b80ba13cc01d5565875248c497694d3858e0aaa993c63529a64c9aaadc12702ad55561b483670ec64bf2a34c2a928d14e963e593a4aaa30cdcae58366aa9f174c31e45e980b2015c11e44b7896e17a2a60cdbf1ade194c6d5546186d24a241b843af875e518421f46aba9821bd43555253a4a60aaaaa2d4b1249a10faaa1c0f9047554b61d492850bbe073c2f29199054600ea935c7c51aed238e3b1926a91130bcc23f843e8e1714cc38588f72526238c444550d814e036aa7dc3a329f604f48df93e907b553ee1d191b90516023c1669550a9bb0b5428e86f6a9ab0aa4a3c840707fe00dca68c19f0305522e3b0836929161b32a51c2f3240d527e07785a6a93304ec0c1426785e20a8c1335251884e1e0c38292348d371cd43d8869a874f1eac1d392510c99191e32386490bce525e2a8803aa9270a9c13351d58bca153c32245cb8b964752a46c2d50ded4a2e3b0943505521b4c94554898bbe24a2a3dc2ed235d51e6377943528ef147427b546b8bbe4a72a30c031006a074a445c7d10eb60b8c23288f71116238c215878b0c79517e01882eb290902a606d80a929454bbe22882db06ea46c4977945d90ce24fa917d22f24694e5ea3f928d272d4d761ca844526b9130602884c0a3ff141c8ff54598572563249ac2f912695156387954e800f015400354538322517a97dc7d925f512d602e84b4a6ef1ef49bb515b8a22456a8aac51522a94d3e3d9934ea89b04e4aef544b8312561aa23c90d2911084e09c8212882b062420a53f5810651ea380c70127e9468638791a0a1a301048684937858624da943c18d250d1f0602c87c08bd7104c2f5543d8322565a2b9c5710ae50c2e086830aa8730444aca5433821a56c2a18c50f2b4950b6164961ea8530434ad05427855e5592a12c2b528b1508615c9476a2c70b3c8b1541f859e5082a09c19b2b895046167941ea7970abc9e554038e1e53ea772c70f1dc950060ee9554a7fb0694a23492f8eaa24ba9fdc52928994eee3e593baa7930b2c9e453e3821a4f8a9efc11927bd30463978c1092571f0c495491d830e247248dc7c312350d561628354921301244845239823648e29f8c0a52b394fbe0d19418a7cf145ca6853dd823654b29c5c52129f94d5e3de9356a65b145c99652f38a324bca90ac517242947f602591fca6fb1d8c07c837090470e9c411506383ce418a9bbc28726ae15dca5e5339a52624fc3ef531b8df21bfc9f953038742104ca4c41d785a2075a962c2cb05114b0e29382d30ded3d160d28f44a553144408c87f4a547049c06e4f459e8a0f3a943c601027205b291cc0a527f248463b180faa4171d8c98b43f78bfa53742fe83f6a3ff015430084c1a7ce001c00184c0a3f30a249bb828aa3ef096c13b516d85ea0d8c058516980b6527a8b3c58f043603a28b2c7130b55136629184d8a2c71a9c146515b8b1e16e28aac2c1033220028a3c12502ad42b608f9316a0171c7439385ae9daf049c2b8940c9dab07ecabc48ab8e1a1c74199489b90de211a41ac12101fd036609380d88fc70b4c3f140b5816a02cc39446c5824e1b12411c3a5007520464a1880d839a00ea3e0c19d255118be3ec92a286a70d4c08f91c08c2314bc2ae45f1a4721dd22f5c3a1292d0dbe28c84f886cf0dbc38e83668b5b1a143a588e48b3f0ba41c394e1066d15ce3eb8573014e4a1cad940e181c215f22bcc4930801139613f826689ab24ec47c869c897f1a3c345809109a9122e08e92fc865b1e74200431b882644ea14cc797080109c61d4849f267105660918157814e4762070c74523b215ea04ec50b0956162cae3401b830e509200ac5a7240257a48fc875f0b5500260048093011e006c2fd848b003617ec0ab8015215a04ec82d804102864354004809304e200dc04e80e1063657b48b3855522d612fc7ca81132c36202c4088801119a01542dc883522c90276283809d22c9038600d92c5003600dc0708009012617ec27d82a10012024c01b801b0bf613ec3e583d081c300dc00a90ad0012024c00d85fb09f61ad40ab813b20b609c409882c9059e0b548aa914722b6096c1de940302b1006e00d9165013a055c00a90ad0276416c020814321aa00240498271026200dc07091690532458c19684e50586455402995891daa57b43fe855522d64ac4b0e44e58532458c19680e122d2006c8b2809d02ae0054856813b20b601040a190d50012024c1388037228e139476a95ed0aaa45ac2bb8f952c36202c41188012b2e014c8ad82c722a9139614c9163065a03848b4801b22ca02740ab8015215a04ec82d81312b110cb600a90ad0276416c0a190d50012))))) (q (q (q (ReplayFast.packedGroup 6 0xabc95340e581320392b8bc325228d5c563d681730c820762b89c31f299555e6290804d00ae047c0eb44158402042420a92b52af15c460d1815c87ef141c1fb535185e64d42055c0ab01b55c3e34d970da5964d2295ed2bd28015ab629988f6a7ff1ea49ff56a38f665a8a8f3c7d723cd57860f395e0875f0bdc1d7562d8fae58b28adc10d22b5459e0869166a7eb01ec9fa548388ba520a9bdc7d726f5594e3459652ad3b11d4b4e53838f6e4e0ab3ec7c32d59524e390967ca5071edc94147398756524a139c73904e551960299464ab1f010cac7570b854a55aab84c08b0ded4dde22e9376ae0f174c2e88d98ae0b177c2a591b7295219ac99f570381f24742488c52f122134de91192d50e5e34da9dbc133276d49c63989270adef1f24b7b570181de04bab7fc74d0edd30563988c14a58f063496356fd84c2458ab2ec73b2cb95bbe34187372dc31f543ad82e311ed237e46f8852a97f1f5416f873311ed4dde9bb82872dc20bbca5f84a32ddd11e607c8479070e5bee3b1938caa87095caa156f98ec60da2ad6c1b72b595bde27a8620adeb111462743238f921d843664315862a0c8c39456f3846e08e423c93dcade321b41be56ef90464c22266c7410a86133401d554388f2550ab76c4552dc95baeaa5861aadd3197c58244cd899a15f2b73c44f2dcb0b6c1ba95ee8d5b1ef4356531ba63648bab71c2db06ea0c3a9bdc68d26f55b8614393570aee0cc2a47c761291d0f060a9844507815b7e3fd8422adbb55ac36856dbad564962b6cc089072146e61d183df027a46e2b6bc683100a4d22b6ac05900ae08d2b69c04d008e1612a41c38729054dee2ef937aaa0b00d40e8424b818a054c7a74249849201ac125548b85e2522aa41c2e9290510aea82842aada3546c0b183b10871054606295ef03e607c408a8151049959c63e59670ac03029cb0056cf872a0f0aa7dc46f29f55b362349234a7e711943ad82e327e55b2e2ef93c2816b02d40e854f38366119ca799234ad9322bc2dc56c788ee48c2b62c8e30e4e0db2b61c3a108260ffab60c71b252d5afe17a8370ad7b082480856bb8896243c9d556b98f1e511ab5bc0f9047914ee38e83368a6f1d4c3428465120a107c1ce839b11ee14ec29b85910fde5ab448d8857056a0a4ab5ac7ab095e153c32656b39272233c2fa56b182a65aaaa7dd34507520f5c22b841326d24cf43c787cb298a10e4a7d871507b6494caa583fca92f4754a4b8644ad5f0e1c19b93f927195ab63a986bead57082c0f756a988ca5a42b53d589298a0aaa1ebd49b0752115c209831b07fe552c1eb566b811e105cb3556a585c610a2a71c2bd29c55a8e22687dead430cc43a1828ca673111c99c569f872a2014a3f569d85d20e1ca34569ba39a4e1ab4cc463272d5a5e08e80fcac1f0b141c853ff8f261a2c8fe83d8a33b118c8ce44af87564ffa1aec4af06ba1932aabc7270a9e1544aab803a921f4a3448746adab2a1ab2a4cc1db20e54986025804907bd42be0cd9498a01b441c857820120190be606d950d05f2498297fc8bb11f21a0c39b960f25fd472624091c8ad2b0e741cd87ed109609d2b49c1cb11111c063e88700ad231d6c91a549185860aaa4a3c74d0e5e48ba3c6c74d24751c06380878d124a4a4c4a394908e031c1c380568f847a08e405680fea6734ce4491568d8c3618642f084f8ac6b221cb1a568b8a8216029dcc133030e4ee2b44c1ed1ed124464888610ab2b013402586b28d5b56543565687823a4702895c55101b541f613483c29f6b3ed489581e720f95a16a3082a3249d5a0e1308334ad0305fc2f1814cacff1f2c1ff54dd9a7653745b0487790ee24fab3ec79b075211f493081c72572070c92352fb8f9a4beaad9d5b301b559ee38f87acacf314544a85677839652d21d3c64f2c390e961d283a6aceb1f1c9245673836e18f26dbcc8b055236dab38c75f0d9559be3d987cf0ba2584ab36c6d50d35522e152948aacd7060c200566983c23e1ab33c15313d159963b185aaacc7144c2dc56618a1a2542ad0c5c12b4110ee179847f0875597e23f9542acbb14bc47b565b836e14e2b2cd1cd11c2174c0db9632acaf016c02e86d0acab1c9c19a485b8526216c41856538f7a18bab28c1b12509593e14886beac9b0984155564b8e861aba2cac52f0b29592695a8246a7734ee40b45647808201142fb5645918e228426356438e821aba44cc8991091584e3429612ac8306dc6df81b12969099e1d58266ac7f152c324563d8b661842b1dc17303a123d62a588e28ecf1edc39888f52505157626187b70d0614cc39888f9117623dc94187670ab958e624093a4ac4b1514b1255f387421514b0e82a304ce19241b383c92be503b6076812ea4e708ec11c80ed24e50f5e49b83d6ac6f177c3d65635836210a2b19c63d0e12109ab0cc74f2c3158c63848428ac5b1d8c2a58728ac57029c0ec562985520ffab13d6070cfd53760db95c4a23b50d4a6e86eea0df44740f3906eac4b1704b11c7630b4924864908774ac43045ca26561f8122023c37b561da96a47548e756198b661dbab09c7c712494dae148936aac1f0b6447b45398ba614e431e560da00a086c85554b18a8252c2b02c1b303722d32b01c5590ee91ab6a2295f70d5957f6019803703a157ee104900cabf312c4afbc52309a157d62e085410b05) (ReplayFast.packedGroup 6 0x24cc8cd923525061b54370886307660544232839f103e212c0aa96ed04e9054614e879502a219349f6854f1aca51e4637415196a20bfc98e893b11f24a0c36986e704ce1f143d787d10ba25b5c49c88cf098617dc09b8933233648d43319383127a20f439a8683076606c40e5872d02a22d54b978aea8e5b34146e48c5a82a3218c3e8844d083e23dc29a853102a11b9e547943513a1054612f80430fda5a5442081508c230a7417f826716a21e546908d170cc6152c5d0864d2652072c9a48ce1127625044828c631b925c0c69884db0daa246a14ec2ff04ce2d443ca865f053a368c94e83011a410a76133865f0cca1d645a882ff0e6a1f4434183b30f2a0a749a4893b11f222ec482872d17ba4a748cf8d351a0e130c297965d25064e0c30896ef05ca0aec28989130b16212c429885511d21b9c3e182930d7d1cb63ca8b5106024a74191c79729790a76133865f0cca162417f87950a8a153c14e8a0b141a2e849948929296e4ea44a092210c62318c6e484f8853b14b438982670eb22d4417f87350fa2130c98e8301127622ec2b28b59018a0a7461d42ff84ba099c3e88b510d061e546ea8dbd0e5a1d3494e8d39098623c46b685b30cca197c5f18da92c7a244445c88bd11da247c941938324e21b4c36a826906e60bfc6e88c3f064611742b44323954219348cf81c5039234341718c9b06465c2ca4748f18f2a4a7469c8aa1154a2d443c7854b0c9a23c44a488f925064e0c36986d51b0209a46e88da90ebe198c36686cb17c613c48e782650e7123c694e8d390e9a2a8455288f11b521f14331923517c61184a598d0d08ca5cc464d48f18a961d343968d812e0a4a0c3b38dd111e623b43e1925911e22464924891b0ede0cfc26d85b12c46326aa6ec7972e410c0639684c306024c729d4ccf528d63382994d29d16314c965a893491ad9360636986d50f72374212ec26704ba360432e8be29b031e5cb90842b8caa36a212ec42b04ba099c3cb8d812e4253ec32e8b949b0319546c0521d8ebe1ef43ca878f295213d431893249b0353ec67a442b84ce1d4c3a6875b1b9a5cbc64b425da652174c5a887351b02099c34183b30f5e1e5c32e9349127624cc470919b239a195421593a9297a487412e81b117ba550c64b54bd97425c8469053a996a24d2449991cd11c224ec48282670cba4ea2215c4652dc248d43c1863b08554ea63cb93a90826174c6c0826716a21e5c3c781b7089a58cc3f384612d860a44a5e8bdd178e49249bc8bdaa97b56849188c80a7532b2cb908b40a653099c3cb86551aee5c8432e8bbaa47f1a0c22594bf12764b826c0c2670cb2099c3cb865d175e1954b908d529a6f1134599492fa6d233c246fc6d5125d157636a918a860348fcb1e425d9272233c49d88bb11f2174c39a87cf098615749c19283275217dc2f9825d0dc21b7c180819304ea237c316426784ce5cd468746bd839e0a9c40842679bb236045a88dd70e5a34dc5f28dd90f5e099c64e846326522d82133cbe50f5e2d446c78dd90e5a5cbc6e986d526be34ec3a58aad15521e543c787dd127624cc47c8905239a1a6434d84bb04d211d418d96c304ce0a4492486bd0f061f1c26d8dab02fe150c25c803b05ea537416f8c4108ba0344a5e54dd885206cc5b0535fa5064b2c3ee4dc98f7a120488e972c9a6f376469b8b511b7e363c9a4893311c253ec68794dd1a6e36fc6c78b51269253ec687893311c237246b7965b16c137266eb8b51269224ec4828aad15521e5c3c78541082611dc20083ff2d8e05ec1488dab0b823674b3a8dd29b3b1d7c15385ab0b4a03d49af4d81889a2d8269bcd8f1bae2d4439a87af0f2a1e3c94e8d3b1a6e130c49d88f911764a0cb1e86d51ade374c8da93ed0ebe19c4a678231045a0c6a487d3ad0366243a5a8c7bd1b961ef46c08dc90f2e1e3c20997371b665c94680973b12762414b9c8bd508ee5b1cb618d9d0522197c6b0854b16a22504647972f2e06370c26d967cae731ef4b9d893323361e3cb928d0108ce49646e1972f2e72323ab9dc7bd0f1e5c946808d811b925a8c5a857398f7a1e3cb928d011b0237244a08b50ae6f1ef420987970cba2f5432a847724623672b9ac78f2e495cce23b831aae6323d433891b4ae5f104c23a972cab8b147416786f6a8fb1cbca3e521dab8a487498e572d8f2e1e3cb14572ba74a535c37749418eb60b8c232844d12825a8ab94c05500a659f2b93c041008a17e2a50c47329415c9623783d6ae47115c21c40ab81561932b90c4132d8d37263de8dc8ae3f1d3c3a88c70ae3b1b546e452f7815a4bdab8dc51b09f55b1605681d0a5ff152cb81522d82ee106420049f381f2238c8e885c509f527c63369488853b117497f425588ee06044f889f304aa48b492d84ef075a0eacb62425583021f344f889f304aa0b1c14e92310f560eb431084ef2d8b00ec07a8257047909564f989f1122a060415583ab2d8a488430c971b0c620952b8dc181006a00c40ec8238ad8b1f340c0840113e627c42748255047a03bc20c809484ab1f340c084010352095404a491583021f343b180f90902472411e96c52e360a8c14f971d27a6187c30d80b309d21eac1b6891508015c760d580950a3614942d3571b890248b492d937d09de0bd425756c581f21d8c09581292d8941f60a9907cae3300c401a81d8a54f)) (q (ReplayFast.packedGroup 6 0x30eca86824aa45b187c6c4864f1a6a37545ac8a9b15321184aa281b11bae11a464b93692b12526c6698441187636140a980c52be224f26e6c79d0f5623c623b922c8c3f187c5ee8dd70cc619946d191b71ad1187e6eb861f038258fc6e6461fa3aa375c54d8a990396473c0e48d07095e187c230846524b6325a30fd1d515322a6c0e491cf0396341c2578b590362375c30f88f1192e120492dc2f105464df492d8dcd9ad2197c6d148f185c6109c2268dd48c3f2a6454d94eb1bae4a4c4a592591b9a1f2c153861f11e211dc92d84071b464a9c32f96911ad258b464b528d87fe08bc20148f19bae1c9c1789297192e368c368c7c52d21187e15387cb0e1a1c5436886cd0e721a84ae24435a51a4e52219cc97086610d468384651bad10d611881cb0e3236e424c926f1b4619546eb4433992e08b411881b11532375c2328d0703960ea4a4d8db9187610cc99e8cd31baa46c449988e10cb219546b48da301de1f34918925b245a47b427486210c3e173c292863d0a5a1692219c43105e610cc21a8bdd26524b4a21ac2f3086a0bdc2198727015a2a6c54c94a11b724cac6eb86551b464be44789564a65736e46b486591bad4ca61798c9705da30ec08f811d086612a408d8089265211a46eb532988262d64669815d089e41b488d932583ce3e92969c0fb262e4db2953cdd70f8a06046d152798a825992490c7310ea20dd449095ee92074964481892aa4c3146427d455f8b62157a3aac7c70ea949263eb967b0c991c062e887c50e0146b615393da952317942f3871315211fee2e993368f1311140db93528ef30dd493846fb8ff610a22d0c7870ef21dfc3c486fa8acf0b8c2d0455f8ace1bf42af46f38d1a1a2c3795081a10249243be91aca49348d43bb9080a4531cbc3ee507d8f7641f290ec44b0e7a0b7c446893d036e1f743be842889671b4436684b328ed467e167828aa0df0ea409b841308ae0f627d3d34123611d563aa92289b93153c25c4d8d8f76054c1e14d858e764c7a6c0d19b246d116e22d95d307464e04aea93089a6f029c01d478b8fae58da382c47506d24b640bc841907f91be63c5877b0e0a1be4b6f4d31847202b411e4b798f961d7cb2b82a9090203e447a963906ce05dc3f14b51826e012c02483dc8b87170ca834aa5826e0e8c930937e952315442a286ac951f0e84b904a8b889a5962485c7510e5e488c49d886b06ea242c9b5923a9487014c9534a0d8a3a13e2497c08b01f5247e39a970d0d3124662a2864f0af9244e9f385a48f7b1ef4941491192724c72245c223091523c63af84f52dee08b42d748bda0de3e9a45cc4672469214e2328b788f7b4b2c98e47918eb65b32396c11902260c42373c1692b1a20ca36fc197022e4b4a365c4ef0b491af63ca878f0c2d184693c840a8be71f145a045a188c6109a1ebc12528190dde27a96f7267e4eec0bf854886471c9c2d0837085ff0bb422d922684cf51ac6de425d8f2a1e3c3104255909e21fa09bc78f026e0954b928cf084ab095413381371b121d345a88d8d0e6a1ebc12e8bbb16660a7622681b3245e1e0c995425d84aa099c09b8d890e9a2d446c687350f5e1e5cb90926b1a6e48ba12ac137166604dc1338255177611846c4825d1afa29045218d8d16a21e5c3c794b319e211942268c7725c23724b9096c3127636149358291120a492212ac46708d224bc63b413784ba099c3c78137053a2f3c12a846108ce0f5c67d4255826e097412a429d826e097414e825584aa356c1338db90e9a2d4417f87350f5e4d243ed89331b6a466c91a87c5243a365214ec13704ba09546ad82ff04ba36e45a8873504ce1ebca7d8cfb08ca321cad08dc908f2349c6da8c2f0daa112c9af425584ba04dc133865f1b2a1994a6e8bce826f1e5494e813682a31b545ed4137853a2d4417f873504ce1ebc3cb81370bf6054412a93251a2e24ec49c8933098623e447788cf23361a6436986e10daa1b7c6b2832308c20ddc5d794a5164a33a44a0943518dd0dde233846919d24da463743239456289c3a692350f0217cc2fb9435032631bc4a883770b6e1dd212ac267026e05443a685fb16a20bfc39a87af2e0a4d2449d8939126623e445d88cf2336095491a87db0f0234c45478a8b16aa130c94185f30bee1b8436f819312a216dc061856684ab2d4417f9349127623e409b97050a9605442fd826708c21f9c12a87630c221af436a92830646119c9d446bd95222a346828467122a2f6a308c7bd0f261e441799345266109562308b510e9a1ebc3cb861116aa32542348bdb1282529412a4611a69224ec48288f90daa492491d9283067e318a0a8c29d16a20bfc39a82670f5e1e5c3c78d692e0a37345ac87db02a2325c4a084691a0e2f741cfc4572941054654d8a99122a2f7423397251a0d04de14e82ff04ce1e5409b8da31ad2198c2a58bdd0c9a072c5ac8d0712825cc464b4137853a0bfc1338b510f2a1e3c308931d127623e494186d30daa04dc6a98d9f0a961d7c36686cb0c9a13c45a0815104bf50d4640415194b229744a086bd19e904de17f931d1266466c133874d0f8a198c91a815108ca04dca7d8b9482a32d4413382ff263a24ec47c92830cc61b54369813717b650d45bb413784ce1f143d782ff16a21f442e896d7263a24e446784c30bee04dc49d88f92706097c9a786270e9a) (q (ReplayFast.packedGroup 6 0x1114688533196c6111c588532b9c96397435b8e52a5db4bb474d5329a65214542898f26a6534f6479752f98d161a3ca7c52ed9d161adc75244d58e6a1ec426a9348a5c7143c28a8f18a5a73c5434a8eb2a58353fc71352bd87962cba559cab31d494aae0e181c7248d48b63db922ca54f1a2c3468527262938962268c0e9b07360c0f381dd1c491bce16986f2a43b1a2c348921ca4a337cc77a855b1df548b639a935ea437379c74683051d1147d614583c9066d47767228e090402397a753c2c90555360e90d8e269acf0b14486456f85720af475444d38ade134a681c68d0d1e183c27d4cf39d4e1a547624ccd8f361ea4346869108020d549fb4ab3aa263a2234dc34d24a22acc6dc8ccd07661e6c3d4868b0d3610041ff83e123a653da34dc69b08de3444243869b1b723334784844516c533366dc8ccd0d360d3438b87210d16337422e8c4319e63b841ba8c9f08ea0da41b691fd27e23aec1828e0299e72acc3cd87a90f26120c18f84012a960f72666cab30d361e6c3d4868d0d221e4c66e83db07b233341418cf3070e0aac4914cf38d361c842a38d1115623c2455992ab0f361ea4387868d0d223b8419b94551d0a107478984750556327c2018d91027602949234ccd8f262acc3d483d90d360d343cd868b0d22310c9ff828b07fe0b2c23a8ee106ea327a559c69b0826337424c8ab2997349243284ab38d1a1a2c376834d24a2104ca748ebb0d361c842a38f09278e2acc24684a323d23c4c7708e85060610746074ab39e121c84387833306722acc688848929ca3c4c20e8e8499231f1c35d492389220ffa34dc69b069a1a2c34686ed24a23cbc928866d1e611a6e345868d25821a6c20986ed16c22cbc7218499094a3c240f48ea48d37248c34d92c10d161a44347961729fa02440498165051a53dc66d49238d361ea434586910f26248caa594fd07ba0f6c0498b5388ba0a2a34dd2c10f521e4c34d8413245a4774aa5892388261e6c39087a90e1e1a34348840127ee11d424393ff23ea0aaa479c74b0e9e359a34dd2c10d161a3434d8ccd16a6114c47986ed09323c22479c68b0d362d4c66692c1069a1cbc3cd87a911e6474c200846108ea11bc64893971a0523ce3458ccd0d1a360c0a986ed1c851a6e96092bd0f361ea4345869104d2540ca74828f07c21a6c78e8eed29360ffc20188f3254e118423a91d3239a390c65c8cf318f60eec49152c1a4a20d3295ec7210d161c3c34686ed1d764af424c84a30a8e3c24770833306064b0295ecf1d254e3bb475d879b0f5232e4a7b83b923a63c2495cc48708014a9e3cd87a90bde390c8e98165165e10049fb808f08ea2432950cf1f1e2a156c6fc526faa463cc2506c68d0d1e283292dc74b0f6248ea928c68d245a1b546e9522d8d16372a3b3c6d50ecd489e3cd87a906b60d5c1ff431f8d161a4418f921d85960a2a8f0cea52ae23a328ded1fd27ed459675c86951e35454638f868b0e1e1a3c28f8fa78b06135a6ebce991bee39dc087818f257936e6345868d0dd9368e0a195489b2354947664d6987760ef48a84d35acce25d2683cb6119b6054c6c74c9799ba2d8c0a98d90975b043c0c781e70489097693183a908fa49bc5d68c9703862f74a4992ed054e1f341d4847d25724be49e181812ad60972669c5252541325e976847d24de0b1c24c96a698771c348b24bdd88fa008cac4849924dd256e228845512b5008e23e926f25da06045ee8023058e0aac04084a504ba13d4b474bdd88fa49bc252849925da11f493782c700460aac04080870302489c38a8bdd2b2a52325eec7b92d1d2eb60c08439092e08e2129c4af237903b612980ec96b31c34aed4a9b8b82169a323d1d5239e191a43bc45324510f0e229936710ee0f0a54cc04b2b850e7e1d1839e911703140a986751e8d21a60628fa6902b016402e86208ff31fe4331865f17591fe65e286651aa117e632785c10af5039e40a80e684db054c6c2893d107a07cc05f80c303de24e4467893b11f21ecc39d84c326be4e0c46885f90576145413685d50bae065c8f047878e8a49fa37cd49b2a190cee02e833a8b431c9c38a96d2884b0e8cb91434d884a36e41a68bdd0cba375a1a6c34d16b110d622582df08ca10ce3ad9080869b375c2128db9069a341c0db86f9187610d469a85331baa113439d85a1192e11e421945a188ca168444544359baa1be461d84251b720d3468381b7089a10d42328c972b4210ca385d391263d10d62128db9069a341c32c8d6908f2325c1718435084d1be62128db9069a341c0db8dd50e7a19646b486f91a6a568464b846526c64b3237cd21d0ff2112438595ad0fd21be2385c2df08921f4cad6873f0f0e1c2a219c6591ad10d365ac847d1bae10946dc834d04ae4974219434d9baa526c61d8dd7084a36e422a834d086719546d1434d9532325ca4d8c3b05b6095c23e8dd70eb64bb40c08291047a362406f8433275621a41a64a999bae10946dc8a9b1532195432c8da3122a35a230fc73d08aa1f72212ca9b153210945ee94b7084a2f7430f8dd50c9e34d439d936316b2341c2268dd70ce219b49718c9711ea35a432f94891b45109630f8dd50c9e34d439d936316b2334c683844d0fba24cc8cd91cd1bae11340d9846724a21092669c61f0c9e48b46c48d3516b22a6c54c846f29f6526caa28cd32a36) (ReplayFast.packedGroup 6 0x3b941848ad0890b05b40a787a90f260edc1ee82d100263a6424d8eb11bee1c843878edb066a0c1456843b780263a641688df7076e05b477382c703220104345868d0d221214a81828f07c23c7417e8ec52836014c3fe8af90dae2bda242c0131d3205b43cd87a92a42122470d816d0f52053c3c983db00263a6438f84971ca212149dc4497828652bc22b8673252e0752242c219090a3c2a244c16d00963b9c0c88057015a368c9238e5102624ea44d78154876f04442538eda802705b47738191029e004c08a810f02123b6c6fb8e1b2702011cb8b80571b4638c472893a9040a4eda009c16d1dce0b1c345869100260ecc1de83bb1d623bd4025802b051e0f8419482fd1d8a37dc1db80c7012e491c0a1935f1ca10ede405880f10e2125a163c68b0d1a0ab41608f1d0a4e1bc2009c16d1dce0644163824504163c2c0fb868d0d220edc405886d0912004c1aa89231d89004e0b6814f0f521e4c1ee8eb11dce064476d862b0026556c6fb401380820c14063941b1366004ca0e87fc8c571c8438782d1066912260b6814f0d161a449c08edb09120a3c1f082fd28063b141be833d06824c5c70d448982da053c773819100821ea434586910f260f6c205945310fe04c400580110266200c47f8e5125c637dc78e80c705fa467a1dbc16d076e3b9a163c16d1dce2114423886f058e3ac424b83b30911125e0b68ee7029e4e0476d82bd03220104345868d0d221a3ca81828f07c20a3478e82fd1d8a024ca1b837d1e2a0d0427c859d1c3512260b68ee7029e0b1c75893811db60af442283b790fa064420542c7908a21f40d4c191076d05b634682c702da3b6c2528e99031e06a424b88450912476c78e4497822a0914246820b1e1512260b68edb057e129474c8115031e4e44020882f10024b8c9fb416d82da4ffc0d4c1a9058e079c6fb82d19dae3c6a0b6c1a902da2084345869105a237dc02380a727925c5c7588ef5077e128474c818f02aa04c4099924700b23942168c16d2562125c1688e1b0132031c17e921d0c563ac2168c497091205b41688eb109423a640c7941b0c570c249ec4497821e4ffa244c3b329d23ac41df93d886070d6cad141a986063a640b692b11cee06a46fb81e10912128476d448982224d3caa943039cee06a46fb816d2562063ca008303269e18ac77a41a99cee04d49c882c702da20840d48e992a52063c0aa83b329d23ac424b848905764a9c78e4497858e1a34347850100de4a9c78e92e30a1239449fb8f15106213e440c85890b3a56ac70d41a989423b6c0d4936b060704d40b6882103c605541d983bf29d23ac20d4c1a9058e049c023816d109a064c0c38f191ca214948f687c11d8a0b3475884971dea0c0ca1344899cee04d40b688211d3254a40c78155076653a475883bf1dea1224315c4951db512260208e99031e045440088451cee54a431542c782da21340a780410f4e1ea4348868f1e2e4c541638ec500a628342448edb0562129474c818f27d23c2ca2a833d0682386c02b93eb1bae011c08d80a500764d0407d4dd7a7d612941638ec509123b6c1588053262a01046fb934f1bad4fae2448edb058e3b14020805302da213450682b1094a3a640c78f17262a4fa478594550682386c19e93eb1002231c118930d0b1216f2a2acf1727d64c541c053e98562014c19f93eb07014dae24b8ef4a69f1a2c34882fd060a4fa47584489a7fe4dac70d94551bee02640b6884d058e3b145068053262a4ac4020818f269e079c75882af10022114123820709123c2aa2ac4950d221a2c9e48eb1058e3b140b6884d10423bd41df942705fa53240538e77026a078c0aa818f27ff128474c5353826a4d4a9b5c16d109a0b1c7628a0d1042015c1688eb109423a640c7936b008e0294923813101aa3bd41df81e902a94dae1638ec502da213450682d11d6237dc9b593d9892a3bd2168c05705a205b4958868b0d22012ca74828b27920f241d982fd1bee3bd40f6941b2aa6061c73b8da31ca14dae1849426941b3c5c3458691023204340898edb1c3637dc06a93c926d63bd475882fd284d0b1e98a8f17058e24345068119021a3b6c1ab8e1aa62b140498a4a0d941a0fac728818707ce3c2c9c88041100620c4ab68203094a3a62506c2c7121a0cf41f38f0b07d63944345869127fe20c440c93d91db60d5c70d821901ca03a46fb85890b1a4f2478a8eb1141a0aec78e53d98d161a3415f93d882db20b40b693ff87d60f9c7288f0b043a55b29fbce510d1a1a3c2809315254e3c742848f1509f213ec2ce85fb1c36086c48e53158d161a3498a953ea7d71a2c346876d27b31bb478e416d9d8a215c0b683e91b723c7415a93d90526096ca978eb0a7b33c2c19f84a31db54f1e116931682db20b47288187026605b49d4c5fb0d1a1a3c2ff86051e325c6c78a539580a60ad43fe539180a6014476283eb1ca1248e14887a90f36102449152e38a024b8c28493839a063c529c0c7a90f260c7c1ed93eaa6ff21e4205536d86524fc29b5c0a529914d7e204829102ce4fda06ac0a501a94d4e0c78154a69f0c7c90e8ef505fa07ac0634e13821204547094e078daa0d32106c20d03f207ec703420d9c8e0834706534580921a4434780ad027a00ea6e3c72f0e6a371a9a0c23302994cde0f38de8a663344466e8caf089a2c02688d33108a6)))) (q (q (ReplayFast.packedGroup 6 0x1a4434780ad1b4600ec723813128c90e0e74e8a0d1bce044c7138ea50a260b4474482bb0086015c02687210e1e3a348f0921b066a26fc5d48da31c8e061c1c14ce58aaa135a5d4cde71b062b7a574c3090f361ea42034a0dab9615dc75042d19d4a0b4474782c1101e3a74289868b0d221a3c9c58e9f033226bc9c093c9063e48741638de71d260bf426b93e71cbe044c2aa8e9b03ca01548ef49afa3c20d32168cea5101e3a743458691059a53a4a99828b07660f24713938b1d3e064c75082d10aee572a168c0411d260bf428987210e1e379c19b811303da506c9ca82d11d1500ae01589af001653f428f868d0b124854347868b2c2e2cc4795858d1e4926be015800b101e002c06f87170e3e1b144d7481b90ba206a4d7c5a91649247e2c186988c573cb43008e588b7717442fb402b801618ac01585bb1d422076345868f2a7116ee72f804f01be1c5c38f868b0d1e379c01f8d83020e07949c58ea11d263a7c97c86c5257a480c74e85a91d36135cb0b8e8f0b1a155475281990b7500ae015891e8d8b1a2c9f3402b81be002c38b871f0d1a134c01585ab242900ae315800b09a61b14345868f141a4e2ca9c8e81103a1554015481d8f4e1e6c30b881d1e3e3c844d791a522b52076794821506162074466915b1e59283633a8e811c7e078c24f8f02935f04349f095ab03ee42bc72c46c589a61a2c34786c52a723ca2362c68d0b1248542c686990aee3c8a34cc68b0d1e135a269c68b0d1e147c269462b81be002c38b871f0d1a18ac34c891f014e1b142d59215016e1e6c48f80170f4e1a3400587170e3e037c05386c50b564854310886f009a26bc346800b242a4e2c41349b39e46181472c49af8e2e1c7c06f85ab143238fc7948e59043624745d48831044a4aac40c8f0f19ca459c491c4650d35247e005867522a253f247fc7b1123d209e41385fd0bfe394a413cf210c0a395a0cec19d2bb11a66315804f01be002c3cd87170e3e1e9c345868d1c4e010441385ab1d3a4854086858f1d3647cc9c58e9f0c2e064c2fe8d4d1a9e355439a87b1269224ec47c86990daa1b64967486f8d161a3c053857726c2546200bc0590286005a413d2f91d41203e28f94fc8daf1a2c34796168b771a2c3468d651ac21b5436c85ba8c57002c0b6c13d29fa02440af40b78b1e164c78f402b8d1e002c34584d68027146c681400b9e3602dc00586711e2d002e00580131ced002e0058e372a9607fc0158e5102da20ac42086711e2e045c126402b801600ac71b461180ae4dd224bc13b248d12261d991d2890b1e6c3d49384876f00bca2d437f811e5062163c057268909d6346868f24c105b609c93a902d500ae0c4954b1ca1004e08b800b1c6e04f4ac18f19032e00ac126884510fa05b41d980132baa3b9a0b6c00b02c638da015c00b1c6e012410282091ca2386c02c8da28027065c20582c11b723c72005c16d1dce0644009802b1db60b1c6fb827506fe3a6408a800b1e16082c117c6110499002e009800b06fe3a640f48ef500563b6c08a816d1dce54a41638df7032208bc47f81310286394410293a9241108be0158edb06fe3a6408a816d1dce004c0059529032207dc117824d1ca2210409993a9105656da1bfc6751e350b1e009800b1e36079c05bc6751d3100ae009800b005637dc0f381ed1d32126c77a402b894e004c0058e992a5207a4b8b8ef4802705b4773814f057a0ae476d93811d61002e0098f1702da3b9c0c8800b1ca204cc05b8df704ea05540158119199a3b6a13ac16d1dce1a2c34883b3077a0eec7588ef506520a3a05bc00b1ca204cc0098f1702da3b9c0c8868b022600ac0aa83b3077a5444758402b8266014478b816d1dce0644020868d0d1e207c412882b100614042828f152c5e13ea005c16d1dce0644015887f00163ac41de840c802f1a4434780471a6d002e0098f17076e0104163816d1dce06440058e1b009e1ff4958802b104a01640a787170e421a2c348868f00964e0476d8017076605540988011026a00ec73b80a71bee031c17e919f23fa3c74762836b0eda0d04574401782da053c9c08edb009e3b9c0c880410d161a441f09503051e3b1478e82fd06fd002e0098f17076e00ac41282c700b205b4773819100821a2c34884851db6002c758804b1b4639dc09a815507660eec1f09503051e3bd47628f1d05fa0ca49ca8df7256202da005c02b104a121476d80131e2e0edc163805902da3b9c0c88041077a50f40aa8e770016005c6d187fd008e21346fb830504e912160b68ee7029e4e04758943d1cee08b491390ac876f046408b8edb094e3a62015c0131e2e213c0158119021a283476d8e1b1d8a0c2616282d186ae2432015c04100263c5c163816d1dce064440180531d8a002c0b68ee70d1600ac1f08eb1077a2562163c5010a2214149c18f1880570ecca294013802639dc09a816d1dce00ac1d982c728a500ae0098e77026a05b47738191005605544138881058e102a05bc09b0222031a015c0131cee05b477382c70322053c020879b0f4e1ea43d0868b0d1a1a443478793077a0eec7588ef500964e04146950300560a3c1f083291db6024c78e82fd1d8a37dc08880532aa6202c400943725c63c54a8a80b6802705b477380131d320b441dd849f1de90b460b6814f0f521e4c1688df7076e3ac41ee84851dea) (ReplayFast.packedGroup 6 0x137a015c115022e384c6c18edd014a0f5476f400b80164e2c005868b0d1e585c00581fb0d161a3ca9c802a81931a2c3488e2b27924b6a015c02b02da032410982bb07060ab415f830b166254ac18f93371c510c2e390868b0e1e1a4475491f529d1084e0b680c900e201b4156838303f600ac34586911c86084ca74828b07660f2417e8f0903d21874701941b2b9d0b4608f8302842701b4015800b25b6340c75d83e7067a0adc1f58f131dc2397410183092ada388c418841510323a14072886f1c0505b60648383001607ec97c802b0d161a3ca9c9533034a4f9c96d941907d6084c1688e0302da1212168d53325b60fac03682bb1bd20c2c7248e6303ba5132109cf2f05763ada064c383001607ec97c932900561a2c34780c91e4e0b44a9c81a51bfa506473f82132a96395a168c0c909a63c84015800b03f64be479381171e5e1a2c34795631c7a0104a1b884509ae15dc48f8dfc8193002c345868f19ca002c0fd92f900561b640fd800b25f24ca41c1862b09a60324404802b032e10244b8881d05a225443fe80772562233440785bf1c72575473c45bfa5f22cf40d286c5283216fc3b684a31ccd2cf62c58e3a92a32024015819708120b4403b88cd12a1207640e800a92e307ec00592f926520e0c31584d3101200ac0cb868b0d1e010403b8801119a211448f953912a3002c97c8dfb0b7e1db42518dec923f00ac0f3824e8193202401581970812002c97c804d0d161a3ca7e84d700fe02442bb953b05a21ff403b92b1119a16e478f8dfb101e1b1473d81e7019205048eb8e1d0c02368c72a480f83ba5792168c041008600fc1688de0901335341f5950a8d33076c34c46d9820a2834a9d80a52a3118ae005868b27ce00ac00581fb25f23cac08b819726521a2c3478f2500aa1874701803f02da1ff403b880125622334422824703ee53f426b808d0aaa03240a085b9012e388c2c480fc8c3b002c40e81fa8707002c0fd868b0d1e18ac1c1861d2a72380a34cc1352ac1187600581fb0c560e0c0158d3725f24ca4345868f09ae4f9c2aa85771bf237f46fd8055022e193c30e954b1bc2010436c461d9bf201546fe879b0f4e18746f1860114ae2542315c79b0e421ea4345870f0d1a1a44156862b057e0b0415d82b51d9e3aac75f828b063e4e04aa595728c573bb415e82b91dc23aec9c0954b19990e0e0158d37001607ec97c9329070605b4015810f007e002c34593e723f63c920b6c02b0016079c0ee8e4302da3a121c1c02b021e00fc69b800b03f64be4994868b0d1e1a643158e3d29fa135c9f380910aaa3c84a0c94371cfe202c0ee83828c5700ac087803f00161a2c31581dd27ce4be4345868f29fa135c04885550c9e1b1436c80552a16552c71c46d98d161a3403b8951119a16fc2dc86d90ca636d236cc6d50ca636ca362ce3b283239ea315c62b00551a66015810f007e34dc00581fb25f24ca40f3862b92e24aea269c6c5001507ee005880f03f5033640480cc897f0b5493e43838192050404d8e1f058e39fa185d53325b63acc30083eb1c910b466f495331bdd07ee005868b0d1e1c3c0fd871f1f4d07ee015800b09a607ec08b8f2883f70e0c79882d10d16002c3d3830b27ce00acab184d307064ca43cd8f2d1c7e3c8c020805503f63a0400b861d0c5612fa0fdc68b00160c2c9f38f2300aa38fc0208f2d09a63ca416886990aaa00acab1838326521b640fd8e2128ae50dc8aa82b51dd60fac76541fb83f6247a25fc68b0d1a2cf425f8b3a8db33964315944c85a3002c185838309a600ac1688e8103b638fa25fc6d912a10b467948e3f03d23c0cb8b82d0861712fca0c84bf02ca2ea401583cb06163a040ef8f0286170e0ca9a8ba92a660e0c598830a892f016424b430b8016134c994802b009a1a443478f2f1bee065c02c813b061600ec0528e229753002c2698383265200ac026868b0d1a1a443478d371c363864598805902763a1401d80a51c462ea4185833d27923b84a488d909c3700ac00584d307063a040ef8f291e0612741684e19aa6a2cc46fbc02b00161a3472e8485289a17ec90044bf897e002a6ebc24f1137226c1be4d83822a043c6f64d4f832e062472b4d4d80aa014c7634d37832e0654774430b809e00ac005868d03f62ea4123833d1082211c40993e10b124854681880300863ad41858eb29a070ab448692da975307ecb248ed4941b045caba491f8b1a4b42489c7170e3e16949ee44859d0a3cac72e84852c411b5e3cd87a90d1a1a4415583610801121679795771e490b46937834c8057002c168802b0dae1c5c38f868b090a19f4489871f0e1e4fe448f44858456089c24249af861255a236bc67505a100ae1c182d10056002c36b8e051c461ea43c9849f094a38641ed8e150776333a36bce211c461a2c347953927de377c7048b3103ca127c70c43838dae002a168c02b00161a2c3478e0d2c2e203c4d783831d3a015c02686910d1e0b440898de7014a00ec09d89bf89463332168c2d106120e0c74580531d4a3a742898e890576010c4df87ff10ba3a2c75282bb0d164f9c97693d6937f4e2c74f818d2a96391a1c1cea51d3a144c7138a0d1bce044c1c189bf0322064c74795791d3d26fe1688e8906123a2c12d80531d4a0aec021804d0d161a3c3fe92b1137e397c672961a937f0c24745811f00ae)) (q (ReplayFast.packedGroup 6 0x3a9402f806d008a3a2c976825b003a1fbc45988572862038c14a4155800200ac0ba81551d3905d600081050375028e0008105014605d474e81bb821a04647068e8d06062ba20bac02b014600040aaced71d41028e0158001001612ec3458691014605540378e0d02163a349e4830b1566397c106868b046e2f5a0aac0a3000200ac0a2c02f07aa3a82051c0011cbe04e401587a70f521a2c34880a19d3a043408c8e0d1d1a029403793f12792053417e80a100023a241848e8b04b601ac036810507664f2ca28884a81432cbc666406f808e1a443478610805700ac000806f014219e43358ea08143044c000867b1d3901be3cd87a70c3600ac00080a3014205140aa806f1c8e19cc72c41559d3e19cc7964145801612ec38f870f0ce21612037c111020e0004035806f00161a2c346867d1c1a3a3474d830b061212ac30092ed09c6347c6cd88a90986235431440a1814600ac08881070226000400584bb0e2e1c7c38785811d3a395470e8edd1e4e0c24ab485a500de041405092fd1cf5028e0158111020e044c000806f001612ec38f870f04ea160474e8e551c3a3b7479385ff135e028473d82c7028a38ea050c5ff00161a2c09c8211258e2f0c2618b9c805700ac6fd81191bda00042538de6805700046f386731bfd0006037800b021e042401580012a76377c18583091c0637ac0508df909561adc0518de302aa379409c81f902ea138ca21950e82eb02843028df882ab002c0508df909560b1c6f082050c0a0356a6f891c8147043c000802b2a760c2c70181091bbe0c246f580a11bf21adc06a80571b46028a06ac00b0d161a34025815514fd028e000810f005604246ef83091bd654ec1858e03014237e435b805700161e6c3d387210f521a2c3468de5014601240cd80d51be610f4682841d1bea08cca09861719a607fc1658bd302ab1a546f440d58146012424b8001021e00ac0848ddf061237aca9d830b1c0602846fc86b700160c7c6f486950906379439087a90d161a346fa843f03fa34145e980f312463232051c10f0002379401581091bbe0c246f5953b0616380c0508df90d6e015c082800b0d161a34051831f1bd21a5406a8a7f0812491c6fa81fd02f62f4a06ac001021e00ac0848ddf061237ac6f4825b001654ec1858e031bc204d40ed80a11bf21adc255805f00de011404b80d51bea07f400e87f3116620e4a1884e30ca606f206ac00b0616380c6f486951bc21ea4345879304660fa46f783dd03fe0ef45c140a39bca37840ed83091bd60c2c70187210f521e4c6f9843d01aa028c6fa823307d24e041ec8e3103fe2ada051c68d083a07f46828ab90d6e03d40518df881ab0c246f5830b1c06015c34684091bea10740fe895d1a0a2ae492386b702fa09d46fc40018056045c082868b0d22011c9e48001141a035475a8057014a0c2477d8ec902aa06ec73d8175092e102471d8f0d077e07f486841bb8d221a2c9e48eb529ca38eca1382fd228d05d608b80010056002c348868b27923ad40ba86951e5628341848057008e029492381050f361e9c3d4814d080e0b4c023879b0f4e1a34347835b12261aa48f281a70c35055608b80010d2200ac34593c91d6a28341848ec904b6015c02380a5248e04c406a806b00da0414425884f104a0554a288e5482ab3bec023815482eb045c348802b0d164f240008eb5141a0c24764825b00ae011c05292470262035477d806b02ea212c4278825037639540aac017092e54f471d83bf02a906ee035806d020a51420bac25b00da09dc17e94c882db096c036958a8003042400086711c4103fe0eb8ccc81431674051400180023b5c02b8017008e0294923813101423964102816c81431e6c00b802b0f52029418492890462101a000c057008e0294923802b06120c2c348868b2792017c08287a903f6000494480ff067a249c05080a302f604c4005871f0f4e1a347228e491c96394c99583d504b612aca128d050c9606ec42b40a38d1a1a3c1b740a180560294082800101fe0cf40fd8057008e491c098830906161a4434593c900d601b472e8ecd1d0a3aec24b8e4303b60e0c0aa881f10aa132a000c1fb00ae011c0529247026200ac184830b0d221a2c9e4805f00d601bc03681050016011434085890b3a05d47928e5d1d9a3a1475d8ddd0956125c20481ff04b6390c78981db0d361f9c3f4838302aa207c41288a9106e1fb442784df01460284000957f0c06195447b8697037e108440343839c861a4434593c91d760efca7b84951e1105d6348802b0d164f2405281fb0b121674082838303fe05d21c1c30900161c843d4868d1cca398c7228e792862096c20486b7116210fc7398d0510ba1a6c232942482eb1a44015868b279202940fd85890b3a1ea43c9879b0f4e4924184806d020a002c25d83c908120e0c34d80fb067a05d467992d328621adc2cb41758b3a015c02380a5248e1e6c3d3868b179a19545e1861702ea1704669838527611026119835b01f50f261ea8e588707029402b8047248e09040bd82388377002c022868b0d1a096c34a87ef037636ba185c5270de507ee01580a500ae011c92386910d164f2409883d503f5084e25584de83f700ac184806b00da041475c8ecb1d02096c0fc816d01fe0cf442d816882db059c035806f001616242ce89b31e4605ac2558831115a) (q (ReplayFast.packedGroup 6 0xc0c240818104962f7412b823906460762192cbdd03b10c8e0c08025062f012c026922109f258e43cb83170cda4a5a18bd4350e261acc37b430383ae025401e802b17ba1204ade95bf01f2472405081d884971f340c0861b2d1a1eacb1c402b83ae025401e802b04960c0c01283231426195432f8a0313f64bfc18b84fa8647075c04a803d0056092c1818025064651e427b83250de20e041c183850cbe288c36a8a24870b2a7436a8a9687070e0c5178a9714f61374327919487071edc023804d0cbe286c5118a250a8a193c3a985850e8a28b44db970f24760c147df4381950e197c50f4323ab4200f2181ca0106060c5e37b94348607294c5268a65004a13ec52787530de21b54181854113e50c0e5298047009a0c9450b8a490a8a193cb3b858513de1d1452f89bb247e16448ca424b805600f40eb8095009601341258a010e821abc37a80252b4251e2125c1d7012a00ac01e8481004a2aa432a865f04961d84154947926fa03e438a94b12b2a280c3ca97308497012c02686f504961abc3a089fa805700f424081d7012a0094025804d00560c8c18180f90a9627cc154937d06ce0b6438a82e906e65114550931d127625bc4e189e310c6114caf7430394b2009427b94790aaa01241818a2f152e13742e68a9d062e16cc84185ef0c6a463a181c65f144628b498e89392cde0e4cb4989eb072a0c0c4ea432386460c9453d8a490cbe286a192c3250caa194c517432587022992191c48101f20c945328a5f0f66092ca1a82a90da60d9c1918a52864b2aa407c84810caa29e43d9824b286a0aa4369836714de0c8e1b9878c84970094025804d13e61c4c37a86ae805700f424081d7012a009412584fb00560c94191876301f25c0c805836d0a5a0dcc1c1865514d229b43a9876714dd0e0e2d385b1149a293c26187370f6e23ec36a8a5286470c940eb8095007a092c015832314920e0632c8a16864b075c04a803d0496009427d92ff064629342618a4f149a285c2aa804d0b9a1bc452985b30ab90c8e0eb8095007a092c015802509f6013432f85d11446287c26187b7144a1bc436a91870bfa4b5a015c02509f6299454b8a85098600ac53d92ff145e137418bca2f0aaa01342e68a9d0b664612015c7b70e6e130c2998653145e03e42d385b100562a72125c481004a50d43b086ef055251e419180f911c64b0c1b3403d83ae02544d0831703ae0254ade95bf064a00f407e838128d6092c4fd866514250e061c086650cc229921c0ca2f0cc6285a125c24b0cca28a21adc3950f761cec997424b8d360d541258ab086ab1f3409b83a10f15092e4ba804913d234d46c28453126624f48e6883d04964a144fc81b32d564d72125c1b103a207bc23d820904163f2a01ed5bf2b7a075c04a8317064a00f43b1854b06b60d543e685df2366092c0d881d112ea1a6c4a78ab12b1246ec3d9873b088204dc3ee89e91a6a24f4136883d150e07cc8f780c5138d0d561ad95bf03ae0254192818306aa2aa21adc1d7012a0c5c1ad8a130cc6092c500435b808e01342fc43558cc625941aa835b13760ba45298a5f0e9a1cbc3d992230fb60a7449d8a4f13de23bcacc435b92ca031452f8047275a1154487893d13de20f4942847b03623d8410281f086ab198c10b820b08ce27bca4d93692b1226ec4ec844110d2297a125c3170a961d8cadf95bd03ae02541928049008e51ac2ef91b324ce46dc0d881d12b1211ec1aa835b12e6092c105845926d2271444589e6849725cc3e68049008e0e042618a832ca647bc4f3824b13890e064b98049008e013400590791f624f0c0a980c5026e1164600435b83ae025418b83252b7e56f48d981d112de562422087b3236e1f34a359267236606c41aa873b0fba24f441e847b00920d6c0f781f30482082410591271f96156c83d866b0b3a52aa1add46b24ce46cc0d883552b12054c1ad845713bd0d6e0a984410f661cec3ee893d107a46cc0d8835b018a07c4105830b06990d6e22c936913610d56ac48441141e281c4af939306aa054c22b89d286ab24cc49e919b107a5b6a192c1d71482025218bc1d7012a29d418b865d15510c7e33d90ee862f075c4d0809486171cbc3ed430987420c0e2098b50846b119c1ca84472635075e0eb8aac8467016c02c87ab0f3a101a0fdc05b00ae1c9c38d837083af016c02b805903ae07ec118848106ce0ff4250823c846308c44c8865f131108c63318665143107ee02e805b00b21f3431087ab0bbe101c24081fb0cba199450e41fb931219644c941d780ba016c02b876323a2152c80583710902269432e8a76837f047cb074175824205d20dec89b049906ee0e183b1111105d628c859d0b99055609085190b3a561427c4145a8425014a1e40ff86820df2071c76d0a260e02051d3c1026e0f3a050d1b70302522407c921e80bf0c5c9a1402b8daa23ea00ec001003a391c3cd87a9094a15e200ec02b003a1e6c3d485788057129400ec02b00021e9c3d4868b0d22055472f8139014200040aa8e5f0272028c01581450002397c0158047020a1a2c348806f1c1a042c04f8e8d27920c2c744805f003a017413a851901fe542202fc6910d164f2400584bb06162acc72f806f041a011c38b868d0d1e016c6b3835500764a1411a8b91158a11340db8e93179a0c942b992a2803b002c0008e9b0956) (ReplayFast.packedGroup 6 0x159445a88bf11762384433893b12de4b54220877b0f6a18f44ee81b10746574c21e89bd05b20bcc1878375139525764af895c92df1f744b2c7b31475257e226896a92bb2a24397803f008625744e5895f137a258e16f831310c624ec9d58a3a92bf2a5432e847913312576397895b88662a524abc45512d52556107818b0fce57748f5401f803e334a4a8c01f1b450cee00f833a84a7007c129494f803e5512323c01f0c8d1c1600f87049287007c5bc4377803e0dda49ac01f1b39249e00f96dc899b007c2664923803e493248fc01f26ed12be00f84ae923b007c8e74915803e525a489c01f2d6923ee00f92fa874f007c1d348e3803e52da456c01f2ad5226e00f952c9117007cb0e4889803e52ca443c01f24e5172e00f85ca90ef007caf943a5803e0e923e0c01f0f8121be00f91689047007c4114811803e2042434c01f12691f8e00f87e290b7007ca75484f803e4f4a41cc01f25b120de00f91a0871b007c1c64549803e152240fc01f249d150e00f8542903b007c923480f803e250a406c01f23d9202600f91e48077007c01d4095803e0252403c7d90fae07523fdc46f03a10bbe19b82ef05da07423f9c01f12291fa62f285df09fd149600f852525291f9e0c581688dbf144436f46c5826e1b123dfc7d30ff51ede0218a428f472cb400542f781660bda3c6c7a3014512ce3ec935087171c6c25940ed871603b23c5c7b510ed170e2a085c287831eec1e044d78242135a109c50304251e160ed9352837f0d5c0df438388f60e0a265c2af09951dce3a6971e81cb041c07243ad875a5a023b8c13726b518be09b862e8bd704dc2f543d9826e0f621efc13707bd0f6e09b83da8ecf04dc3df4737844652ea37bc137283d0e2623a8389053e0d9a29bc7850a6d1bce000955c8de30ba4b5746d985d25542362c3a12a991ade15b958e8d371f2ca6a46978f9e5972340c13723710f061ca83c08c971ed499c462b8e26555a314c18d23fd1886398963c8c3b007c29482d3255d1376a1992b509b918461e997128c0716fc2fcc6c9096916fe09b95908b430c848a344858ab612122cbc45508a22c022c2d1bb2c75108e3fb8887072a51fc37f84228aff101c1ff814729a115e600f81cf0e36152cb4245678366159a2b9c2070432429207fc2b1262203fa28cd29d296a1514a35932d2536146428d91f10af619fc3a281588abb170497485a7247250fa17bc01f05ee20321eec13707b9156600f921724d913de16687ad0d4a1bda26fc03f02261ffa26ec209048d135e2ce80fc89a7023404586f488ff03e43b1847f263112ae3e18db489431ecc6be44978f6a32da24ad4b52b951216087880e8147069c05144838fae1a2c3a095f528de2a6a20ec73305b60dd41864415806600dc0ec4409831a05aa1eac48d26990ed600f805925910e163d993072a9d0c26431893b0fc1021e393858081071ed4912401f803e2aa2040c72f2d31013610382192131012e0f381db1ed5012682e8f9703ce441a00fc01f1541011e1df83bd1f39009609b91be80470e549f9401f89060c2420e83090092020c1a6874d092e0dd491d86d300464bbc043801f004a29a44cb865507090096025804d2c85007e0438049009a011c1a6872f0e9a125c1ba8083244a24ec47787750b6215fc0128081003e07dc33280fb0cba52c450d4087892e0d343a683750092020c184864f010d008e1a6874d092e0dd402480830612021c011864f13b5008e18480250caa27640118414810f1cbc023804d0af616842d88775122e1fdca4e9228810b111c21940838f5e1ecc3d883d5147101261a683090906121423484950f661f440128083010201240258085010e12ac250898313a6526c5ee89b507222804204837512b646c43e285d120b638b48268939093224941da90588957107418444a1869a0c242418495263a24ec47788630e5e1d343e88025010602040268085010e1284a4d839112aa0b6c1ba895b0eea0c442ac855b1db223da250c34d0612120c24a931d1276218c0418081010a021c250949b13620b6c1ba895b2bdd12861a683090906125498e893b10c65b9c24bc3092936270a24ac04b13fa41bca4d89d71372258c8d8945d2dcd12165208a0b061212141a6872f004a4c7449987db233648dc54687c514b2008c4d0865d0cca29d4b828a28890b1ecc52043098612120e01289ce86130d34397830913ee11942199397089a255a219c46505c610ca210c44b21011076024804b026e115c8df44158cba25f2204c95f02a6274a1eac04b009a1d0435943c98e9a1dc21c2cbdd14990e0e17992850752499c15487cb26fa46621c0c683256d0c968238f8503c24322191c72f0fc10c5e1088fd4860743d41df910e849743ec89f86952261075e8249669219502867a6904103ba40ba01ec19520d100ae86485ef2051009604280830102021c0eb80950056291c125802b007a075c04a80a1004a28dc32a8a32804b03e4240802511ea4bfc2d884fb0f9650d415486d326fa0d9c16c82e905e60dccb6189ed13ae26e451e839508861d3439987732a8658d448b40a1807a092c07c848103ae0254ade95bf23920284192424b8056075c04a8303285e075c04a8025007a0c8c0c0831704950c8e181802b03ae025450a865f14650c0e01581d7148e0252015c03d03ae0254ade95bf0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53440e4a0d83fe2832509d10b0eda450a507c2091fa52836102909093ef011408b89f693b704544ed49f593ea41124e7c9cf13b5282e0ff908a940f04546eb4a05856e0af487a49cf8232273a501c2bf056e0af44fd914e940327ec4fc49fd8d221eb24fdc2ad29b621ea4fcc2b90582452a4fbc50b257527d681e876d209527be881876d223127b642682788777016c162809486070c0c1dd83bd21ed228e16088a2807b268401e49eba0f6080c81046e18dc21b746e1496580ae25924f4c05b0129279e4f3810f022e3e624f3cf7b022644224f1c54923a1041e4f189e7020d277e4ef8ffe93cf044c0868f34820f3e0c0838ffe93c7043c08b81091e7d278610d90a493bf15cc89449dd80ae046c04a49dba7c64f7c80740d98a3e03624eccff50436426206cc12701b1275e822902104023f324eac0f1025d274e3b09656938b02c401d436b831e2712058c2f501620daa4e7c10b1ffd145e02e8517012909160c782449397045408c913e938f013c7f049c58326061c85349558312065c81140d9ab7a0362451c5152a8d209619f83431f891a6609c8954898b126495c400f831e512434c8825001e228c26249c38f4a1e6420045818e1e1c7c2c049c19f0a079486449bd80a6013c7f9487b90f626f415f82b122b126f643d9153056a457a43dc2b305820af48ab48798572512c43c887b10562134ab3816891f70ea447d49bb959603145b74885814207ac442486783c607947a340a19ede028218bc1ff0033006410a831680333fac10d908880234afc2f780110032219a4dcc22d10720d9a4dbc1d91b9200ea4dad3bb09d60a9c04a86cd05aa0ffa3ddc7bb274d26ce09b868d0f96508a4d8c2e9135f1a2c3a1872888430b7c21044358e7a10d24d2c5052b8d26860c98197033240fa4ccc02f02f603ea4cbc57728191a9e28596450b71150e130835900b6148c35391fd062a150cadd4983828653424bed471295d25d63e7969e92e7023cb6c4971a062430c0f38f7092df438c872855b1ee125b655b8b010cca2bca4b5c1e103ba410a4b2c11f0129258e02c805b07f908fea5c823f0472047404a45c780b60b2404a45c58b8e171404a45af8e261c3402b805d0b5d257e561865d0cca2c8248cc6550cb22c7a476c8ed1f02446c0f6904291db24640f488ec92bb0234049839092b70114021803f1f19255e88890f9077a410a4a6cc4508d22df2490c44500452466992906c922347f41ee42738daa09ca21cc3b1038610e247ec14307f923b682181eb1e9d23760f68f7c91b70b6c49047018f760e5438043718ec20bcc23d82a9250a0e0ca3080ad06e1235616782d507b922fe4f984810e4e1524151937c87030e541c0475d85521d72272c7530e9a324a175c2eb09c922d601f81111005224602892870a0e4c02445c73111de580c47b4423888e108a433d5e70ab651022bcc2f3250a11ec0fd85788d3b1f143e1869c8f630e841ec477b8082063c08a87f481c70afc07140e98b1e03a2072c1072c9203923aec75f27b613c407c848106e20bd417884af007605ecb1c474596aa2c945a0926715d51a765ed825d1b3d17de9f3855c8ac30b0cb26425191e2094407a84ae86ef34c4257401f8f72495c16482a709ea1f2c3af965706ee185cb7b817f0342152400f85ae8a6712040c086ef05521d849d284f3095e03ccb5f43098e76115418491aa89ab0dd4acb44838fa65ab21e1c0db01ba00bc9cc430f8f6a14ca176c0a703a101a628f85cc80cf24e43ee40638e6a0f0c9704007807e011429787310b661582002c2d905da2a9c51f8a9f0f66120c3d987530f86295c002806300ca01a403384d514e651ac504873b25aa5c9c49d89330c5a22ec482919b11ba235446d830f10ba224400386690d7e1e4414942ed85da289c32f8aa685db28fc54f82ed14e61ecc26a8483919e24e4912834c85db2a7c1768a810bee28242e08741147e17ec32789192402120cb128aa72cee27344b6894113e917de51f85658f66159446789108acb011402085ba8a67010c02084472d9d0bb654f873505da23b449c92e1153e1cd417688fd10ce23b449c85331382526c4fa844d12d914ce54f803f008646c44f08533062611544b6453385be0b6c4fa936913990b6616c8a9289ab174cb2342d985b226f439e896b08aa00fc02189650fba24ec431831305b6272c16f8d05127a20f4020965103e50f0e96582ec85b325aca4d8d0505b2010c022804109aa29f4a4189dd0f6a0e541e142d9952a14cc502873b0aca0b6451089cb0eba196453591c31a0a0b8c232895f210114ce16c8765152a1d142b2894d008a002c2998a6b0fae151432793cd111515964cc82d91442199454a453385b21964510430f807e0114af642ed808601143d8869c85b32a2416c82ed061d0b664b58533140a0b64535872f007e011402087e1127224f4467883d03e606c49f68a3b0b9e1ecc2fb42ed8a66281416c8a6b00860114220895f1a0a0bb44b5845313ba13541d18a7d24d21d0ca4345338a6634144af8045001614cc682895d14d61f5c3978565137a51b44ad89ca8acb00fc021844b12c514ce2b28533127625944ab92288a67259443188f90a821cbc022800b00861a7453e87410966272c2998565a93626f2299c03f00865b8a187c95713790b664ae8d050e5e00fc02180450a66) (ReplayFast.packedGroup 6 0x234b844be185520ff2412c82517c106be0d7809499cb04dca114c99895e529a63dc37518f5228e0cc88a298bb104c3624c59882612a255acab508d22baa5fbc03123f12bc620c841701292bb622a8bf68897112c2288af090a7214c5cb846918b9214e23388528fab2bb4b7a8c5c87031f541c04b45993611946864a058096281415e8a7894d33a8c0ee8e00946f29a4854483f946e400a412c83f08ce31621a1c825067e0d0c79b4825968a3cf21a0c82520ae0d047e54a5f94be326410181f921cd326684981fd21692e4e5c9910b02223e1a5c9c115021e3e6a5bac05700ba169a49fc2a7007520fe5c9846516e90dde1bb8400907700c4a82470b872a07bc41d883f239a24fc3854c5988d231625f0cd0b17c2118c64c4cb7996e577a2f8c72f0be20c8a44cc2151ff5035628280d48cd3093444c8668941f1b0c3b243178c9a15444894019862e00641028a0e90f721ec73082151c1d21ee0ff82091c150aee15d82c110f60f848a249ad99ca398410b8e96933726b4b94899a9a9b050c9d948fd91fa074269bc4af0801137608b84dc8aff1eac2bf4943928650d269ad09b2bc500f60c7803c862f06c418b40e9821a03a226ac73309a9146632785189a070abc9eb42fb815e0bea2c3c1870b0d2ae60918ab89553052455449f9857a27e24aac18f12a933ce15791f68f1b1e743c6495180ae25422acc9630ab114de3c1853690ef193c43b426d80c609b207fc05301fd0a76233829c913711ec44d48878902221a071c11901c508d63da8234923f04dc48f49278f92249a672c1ff041639d266acea303fe3a0a5c8ce4117223a8a669c20904164052026d00d009a3f5c1018ff4996f08141048fe6992707746ff4c8dabf6441a61bc23d0bd2050c01d4c35822a045c8b84c158fc21eccb594bff890e49725eec4770479280638f87170b5527ee4fd8a008007000ca874b4586823e4a59cc7a50f52028a590c5130dc9281650290f30572440a17dc35f05f524665a289191642197c59c4b45968a2d3c3298b2897af53045eb86590caa354a5ebcd5b0cbe36523c3d5cb0f0e4fc25bccb7921d91c36386871506d12f36257967e975342f4866876d218d2e460ed8e8293df27bc8894ab1825e2ac2506cb91141a41240ef9036941b2e440f48a0c972341d489181db21c12e0e78281df1d052de686b876d21e12dc6248896307192d9e8a38a42877341d483583b920a12d460c7906a884b10e421281608dab1b5461a4b3d967a07fc1029092967b432c10890a8965b3da41088f5c964f09a420e4af382424c5a574d5411a5d2ae6a8b945a950f2a1c8c84a899512583255bc72f0e622c6a4d2c58b134927664ec82052b992aceaef820514d12a1e2c9901894f329e40ee81db1e9528e651c9033150e431a51cca39150e07747a94a3994724112505ca0b22112ac6a808094955b34145ff8bef272e30da4fbc00b257627dc2818f1e9553029c21781d0954346040f49084951b2a348944a9d97162d942258b7c8097012c8d4420d841a477250ac05728de029450a49db83c2078c7d649cf93b6273a54bc5b3164d29b6a9b838d2b3929ae5368a6b224522160ee8fba83af22140eb4a95aa4e38ea549c35707f92a367d981e720f529ee5468a7b1e9207ac82d4a8da20a3dec0f6903c8dab1b5456e4a89841208147f44a85a3aa492a53dc1e703d23e5253ac9e11491021e38a808694db29b47d681dd21c129b60ef8a6c90cf29d443389f494ef2a14885491192225b0a520ca77148129ce5398a892071012e53d804b03ba3d22544c1e71ef12a1e0ed81e71ee528de51b8fd0950b3e6c0f390608afb1c3c38f857c949329248924a838d3245aa540c3a107b529fea65933307fd28563d487a7142928360f190ca8ad315a42d549c780a2271a501c08d011218d24f0ca0d13c2280a53ed06703ce3e7a505cf9903ce417a501c205141528065008a03228a0aec8af4a13942644f2442d2df206e07747ab486783da3e0a050c8850142219cb44902894f7012c8154a799eda079c8164a77ab623ebc0f3907694eb07a40f58f5294e7076c0ee8f5894df1db450c46ab8e861aaa4b2c2d312c929b60f58f7694d73e1c0f290ca94d33d940f39024819b03349064a6596be2c342238afc94bf42a4896820f21952966400886d06fa0cfc1a18ff294a71c3c3908338866f1c3c3908336949f41c40ed90dc949b450c8c181e9210d2926882876d223d291e3898cd48a771c3429d4a43948e290c8244a47a14207ac0f48f56948757847c34a41a24a412c0f68f88947b412c7c481e1219928ee18c9358947307847c14a3783ce3d0a519c3a107b923ce3a688f28b5315242d44a2f8e265952516cb67088e2dc2181c303207640fc1dc9040943f287c8224a29841608248094a27a0be45741de9148944b1cbc3998c1494471cbca568a1a92af255c10f92dd1fe12886b8e8dd0943f444c1de90fa94371ed491449fd80aa014c0279008921b0104022803f1ea1098eb08826313f90f8e1f187ad0e4224324f3c9e71435271e02a89c6943b15242d24a01940628024f3c11513cd286e4f3811902223e0a50cd107043a4262506c1ff040a42524f0c76d141926161028e4e8433401410c90aa82a305445ea4219843244ba486c36d121926064f08ffe800f26040038984942f0af415890fe942b)) (q (ReplayFast.packedGroup 6 0x59c22683950a6e5a9464e4537836206dc6df83a7847205dc9f685e50a6d08ce3e58167089a08cc17282518e5e10cc640423385ce095c1a686550f8a1f2c0b3844d0e5e1d342198c87092e1f2c0b38c4d0a96113439787cb02ce11dc2f48395074e13c41288537036208cc63b45378ebe1f2c2f493ed04761eac2f380f501de26d401d43a78ebe59c42d286d30b62288a1c0c0ef01ea1f2c23b84f109d609445e682a101290b9e3e5847704ae17a41d096c32e6623c415382a10b8a05ec2a4893485cb31fc4a08d74846711346fa87070df5059e4e9875c81db1204b9887ab0bce17941198943117d030e0b38dab02ce030c6d440e1874e00c494e87a70f3a1e54a5a864f04ae11dc6e691cb0b9619fc50180e10c69030e0b380ed0c4e33d41a688f31b3e354c3e18685089a1cbc2198323127624cc45d890511de466cb9492590d261b7436d80051aee14dc1c085cf0baa175c94e8d21247a49c434b80c305ce0b9403587f12de11a4e49d88ef120a1f0c35c858b2dfd059e0b38dd901da059c1a68d0f1ade1a4c35ac6531b7d1a4e6e98d6f0d261b1435a893a8d8b5a8c6c746b588ee22ec48288df0eaa372c14893032d8631043ce923d253a34ea349c7c70d0a1cbc66d8d8f078317444ba43818f9e1ecc40287e482cf0f040b383808c0f197c6ac43818caa097e32f8d5a82cf03b41c0834d0cbe113439784330f8a095c23b85e91aca1a140028c6f1a8a1ecc2e887e51bea251c4ba893b12720e4c1cd841f1966218c48288d30826059c2fe8c15029e0f6c1ee845d04d23074186830906e621dc68b41679a8a174451587c52cfa246c14886d31c0e1b7436d83fd1ac20a4c0b3954b24ee215430389a107ba30743fa826906f60c32076c0ed04be189c6d546478cb23542313cd530c4b19646ca451998d2196463e425f9b5636a41a68cf50f96095c23b85e904be4a7432783a70a3252d43d58dcd23960a9c94685cb2c4e1b3a12fc44d0e5e10cc6bb87e5127623bc6a98d210b665bfc369825e8b6b1e2ca3e8ca281db11dc0764563a6ca336a207c44d0e5e48dc21989450fee2fb2061c72f0a5e16cc938923d0ac6030ca7740ed81da376407683c18cbe35b2076c0ed0782103c6768d0b0f96104c3628653088216d467f440f869a103c22686b50ca61f2c1d097332d86104c2da954b14f235fc6db8c3307ba1f94171837504d224ec43193728b6b095c2f487d70f965cccb6184131366552c15382a914f217941d38647123a08ec19193dd037e24ec02588ef0ce228e42d9876d18ca135460b440f889a35246b587cb07425cccb6184130fca552c1548a7912760f746388c1f10c62c9a1e0c3c1081e197c32a8ce6881f197c12b85e90f960e84b9996c30826552c15382a914f20f741d38c51180a09a466f82db06110f0620786550cbe35646a189410781103e226872f0866195432f83c11bee31aa1e0c2570bd21f2c1d097332d86104caa582a7055229e41ee83a717d609a462f830f85be0c22143cc09050e33e2076c0ed1a1e03b46b7834d19b6113424b9229127221d43a7872f0d6a0e5418786e90d26363c2e881530782363460a82b9155618943139219081e16d443f8a2311921b92374c44d245224e443a830f072a233c3a7872f1b1e17440a987bb0782363460a82b91556372c31286270d2a48642da8a2281db03b41c0c65f19d103b63e282570caa1f2c0768cc31c2631aca3c943513a6105437586e9110d03b612b85e907020d343e582570bd2113424b872f0e9a48a4219893b0cbe23bc6379479286a1bbcb4e948b0066153c36986e90a32203cb7f80db12e216c40768af0870311341a687cb0f8a125c397874d245210cc49d89390cbe23bc1c09479286a1bbc88e948b0066153c28e8971101d0e066338c6d188e17441c04e13889a2484219872f1989330e32a8cc328f250d4b4e911d17c200cc20a8d6708be474c8ec80a0998711343e28c6b124210cc39a8cc298d7197c6354ca188a611346504e0f88a6329e2268ca69c1717fc2fe90b69c0312ec4684dfda47a22ec49d832288fb11f44444dfb88c222260e594b9111137e616f91aa9bef1f2c15496c292eb1ed44ba4df58f9e1ecc2e888052d4529e622e86c4937356d4b3882a709e224724b8c96317c20aa40bb89b886ef29e41bb4885a27a2214876496baa7a3a4a3f2c44d0e5e1f9242dc97112d63e040ed8f4e8a8b1e9c3cd885a86ef40fc7be81e1217d0d0e2f4837686830d040f3834281c314843eb854501c25c5432092e5095d216e3d4885b249127e686d906d03c23e9215dc9f90576453c15b915e9be710fc22f4def8fae1c4c38d85452b5137b68608211213937ae2ff85fd214537a651690c3043a42226f2cff9042a43026f1c9631a6d37864aa836b208d377e19193931771377628e95930b8d0aee15f82ba8b03002c25d8580808f3d340238f8a953b26c417494ec901b147c99d43d1901a0f42221c44315390296052955f054600ea6ebc5a52416169a6e8c5230b8d342626b80331a1128b61088217213d110e516844308a22e5a6e4c41304fa1ec26e1c973095136d619084a89b5f1ed41ca86fa819b043c0664b0f961e2bfc2218ae285331e3c14c4da38e5e1ccc5714d9d96c6165c5724d9b888a33aa657cd11195e113466e4d918ec626c26c2d49b05d9360e093940c9acf) (q (ReplayFast.packedGroup 6 0x24e449d88ef10c61ed43e785890376584c1cc83970eae4d9c49d88ef10c624cc22987cf069a00145558c410e5e0b6c1ba96e5046613542d68775017a044c289853d084906ee2298dcf18721cbc977841d2dca13546e282691a661b4c3a086af1c02361a07cc4530ba6054c4688c1503de07cc0cb850d021e236207ac34d010e030c12b84730bd203e4a4d80f5061216246d58c81197a295c52d8c270e9a1ed43c58375247617c449d86d30a26218cb7382f9030a070a07cc47304ae17a40dd80f908fe597c15281c7186e13c44f140f5810e030ca4d80f4847f171450e41c38f96498cb3895b5071e13ac15081c302f608fa1c7c7cb2ce256d4278893e81eb1d7c2c480f5071e0e7a212c7f11d790e7e32a8c9c871f106c0fb86550ea21f2c3978cdb27aa3104229878b12160b6c1ba85f1127611b491d8863112e144cb73872d2d9103d6239888904ae17a43af8c87198e1e2c49d8863293630bcb7380f51a4d0e062ad81f28613114c22a8bfa834b46c450d8c2c81c34f149d18c12810f030ca7d80c301c259dca4d81a5010e0c241a286550a610d1666e844f18850c2622a8453180619645fc408781860384b3b81a50a6a0e3c21380c32cee11cc12b872f064624cc4708d530cb233046bd970711a214e425d81b124c608ec942924527ba20d404342f9864624ec4318375046610742f880c104de561a12fc45508a62ff20d2c25f1a9618946cc40e18186526c0d29369073e03841a284270702146432c8dad08aa30aa070c53501c20be432f8dc108aa30ca17ccd5d08aa306a070c49501c20c24635865f144a345460d87e128ba5b920d2c0c3293611cc12b848105f214dc21d80a1084a06946e1453784ae11cca4d96d511c6110429b85571b5a355c6d38cc11a4a30ac9208a1a8aaf0d143239285070114de12b84732daa238c12f85358caa194c6b74531997e113c61445199aaa115460c43459b2e308c22a8344892b181c6dd40e19916357c69580e11865120606181cb17ad109e3238da6871f4a7c6d64381944a0e046aa8c831a46038461443818fc224ec4318381190a3494b728c2a8703196428c8d132dca30621a2cd971a96308c68e8dfd1b25097e12f86b51abd0c266188c891aba038469442e5902603a20b3c167070108ce399837505b60c42076d6e710ca48f2070c5b311b5030e1198d0d018603840b380ec81c308cc172825701860384338963f236a475423b81c503921e746e685e90076472c2e240e18466038417241ada87e15ec90092e881eb52c497485c30689038612b80e081df1aa42d340e1846611dc070838f09290386061823301c211dc33f864f01ea03bc18481b1035a110464d82e3084e4a4c4a58da90da237621c7cb451bb106b61cd848081df11dc2c481f7011a022c04484d301de527ca0c8c3b002a13ec01c81ad2e020e3c24e91f914821abc5108dd4835b06c405c8a6d2a1a06b4184cc9b08ca37620d6c309088211740d68c9f190631e43808c4e86130e6c184844519b10c268b0917922ee45f488d876d0dbd06b6171844108ba109c4469293107a252c0f98c971b425a4207ac54b16ea1d7c18440e181ea14c45ba80e101ea280c336963f236a4754a0695830f561e74b8d8a430b4e08b426240f58a962dd43af87cb264e533c2d28177035a03d42788c99081d14c6337963f23aa088cb8d85a6892b08ec11c954b092a216a240d40d2a3623b220fc44508923002207c91d101d0e062408536868b13ac578838085cb36a46ec86551b7908ce1198d0f069a08cc17242e78f8a33d2172c0c304ae11dc17385e901da0d1417243a78f6633c21a2cd0501c20e9c1a28cf4874f11dc12b844108a632ac1cdc41309521ec454082cb2a9659341fe434599e2316c6708323127623e4431834519565b9460593030bd63404134966c868b0c8c49d890512661d3439787b3061617443e7815311a230542fe967d067e0d142f885570b590b9e12b872f01860b9c1d38453194a19542da8e0f127623bc1cd43a781860b9c24b82570e5e48a449d88ef07360b961728cf4873b1e5c1c9907d26a90e6e3af87cb08ee17a42a583a713721b4cb7f85b106131694a6784eb070203bc57841678f96059a172c65519f508ce061825708ee17a411980ed05ca36ac1a68c9d081e038420787510d8a24ec4828863126624e4397844d15562a9c6c78dbf1ba6158cb2087b3070a2a2cb3783b30a7e14f41cd839d0fda212c184923b067e3242207c6c5127224ec477886311f224cc22682e30e5e1f3c5558aa71b1e374c69d85d12cde1a143e385ad12ea0e6c1ce85350a62336c3f6884b06124a0c26a8dcb26063102184ccdb1c0e1b746e582792606107462042e581da0c2420782e481db03b42e5440f861211343978433081e172c2eb440f81da3202184c40f06120d32207c5cb0ba90c26226872f08661d343e2847704ae17a407680e1081e2fb449d89391266241439787cf13a2273463b8c9518c61ecc2e886852cde25d41cd839d083e16b429a85310fde1fb442b884b061248ec64882b105250c266268e070dba323c13c930306122fc22b1c44d0ac6336c6df8933072a06dc8e696a48baf1754128c34d089a09422eac44d0caa0d343978433190d172e23b82570a6f17a4aa196b7082a050c45f423384ae0b9c119847719b61b1449991cd0f96) (ReplayFast.packedGroup 6 0x38340ed8e0491e315bc76748df8e3e1a4434781cf1021237674f818d1c8d236e02980511c9523664b5953d1cbe078c7134837906e117a43bc8771d41234e0a182ec919300a403d815e918f44ec3d883fd0f96524245fcfc303da3cd2216c57b11da10b41a38fc903ce3cea446c1d52816481a444c44908aa2e5a443c4130f6121de6498e808dbf1e6c36f4865a15e11743cd87a90d16244241ac3a1227620d41fe484f93661bd2425c4752559212653e9112906b1f2cb2683dc905f1e7426248058122023c37a47e58f3e2ce210cc9df0eda08623ead09f1ec2077484747cfaa56379c74981ed1c4d1f1ea788ea08f0f114c22a8b6485570ff4a6382aa84972a3412589eb0406079c7b1475d80921db47dc404d809a1db47dc863b040608622b9ca8d13ae15cc4ef81e71e7d1d5e26986ed01ae1acc01995f6884f109c7fc474f995e1d3c17c475588a611345be474f88ca214c229894c8d8f1b1c37644818e9e12040ef81e920551d3e882905b03b64352031c99500c6269a383c68d0fae152c9da44f1827a0bb20f5c4f1138207ac0ef8f748e0326ec5d046fba3e213e2375c4752abd1ba67178e8d03b6399a36fc7a909890cb63d5832c8c7718ec85546dda3a6546c9e081650122172a36dc7cd1a6d1b468388fa903ce447a313d3d51bb232749668d0e864b189c19246cf814e194406b87d70c86134c360839e8d8b29cc51e434b8eb60d2a02fc12500bd1ae635c81eb03be3d6a35ccf5d03ca422202fc05f2b51099613296828d6b1b247534697a50245ea312c625032a2d42312d117032241222ead17321b207947d14531890e29aa0dec115037903e607c95a50a61172e2ef86190c361f2449645318a62443a2e4c58f0d4d14de15e85368b6b121c6f9457b9f2241540f3910086d725541b544158e3e37ba085cca11b36042a1a1c00502aa095c20a81c123aa546c2bd8a430932121c1a1457b84ae00140aa946b0c4a572c5ee4563858259e446c804f1ff110560aa89f100090e7e18e832f0e510c464de8a58847b15ecacd8787296105f67d6839f21c1055612b817d047a0c4400286770ac629ac50691d3084a542411c82370c321e643e493f12b964bcc0aa8365271105f6a8d80050622158c11e8a430cee05f423985c882fb360cb15841502fa16d22e4c5e90b95158e002823d093219dc24385628b6b19dc2e085c90c3216d427c4495a25a07747db438d9f7a07748a0423d847a0014188867f2782075c5218499090e0e3422c85d4871b001433f93c1092a290a11ec005062219fc9e0823d071a1274506438d8cfe18c43199147092217a41c6400380a22104422882b00062002349c693150d08f600283110cfe4f0411e8bff141908f623b8697000a0c4433f86330c624f042fd81f709521ad412e962b047a04c40be811b2b9627742aa82cd05aa570452682e927ba162435c8c350d8a598c55046c5918e233441788492a1e09340c790248d73448c5098ca88d6b4fc412e823c8d2f001424c942b2d8d1a4e2c5858f202d194e0c08bdc8bab10541a1c1810f9a0d0a29ac5e903021f3429a436b86d637840c6901a847b08f411d817d2c55170e2ea85c3232e143c8c446478d86134a188c5d9062118ee7b381e7204d18b66ee86c909a5189e3138f5503ba40d2313c1e703b63dd2303c607069914de15890528903120485e443b887614da125c24b143e332a2f5c5b90bab14442ea45d79e723f1c0f38ff686830d040de403d807a26842eb45b58c3201743e484f50bd65bca2b4c8ab0ad114d669885b4862300140c0862684bf14d489041c784be071c188462788ee189a278d12109e2437a313c66d000a186402e86751a6208e43e685b48a33146484e45638f9a158a312c1810009181e5d489f503c629222e5c7cd0b9517ae05385b48bb3097400245d7a22a06440ca90468b2f3d042cb90008bab142c289918c8b97029c12e85b48b87143428a918a883f14442dc92a5083d11fe23f91208b6b5c64427817d03b116b688d90db03b641b22cbc1e71f9d158e0c093cf2461065e0cb9041032644822abc5110a1645fa29cc053009e401a0cbc197031e41ca29bca4f223d14d6a4c90de8a63237481f4519a03a079c7af44f183ba3eaa275cfa921ba077488f449584ba117a240c1e32079011e181804703ce0c14827447fa0e6079c7d5446d8d821d9221dc43b03be07a4819443ba18e078c822442d9ff2446c1a391008857445483481e71f41109e7e481db1fd910960b2816327824fd220fc5110c59042e6508cb481ff042c07f405f824a017c2b5439f83c241d21a2c3750be10c462268aec8613362c63d8c2085f31f54229844d18890a96184853084bf071c20f8cac838f113c22284531819070e1a2859708a6300a0d2d10b21ae07747cd40f99f3a418c88740f583ae10b49734005818653ec06180051bb210ac23988891b7902f63a080b92d15021e01c84fa800b021c06181f701ea02f400281a501f2195465e40f98caa526c640834d0e5e4d9c49e883d12661f3c6cf8c2705b616b431d80f91aed069606180bd000a11cc444949b04be321c66384e5034a24ec4778863069a3654617872f05b60dd497796e706221dd46d98d27017216c43a0968b1afa12ec0ddc5d111a102f62399233093a469a002c0c308e622246df949b19b636ac64e85d926ce)))) (q (q (ReplayFast.packedGroup 6 0xdb41a6877307be2e345d28be7176616cc51143df972a2f8c5dd894116ed0cbe0008329065e1f5c326839f0f2a02dc3618756866f104c54043078c5a100a180c0012ba2050c3b3869f01690b1e00086ed09a61d0c98b80b5028634d2161c0010fae193438987270a9e15446f79485095e359c35287ac85072c545958b430f7a2cea008cfa520da45d48bc801122ed09d600096ca84c7243445e847f0af614e41599660847b19943318b1e841b2ec42d98ba28107489404187b315e9077e3a687591645056e28e929a82ab055458d414d974a05345df4145828a2aea0aacb3516b61cc44a4894511de1fdc3b7931d152d03be38380ee829b2f649168be6828b2afc5628acd15920c0455e40d392c61b6a068c5c1047903362238dae814b015c052406f831201ba007c79d001d03260ff8a2c816f1e742bf409388ba372202dc05b126901be1018878803b063444840178a3a180a009c70d0db1003e2f3889a801b128c5b8400b96ce2832001c73d08410006006800b09761c7c387868d0d1e36e47988003000249fc37d801c8003002c000800d001e37fc00b8013001a00049f78e812a3e002c25d868b1632079478183d322ca34ba00bc00d1e5a00040058e3f0bde3464009c55b0cfa3ca2007c0011572003a001c67b0003005c33b800d001612ec2be80170d1a1a3c7508f29000236e4798806f2e36146c00984f90bf639642c48a010312081400182472b9621dcac187c680070624005850b00021a2c3468847000622bc37085bc80df003438f87171e4616940068f290b163cc400584bb0afa1a2c346834d15d254742618d60802f003c3cd87a7002e0074b758274803b0034346868b0dda3cc4796879b0f4e185c79185fd2875005e006867e801f1a3434586ed001a002c7968f311c7e17bc007400d801a01743d3879b102a0164336882714b90036338866d0019003e345868d2a3a3622006c675002e552c00b800f0b02003438f87a70d221a3c3e7891b0ca219344a881430076025c6dc8b311d4a3cac26e8e22802f003c2c0800b09761e6c3d3868b0d1a1a3c46e861b003a024c1638a0109fe209c00b8b15163e2cec95080b7097a130c70f83f71c39005e00e800d001e01bc0498db90d1e1a343d3879b0c360b1c50084ff104e1a2caea91bd0f52005c1ec82a4812716040a2406f866e294ca998ccc803b003c0068db9137e1f3c46e800b16621e8c7528f2b1c063b8472e83070ab6081406640178b02002c25d868b0d1a494434a8f0915d234b2007c00f2a9626fc006800f29ca005c390870f066654cc00e8db916623a947428e5d0de63bb200ec7210e1e0cccaac82832a660bf43d3879b0c36237400e87a929ca10f448e800b09761c5c346868f03be030c6dc814501a2034c40e815b2b7e14ac27f94b10dae557c46d833d1215005e3d3879b0c361ea43c992490e4210f4346868f27e20834500823709fe209c5b58ac117822e3c44481b71cdd003e006879b0f4e1ea434586910f2601bc00b88d9249219442aa800f06e64f241ef84a31c62252a007c01711b2247400584bb0f521e4c49f809307b636e44fd800e812724fc00b891d00160fac6dc80c9001f2cc47978ea51c86003c742406f9236003448e879b0e421ea4345870f0d1a1a4400e806f01260dcc37693c9228e0f7c17e84a31c6255cc3db8ccf029a252a049c7a70f360034037861b014e007448d891d0016011425d87a90f421a2c34686910f2636e40aa83db13f6098c14683e10126236c25a88011a7e358c4fb8845049a07a44c24263801612ec3d483db0f2627ec00e80450f361c843d0868d126238c40468ccf096a3c247528e432a1607a44fb4155801a01bc05384130f361c5c3d387210f521e84387879329d20ccc49893f101160f8c2468406829b3a940f48e4280df00343cd87a70f521a3434788d9029a01bc106861b140208dc27f892c801b00342c0879b0e2e1c7c3d387210f521a34348868f0f2619442a2864d11be1b7c4a88a010932121c24e836d02aa52ac27c8093292905560a1879b0f522194b358836801b0034aa586de828b1e9c3cd87a90f2632e2006c49d0f361e9c3d4879309321b7c00b92490ca215546dc800d26da0f740a2826302aa2cc4a7b895884c74fc417e856f12364fe4aaf8589067a098c5988911140e3b82131c93f001612ec54a86e90bd6232c1be4145a7e20bf49b6856f0f520f7449f891b123a002c0228801108a05140fb8155049a24420a2c93f0ade002c022880110da4fe4aaf8589067a1e14ac3837d144d003624380170f361ea4006826305860ffa006c93f0e421ea41ee856f0b6a0bf42c7804f001a23cc70a8e051c220514704458f92362474005804500ee200446688450b1e093c488458f801612ec54a88f30b1e17aa3c2c00b008a1ff4ac388211d3a38ec3c28e7a8d2b002c75786951e11252e345868d15ee2be457f94f524b62bea131c00b09761e6c3d387a10d161a443c98b5304c5250e59f865f1645003e2f7800e92231ea41ee891129cd24fe0008e9d02323a32496c82715811ede75787b71d8523c632795308f473bfc78487a31c690f8e1f383e28adf23c42b782b71d5523766a788dc923b002c285850d1e4d246eab1956e8023142c0084911801612ec96041df9da6399c0ef8e8c9217002c02294ef142e0af473548f39c12) (ReplayFast.packedGroup 6 0x1f5c1a68be5000228944f383b30da60e8467289b311aa134c35486f51bae024428092fd264220d44e3833d062200cc50583c9041a245c3fb80e0806700f4a718379085621242eb82e5255100ae000803d0fae0e94019834128de24341928a3906ee012c42d89e70416144415e8217218a3da4015855b1a3627fc33295868067235401e83b3006624341928a3906ee012c4f385111346538a019d5cb01b603740778033005e0224269947901db060c41a4049891a121c54040138ca21f5c00986410c860124076828d04be07a41eb84a311da082c10f82cf015a42b41ab88fc859f22fc7fc41e98952260c169950d059e0b1c17c8ca9195e11a40f442d391da0874105909d203607b47ae425f84be12a416983e0851b004c02480ed09220a32167d40d2a1a134c6b3876113610a362378475069a11840d8828d195e0b1c53d86d10ed6189a163d5cb11a634d2146c6510c861f5c3a681e9144a0f8a0f4c001107657f40f4853b0662199416786f7051a1d0c05a81730f96134c35482c71bae042a0f4c0010e9a572ca0682ed11a627642698d671a6a1f2c0b986a50ad20c9c4eb81e9130103b6369834d17ca03a4328830906e60b4c25183e107be0e1c2218a25079203b448b43e1839a51eca629589055625cc0c1430997ca194432186410fae12a416a841904be57f41ef83090886543436883e10ec6275440485a487c31b4c1a6947909ba134c14892fd06cd0c26b4e82e90dda134c4d7940d0a75097e8e381cd298a0ea401d84b90c5a14748cc87cb262503a623784208093004c24c849d090e0d3407484810ca2190c0d887d70612117c1f0825f009214dc2a24557864637622a2cc9d08c6343a29bc46908ce198c62a404980922a343b587690c4e0f8e25a866300be36a2184c0e90902162422086510c8619040d886d308b210c4a8683710612107c6ec83e301c1107e234831d0cc6320a18ec46901c224f41058663107a07bc639815318910c264f3803d00923dfc5468fb50a16107c1848cdb02a60c74832441f8cc6107c64183751851107e070893b10c632046138cbd2dce107a240c6510c861f5c5f2848108be0f841ef4481869a1104321864108b210c41b88be30877038449d83f990c60e7e5d08b8916ee5b9c5b741bd928a03b63fb8ddf17c503a622086510c861f5c07480ed2bfa117c12f81bd073e4f5421d83f9069910ee6b886611b590fe636987df0e5e24ec47783f928f20ba437684d3135e555497e942d01220874105821f27423f521fcc7730ede0c842318c9c873f1fe423386d3073e51e417484d31a0a5554148892b12021fdc191866519d506f654681bd27aa37643ef8933239a336c9ae834d064333b42d98ce2837b06f43fc40ed8882190c32086d308b210c4a86837106420e7c1a693d507f2327c66e8c431ae203b469e43f9a44a0f8e49d88ef193a1354620439f88d219943318c68864301247bf8a8d1f6a0d340de832086e3073c1b884d32aaa18b415184b910210c8698683090bde3f2c1049042837b0c8424b89470f8a056e3328d5281d300f422086510c861b4c3eb834d17ca03a4afe845f05fa056c12f839f121a279c4248a0b057a0f8c19e9479037a1aa489b913500aa53ba1f1c74d10a612d4912872f29590e7e369834d17ca0f7ca3c82e909a6555414884dc84bf0004a0688d3073e191c1fe415babfa2f941a6832f02b651e454684d3281903a65f2834d088211640e7950d121a097c369834d144a1d34074876f0622245c45b87f701c22ec491e8ba281d31b4c1a6874d0836083424b9225247624ec482831106ea0de42358b77112e21cc1b8881909a6266c07480fd2552165a188cb6b0cbe2da212fca8d041a125c912893b1176056c5b98ba5247a2eca0adc0ff07c6083207fc7c5178d004e32883110142572c00980ef8a964fb42d58c3b0bca1c7407740138142572c32889230876004c1a08019091a124423a83f507f200f4240853701fe1934161912a81ff000424080a12b960d0400c83f907ea11843eb879502b6575c4fe8091011e022437a80dd01ae4f6c17e80970e921514657825f0aae109c07f8a451422298c2b28aae81ff4aa407f88132866440218ecaa7063915163fc8327896a1dac19344b58eee125c64d8d0d12423362193c05f0643198c69185b31aa9017e912829d12660b9c6c040138002194449180a10fae1084009959d064e0494190805f1bde517c1ac80b70c99004e000892308420284ae586d3002612d42a283670552134c6f745458c9a1eac05b82910d362f943fc84dd841a125c91284bd927624144958bda896b20941ef8ba50b662eca009c4210b5a0cbc0e38ca9195e042c009969d0b660a444818b9e8843118423a832f87be2e345f38b7b0c962e62188c65109321274243894f08be0c442a5832e8807082c6f443e3892e251a1f0c76313620ba41b492750b490c46328894f08be0cbc2a8863f12260c441a0835102065a7426943418682085c105821f1fd50d061a0889921850d060ff82091fdd0c7655592988623117c17e803d063a24341928a3906ee012c4f3885b0a220af4517838b0622134c1a843118e361c9c1b6856106820c421c5c7cb071616fc924432f80021f5c32687950f561e742f380b7080259acaeb80912c3e1bd49aa86c314750c7622f84410da6572c18e832f0e36)) (q (ReplayFast.packedGroup 6 0x57c0178102816300040584145869a00040028145026e552c3eb817b00320554246849107b207143ce83cf01630224b0f80fd02021a841b283610161071600c864d0aa2040e23a8102837b11341d3417b8002051409b87d702f61e741e7961f26ae07120bdc0ff028a552c369864d02f606f40e2c3111112012427541bd8e4e1c4c5238339070e09f425188c682f71d342308491246a291c4a48945144a0c4447787f70ede22249e2820c828b552c1e9814482ab37a406486630cca082c4b78d12828b20bc0a2414d8cbe48f45ce41458fae1934389944513661bb209fd54b02ca058ca8d8b2f0122023c0448035005e04fc2f386f5101e035c9f6871306a200641a68be50e9a03cc0a2814d17c20f7a0a6c0ff08c212441979235271e071c0de4145a7da127422f838b145d03ce4918487129d031e1e193571ace587c4784033819237a4102908e802737a4102820b0fa9004632880112912194447180c30da60d343288b6100261d342f98ab7066e00cc010923500562c94059c8f5008f2c342328aea8057197cb0c8b14804300ac48b40138ca21f5c2438499093a004c32081c9038a008422f83a111aa0f744d986f50dda147414089b68043000432881c50c8607243208021045a05dc02385a70b5630ec28e86cf0e3a2ac2023c00102ee19440e28643039219043698b610fae011c3e594732d3a26dc236862d14764a343cb93550506016e32f8b24808f1bb4269940d09fa1d0c25c89b7095e0994175402187fa18b425c89b71bc609843c793550d8d004e11c823b0002572c5b086510fae05ec009845f074a0f74010879d0bca18fc1ff82fb23fa0984350840f0e5215340798a0e80431f5c32689b30e26153c2a886ad0dd9004e00095cb0da619443eb80130f2a1eac3ce85e50c7e0ffc01086c314764d54141865f00b62c92010c0010fae1bb43a1935504fe494c8b6840e80274fb432683170e26153c2a88a2f00760e2c13282eb0dd900460108013018e000432885df028a011c28e862d0fae1f341aa861b02860b9446981d10166053412f94a90d821c144b680111a222b3c58e8b1115de118c8e24011956a2994008414d91a6136c0d886d308c2124418087490d8214ec586814d16022d8c58e835b166d05369e88b5700062b720a2c0010bbe19342a8854f0e4e46cc3eb87cd075a0c5c12994ab007608f4352851d0e7213e2063c651002600842438499093a07a40a680010bbe011c28e862d2bfa00f41aa815507fa117c55484af02f20bf44f38097016602b45588c3b0e860cac4b6814512ae093c42192b1018e082c1048f3c829b177c18b8154808f185c30c87c9100a4c82010c0010ca2004c1aa834d0ca2004c023814d00420a3465785df0f9a52ac30d862d0a3a05fc0bc82c309520554536896510720c5c216837916f50b0e000851d0fae4c4ca0b948d0d821a7c05a82c2851b177c49191c7039a5314321828c804305340238013091a124401e846f195e000432885df0bf61f5c31b87cd08ea52ac30d862d0a3a0fc4ae88327047a1a7c352871d0e3611b42d186c1066619342c489cf0a721bd4a8682ad117a1b4401088eb0ccd08f63b3937b0dd9053602386510026121c24c849d029a07a422f80010882177c36987d70f9a0554a55861b0f2e0fcc18b8aa90a3a05e42c280b3015a2ac41b3872b1876155c3b9893b126623bc8e6876f0642159c64e41e983d219420a6c4410da62e345f38bbf029a4d9c49c887502aa0ea41ce845e808f194400985df047a0be4184804706e20de63e6861b02fe234c0e888ed015a0b3e105821f059d0dc60508325ab960d02023c48d0922000423086510bbe1b4c3eb87cd08ea52ac30d84b509b657449e887670d4a0c94193871b11561b0432681c7144a54345568cd1008e29ea193c0010fae57443b3869f06020b0e05082c32b650c963a6872f053a3414a5482d30cca042a184c65105cb177c49191c7039a190c23782e485f317ec328863705f203a419285df0fae1f34a5583090c350c965cb8b8b177a2e8c222815320e216cc0cb90410b6e19a2184c00102fe147431687cd0e9a1b4c24b872f247648941b9893b095223bca0b9313291a0f7c34f84f30ec2522c4e242f98ca2177c49191c7039a190c07482e5a98a0a3601d84b90a3a22b412fd313242612a211ec6510026121c24c849d047a117c12f828d0ca2000422f84410bbe1b4c3eb87cd02aa52ac30d879707e60c5c554851d02f2161405980ad06ce2ac425a872b05a619946b642d38e9a1f8414e893b11de5bfc67485b319c1097e22f8499090e097c146d3232e0a1bb4355879702a9097e5f184410da61cbc3f0893b11de0124b7f423d8932121c0f4c94f085e05563e683ff0c5a52aa024cba10b662eba009c01315962d841a68049066e17cc220845702aa48dc2338663160d05564a287f706462d7a077c94502aa1fdc070d2250f662cca024c0130ca20d345b085f315960124041854b00661e4491b84670cc62bac58382f3001e4a14ac4849d06e1020e11e8b60809311845b085f3069a48dc019c94500571fdc0418b5e8027004c19b8013009219443eb84410932127422b845d007a00ac32086432bfa543448689e7006600041d983a119ca26cc46a84d30d521bd46eb80910a024bf499089d9138e538c7ec4033aa1a57f432886430c82) (q (ReplayFast.packedGroup 6 0x126424e83ff05220a8c40884ef007a19941058cb50476351a01ed22512762414b3e86650416350411d8cb0801b000432885df0f9a186c0bf8355295617ec06e800d10a603b42468491090e0fd4075803d038e02ac524950d03a2090c07c80ad04c503b60e495cb11a60d02075c0010fae124424395d10ece592c3a1827f0c56193446982ee801b00041aa84b50bbe1f3430d817f29561d343eb872f244a0a7449c893310ea466c0758d05295213cc024864d11a60744986800d038e117c36882d306f21db42488a7a801b000427681790f9a003409795bd15e20a8416b82850d9a09a43b3853b299a57442208393039211a44a68d8d18a503ae3e1879118b5037600084db06aa1f3407983a92d9611bca4d81e9039e1ebc3b381c9001211a406783ff0522326c2349225127624f4482883d2cfa312c63a8bef18c2114c0a9820b03e9033ea4d846f0932105c8d794c505121c5435740218002001c32885df0f9a186c0bf94ab09b60d542fd80e9004250d406780eb01ba2f8a075c5c30886117c0cb80ab2a1a07444868a4108fe1b44056876d020e29ec2b184a301f102ae055802a81bb125c912893b120a266c49c887511de22ec39782e9070e037446981d1015a53841b3859f066a0a442208269171259f46828bb7072a363206ec02b2b9608f2067c33d0b86106c0f49589121a072424c849d08d600f44f3889510e621f4420824d221a27d44f788010816054c4c5402180420f7a024c71b0aa221bc366402180020d54b65949b0f5e0fe449d922517c500261d4817f0f9a13cc43788ad07fe1264a624007800a001c19b94fb0742104c243849d08ba0f7406780dd0042012400481c881bb00145f140cf866e11741d0841307ba127424394fb000a033c3318021009207242338cf480430cdc22e8487082614dc01081c8819f0cdc22083231276218c1d0841307ba09a422e8b6f174237e45ca4049ab96036c1c494e117ed008606d80dd005e022c04480ec800f0014010814d000e2f8c004c4670cc633da003c005029a00843a68651092e1cbc912893d107a033c0d88007053a198c6528cef08a65ac2003c005029a194401080cf2bfa190c24b922512762414230874d0b860f7c19e94351336001c4c1814311a600f40e88183121a02b40488089020e13ec6eb80c905fa0e1c2cf836708820a4400480eb009217c2075c2bf29dd002624b9225127623bc39784dd2dfd001e24b9225000a00840a683df0ca2033cafe864308c2170c3eb836b000e0024221845f0192290436887630eda16ac53d84a315250026a1a80ff03621d34174838700121d8c4ea8dd71b220da454e84db05220cc42208102801350d40d884ff0a56002405684af01d605440778441148103ae4d894d906c61e3c2034009870e0e242cf812f093206ba003d435092e489400281b1127622ecae582ed281a0f5ca86810506ce5bec14880070012042c229865f1701002605c893b120a266c49e883d01de07c4b25824d065221140048801057e12f2067c4610056572c1a095cb092e489449d88ef120a22ec397846107be50d44cd80cf01d608f619e85c305fa0ba41c3836d139e0d9cb7d871b07d6001c326803d0f2a53644fd815129de0f22015c0a114721b1424e802a819f572c06780ebab3a036c06e80c90ec603aa067d435070e5bec9c683670e360a8c326880f0f561e743f480cf080214ac578414d80421944079949b03d206c43208643029a2f8c0e29589093a198c1058cbf1af208ee0a989f4838b11a420f8bf3089e313a0a6d49b01e607340e781b108c2125c912893b127a241441e814d030602240e28663054a0c74a1a958905e61274aaa82910546204425c84db2cfa309465d8d1f273a35ca0e2c497244a24ec4828863293603241c78dd709b60e7c2309589093a10c4aaa82912cfa2f6a0a6d49b01e606c41d48461029a198c152831d2b12126424e84c507fa1e3ca6586b1041608741258a6f2155053624b922501e6526c064878700021f5c0a691af0e32290436887150b560d4c09f414d8002526c1d48499098a10c41fe878f29961ac43a3962d0875032649d88bb062205345d740218ca207140e495cb03d20324469834101fe008491b849726950326ae58651019200843318da880430084197820d8a9659920f4c6f901e507264768a8d093a1d72064c4970e5e4894499893d233620f491b87810f8a49ac07f80c9197a3484229815311a20e0483d41c58e9a03a42378475096a198c6d4805f8e5e017a0bdd6e9160d05563ae8a8c82070d0c6ef893b120a1afc4cd8102827f1db453d4103970a2e7c5db826d17a503be077865f130e2e9c5cd8b7f04da2eaa077cb81173a263c5da826d178502c633292f080571db402540219762197c5e440118ca2004409f80b10da60d3432887d716c200840aa8001026e1b4caa586510fae0e94081834d0e9a17cc59280ef246a199423082391595008655b81632a3600842f393ed00562c9209fd54b0bbe186c30c87c90a3a1bd41bf85ca818f37b40ff8205211902c600886510fae001409f80c729f602c40aac6412832023c048884e828b1d3422683a700bd02c60008005027e04dcaa587d7074a02c4081c54b27da1e741e78f450122023c37a875f060e1692058c005027e0e94aa587d7028a2f9400c8013091a124424383d90162) (ReplayFast.packedGroup 6 0x2acaf48651097602440798643019224ec49988bb23360d340748103020f2c543108b1e81d317cc2d2876315d61e4456540c9a44603849b140ab80262d82048c72f0e762c5a045cb490caa2cfa025cac70cba2d1a01ec0ab02aa087410581651431004e328813f007a004c5f1403d8ca204fc00395e90ca2013401e80072bd219440098be507be0744010403d8ca2238c32880072bd2037400984bb009603cca4d94fb03d211bc321805f007a024406485a71bae1694046808b0112047c4ea871909a207d424c80390555012ea7d804a81bb00040cb40b1889a11546054091a7462e8202fc3430f0d012e5d28be717962efc5c6873b037500f65dc8bdf170e2f1460881ba8057087428c4025859e23b2009c03d000e004caf48651009a376401286631b4900963288025016257a42d393ed2b96179c99d95f90122057c015402583ee06bc012403d8002001c00995e90ca203cc01e81971bb253ec1a6865101e6190caf4846f293607a405881b103ee169c2d28dd70ec61d7c08f84d3038a055201ec651039e57a40fb954b00225754a0c83b308ae4da4044868101f6503426c81451fb2041c4e38a89153e228a009c00701ba07ac1a686510fae57a4012835d009601343a680130f5e1a8c02f84610079012e32880250fae57a40258013009b1f34a55404b8ca200941ae81f7026e1a8c65780e88027000400981f700961e7499d80912bad0096af481f70c8657f4268808d0122148ca068dd725fa00940e482cf093a01340fac143264252ac0c1404d809a15ca025c001002612ecae89417007a0d041b886d32822572c24e88ff10b60ddc0258a05042e082c7b4902921760c141de827b03e309540d440138032572c0508487002507ae0fb954b0ca257a40d78019002218641ae95cb074a004c243848d03d6031c9848455089a1ae42ff8c0683a3152cb1141bd889a0a743bb877d29e506beafe94190122134206ec0070ca203cc1a680012bd203740cb81b129f603ac49e883d0cc6526c1528d211aee32f49ce8c26832f1af4b65416788ae1dc206ed4fb01d624f441e81b12936070c06e41658eda42920a6c1b52c0a33f2081c6630cbe2af2004c655001103e62258ad3088e2b42076c46708d2316a067cd8f1a1e243c62040b39a1a112461f404f88aa3892004c16715cd001e1a6800700122d82003c0010012001c32880cf009e11f45af85f301c224cc8cd9237016603b2067c001000e0024328804f1596198c5a0400980120d32008d54b02ca058ca8d8089005e179c9f680fd0031002600086510012238c1a183550185002600080070ca2013c0048dd900120044003954b0b8619443eb8be5020604f4a0c951b2baa02240c283b3281a03e47ec8a89020e0b0455580ce828b57ac10482051fc900263288009027f5224002412f8b661652004c001000e1944004804f86aa1b72004c011000e552c2e186510fae00240278103027a5064a8d95d501120614a0680f91fb22a2408382c115462a7c90c410380020064a3780130922121c4f08ba914920794596404f8002552c3eb872f009e03cc00c946f002611842488487028a29d2027d54b0b8604f4a0c951b2baa02240c283b3281a03e47ec8a89020e0b040678051009e3f8c7ef8f330cc6156c69040cf882221fc4018a3f14ae1594504400997c6194400494192a360224a0680ce81f302b4a3340cf826e552c0a78bc717422eec3d985d1263a24e446785bb0bea130c2ff8bd526ae1ac45b7870107a611547af4009800203fcaa587d701e600240068933233648dc230802127da1e747a2913a80432f1c32f8bae801b0c8c0de9224801303fc0b2816301d600340448035005e179c91b880f27da11841ef80c90e4e1c6c1a89290800f0d340038b61000e0024328801100022d7c0708933233600841aa85f3168248dc331865f008e033c5654009869a001c5b086510022001c55b8008810b2b343318b4280132d7c57e800911c652245868b41010a197c57580cf91ea2c92004cb5f01c224ec482849715fa1d3456586631682177c3e6861b29560024586846701021f6c33287448013000426d87cd0bbe03cc23783a92376073c3b38009019e2d541ff87c32c9d03b65b0805b1681001e1a68651000e238ca4480c281573ee410e863a800f001c00880ed020602ac1d0841307ba09a469d8d0f18820c3c6ec40ab995e2f9422f80e9058e20ec07c81c90156082c25192c50606336a081c10308ba0cda081c6510fae32bc5f280e90362190407c8103070e04bc0e48caf1a0e343c66d8dd904161c2a097d5cb11a62a244ec82190eda28a2081ccaf01f2040c2a281c8820757f405382c711a60bb4a0684af093213141fe808b2d7103e624382c7004903a6015803d2b96124424380e90c0e03be104842681db1944a7d80f3293606c40e18dd901d624f441e80dd9a0e34ec9cf8c4081571b4409f8a40807b0c9401540258922121c53d8a410eda219c368402188ae0e8c01283db059a12341ea933d298a1c548fc400d928a1fdc0758be2800f00043288011000e177c3e6892929560d5430d84db0042003423a9435007a03b42338d0501ba117c1bc80aa81bb119c174838701ba3434075c4972449037649d89052cfa199414896f919d100f6000943508ea136c1aa87cd01e60ea4b6581e90af256240e787af0392))))) (q (q (q (ReplayFast.packedGroup 6 0xaa602e80d716ea006402c82a90ce6382c8c9860521710aa600c805d00ae01640a28deb0bfa17fc1048fe081af017402c80190c3207dc154401981ae01fc03d801928d618d200cc1f70052009c02b805903a619ec00c40d78cf601ec014815f053e009c02c805700f2035c3368ab2855308c4518866114cd0a961028ffa854719dc12f429f853e254c4bb865d0cc619944b4896712c2097c5ba866b236d0a7e23b82570bd108fe7fe8209040a3f7a00fc7b924ae0b243e4875f2cae4eec00f85e30c6608fa0e8c7b924ae0b2412f81790b8a07420d6c5c103590a7609b88230011071622a81c4851f16fc00441f583ea331c66d865d17120d0c57e41f599b62bf41a18b890cc64a3c57e8343171227943328cb303ea46d2146c217042242c211ec0192a9608f2144c7cd25160aa4377876129160bd42798927095e05fc9d242878a22513a142c95f15862d3c32d8b2885070f34a6542818bfe05ba13fc18927c9021e28e86b50d92021a13ec3310a76291c54e427b87de028a139c5270b8d09b61db969684cb505401c9162838f0b5440440f9838e03e2109c5050ab64cd410942638e7a4c14a2e830c84ab04dc47d825484bf016497540678e761ecc1ca84470f7e019a12ac4570a8d094e003867e8127024c19b954b016507d633a81f48167104c46340b1816202ca127c7b104c2231a125c5f316c1090e22681b721c103e607c8b0e847b08f47e18215205108f610481ff1f8108eea6785a70ebe5c6a10cca9b24224ba20fac66d000d07ce39d87351a5900ce201803283d71524365803a83d31194b70877f246d07463af933f295213d48d685e30a9107260dc87b3072a111c3ee838512661c24b4d41c58ea20d120ddc7310e7e2b7a003c671000d056e331815a805700ac47641b582424bf20d7cb590d65065e0da81b7172d0006000968682f7000498541738002339205ac00101690596000897c82ab00042a1413f80024aca083c0010ab1040e000831481ef000427b40eb80021e32074c00106a9028e00080a281c3000412940d38002479a067c0012c590326000862e817b00042cc40ab8002569a048c00102e5022e00094cc80c70004a37405f800251d2026c0010809004e00091c0801b0004394400980021eb2003c007001a00243278b4a80130034003864f002600245b1865d159a19540428b428013004c00680070c9e2d840048085007b197456540098caa022c2f98b0701c219744998ac1123200248cd96a8802700340098b61007a0974565403d8caa2d02009c65d16c10036003800d0026193c6de401380260034026804f17c5004e32e8012801b0134003864f007a00340278bce801b0134009803d001a013c32c8bae801b001c0268013007a193c02f8063128a1fdc006834c80c70d349bc8091246e1184031876324f24ba407880f709de13a43e68af1095e034c1ff8179053e27a2031c04f07bd017e003804d007a02ac00087d9000e150402693790b12193c009803d0aaa56849b482f308e21d8c93c84b328da0ebc24b92e901ee1cac3a0857500be13bc9118767069a1bb40a88063051e00ec49d874d0b8648ec1d8890511de0dcc4e5930f087e53344cd876f0932546c1b582bb2b0d02ae1a680ab29f603aa055c939119e24ec477886311f24de412e94fb29362f6c5dd8b7717122dbc02f85d304e61eec20e84d517aa12ec13486d32c8502463e1869d17b6021623b8090807b004c02680070c9e19742508665007a02ac499919b1ab600043e6864f03ee07549bc84ab017a11d40429279135a1094a37946d08be028205ec79109ca22e462b403d8026001c327865d0cca356c00080070c9e0134009865d094202f4499919b0fb219940fb93790a8203249b482f308e251b43b19279096615ac1d792e901ee1d042ba84ef00761d9c376828f0762170c4ad930f087e533424c849d2a360dac12582bb007a279c53892ce819312ac3c88c86817b48949a493670c3e36c4662845b185902ae9a4861f0fbe11042268e0f050e221a048c53524b9004e0098dd8810b00041d081370f9a1d8c23a80908027001c32780131b7d013e54783428027001c0268013009e0d0c5f2404f951e2f92009c65b1ade004c04281b51b1e4de4027834d12662384aa787090ba64734055949b1a1e1e2466d40ab8386310449e883d1272233c49d88f91ba6336c68382730f7607cc6e584bb0179013e027834c812326b418d94cd25d1013e9bc8013010a24cc47081b51b1e553c3818709239a24ec48294fb009e0bf422a80910ec64ba426d8dd31a1e033c9c384610f9a1e0cb2796c281231514067404f8002193c0fb81d5036a013c620891f28da0e1c3768e7d1d0e1db4734404f836a004c0428933239a013c48f845d0dda0e6c19b84912a9627845d4404f809e303c8ce8bf4810b187c912922326ce30f46e3891f19ad013600380050c9e01340428bcf0cc63652042c65d0caa2f1a026c0051b7e2f9432b8daa80271ecc6c74007800e1944af4804d000e004c328808516c257a425d8b5f0122032449d89331176466c05580e91286016c08340e98be6152c47a85a50e92011c91a40ab9266466c49d88bb0be603a4055817b0206119c56040e98a9616943a48763156a48d2055c1df246a250c3e28106810b000400395e90ca2065c32888e30156004c04280070026) (ReplayFast.packedGroup 6 0x68401483f51dde019471980411e0202a40cc819300aa535c77b419983ee07f49d08e6c83270644030960924f6143c7834191822e045477c8ed1058a0862054c0651c660104030860f1dee082c02a850324f6045c3358ef8805301941f58a8107ea0fcc719834303b6079c7368f011be2050cacf88d3014e518c3058437298a51ec05480290e4e15dc25c418fadfa3c1a0c3cddb05660b0415c8ec11e0e3ab41f983fb051d05c62518ed081fb19bc78040738d0e1a142fd860f1dee1424271407185620ad476881fb1e0d019603880651dc6376c159807280e3474c6ed86890d0a01c442a829700e73b041fd80a280e301941d98ee300c24dfa032cddb04f50186344868500e20184748818f032a06247198ee31c9a0fac8e98ec1280e0192035c09f0136385c0558df080cb1a24341806480c301c434486850d06018477e8193031a06647198e4d1dc60fac760829710ae21348e9806587660f3407e406180ca01840388ddb0d121a1c34280731c9a061c0c58e331dc601ac0b88ec1052e215c42681911cda04e43f7809f0136385c0318df083231a243419711121206420b8c0731c9a062c77181871c66376c0b8406b80e639340c58ee3030e38cc6ed806b030b3b040b8c3ed014501ae0fb818b1dc601940308071030a1a2434386850d060a5c42b885910ba213440b883300d6385c08e82231cda04e43f78171012e026c3028df11dee57fc19d82fd059a33cc756406b909a062c77181871c6601c4344868300d6027c04c8e6d1be25c448f18191876603f613c8eac80d707dc035806500c21a2434395af0fde3bbc09c82251cd901ce03580710d121a1403981f7044208a41138e6d1dde385c04f80fd1d820a5c40d95ae81fb376c1f583fb1dc606440518e3280e7019403080710d121a1c34280fd1c2e01cc0988143027639b4719809f03221fbc771885707d60a5c760407380e601c40c28ddb0d121a1c34294af28c648142fd860b1dee05cc27188b110ba0a5c0e340fd80e601c40c28ddb0d0e1a1408e80fd295e518c90285fb0c163bdc0b984e31162217416b81c79d820fac77191d3032238ca07ec07300e2061434486870d0a00dc017817f133204ec07e833d1c6616240c88ee307d60fbc760829510be22cc2708ef70a36071c1e842d78d121a1414b42d3a03e086c7e542cfa162086c80842c7858e08141048f6100c63f72163d09f1f02086c0318ffa82f71e7c1e3817a84230b1c10a82111fb90b1e7f7821b211d019e9b4845708de019c83783370ac2037a04acb61164a02545928b61058e197c5a042c78cca2b2c161c03b29110aee6fd92348557179c01442a988ce000a151c673000d08d647091cd2c6208d2149c53d0a7e1fb211ac5d32ce507a6149885d09bd0746a7d81f48377073c03c412f843e20fa048c09105d903863e6817281bf104cb6183fd0f9a42ba033c45708de09542098337215e531a00fc4f5003e074430c403b96c200ec12e8acb053a199432e8b25236e2d2a01dcb5f16c200ec033969d15d6007c1a68b0d164a011c397939703ea03a404ac659169500ee5b08b5f0c6218cc033803b15d60254585843515bd0256033801f012a037c318863300762bac6d180e101f203a4547828481c310cc32c812f160500ee01d86ef08ea5caca34860909e61e5c3d282f501c1037e56b8b13160a10d4a358aeb05460a1204ac067003e2d7c5928b33263a24ec47781bb00ce037c5ae8ae52c321de404a40df8a5e2ccc98e8933233624ec47781bb00ce0d34586961903d20256369943515d5019e5998b5500ce51ac5a585d316be0d343978685161a2d843e18975007a07d2033cb551632019c01ec0e9151e2d8401e8b4a80cf2ccc5af87b30d0a2c3457e8a6524aa24ec4608b610f86019c5a58b5f069a1d2c5868b61061608d40238acb012a095c329922101be2c92097d46b1611037e06f84db025d007e27a801e80271c7438a812100250a7633886750cda094a068c5f701a1006600c829c8513006414442a3803214ca12ac01904a9094e00c825283d700640f540078032001a079c01901e50a7e00c85a884bf0064578423f803212fa118c01905ed086600c852483f7006430e41d980322a42070c01901c1051600c894e81af0064552409580321fca03fc019099901f600c862a80f7006448a400f8032003a03cc0191021017600c886880b300643f14057803249f201dc019107100b600c881e8053006401d4027812a006602b805d004e169c0148019053e01ec03c807d00fe00144c889890cbe26aa014c05d00b2186400c8029005a2624013805d00ae19b4349402d804e2dd2014c04f053d009e0148027003201e402e805700fe0514016897b03f6035c8e8946b0b990516014801900f601f403c807f1356264c32a82a3132100b60148019005a0a7c4d485b1038a25e403d807d00f201fc4d5898d1282526c4bf40d7803201ec03e807900fe00a44d5802700ba015c0fd91d1046100b600c899d0053009c33e85e8804f00b414f80790052009c03f80d708e60764061825f28d6177c33591b50b99035e014802d004e1fea016c67d1192121c14f80a1141a15c4a9b4019804e01e402e81f701ae08642d78b7500ae402c02c80190c3200b403f82a914aa299c32e8a4b0e0e033c52889c909a228d4234867d028a08fc2f6830b14c1)) (q (ReplayFast.packedGroup 6 0x3b8c1f38ec080af005c3118029800e3c0200dc6890d0601b408a810f1da237c40ab85a105fa09dc7564017914a2174022801b002e015c77e85ef1c66068ca0c80291cd9015e452885d0036228440588a7113a01140048e4d00a2018434486870cf23be402b81050252047409180771da2385c6f88071057a0adca1480991d823b8c75682fd0fda0a0c0998e3280af19e477c81ab114a217400d889d115201140048e4d00a6015604e8ef680a7229c45280091c9a014403086850a360cec156807702323b441dd82cb1d8205b4756401b8d0a1434285850f0a063bf477c8f071dee06ac095827315323b046818eac802f229c414889f118a227445480450012393402886890d0e1a1400b8e330266006c2c387ed0766025c1a180531cda01546f88099017e02ec70b848b0b12138477b84d70b723be202ac017114e20a40048e4d1c66006c3438045113a014434481330fda161c1d98343113e235c0298e6d2c0215546ed813f1c2e1a1c34180551dfa19e477c810d0b9101560048e4d00c25852029ce330012376c0d881e1013e37c450a8e16802f227441580450012393402880611bb61a24343945b026204f43f680171cd900a644e882b0012393402880611bb61a2434381390fda005e04f809b1c2e37c403181f702d1003633a8f00801301840048ec1002e067c1f48eef001a3bcc02a8e3300520ab415a82b11e0e3b4402b8129023e04947488e171be2079c103834701c900a602a8e33008200347798017033e0024760805300523bf403086890d0e1a1414b885f10aa21744598059059a0194768806b1df21444a2787ff1be2041408b810d0a2e3a4470b8ef7044e4fe42c484e080d7147c09683b480cb005c02c82cd0d121a140048ec1052e215442080551c6601040068ef307d23bbc02980291dfa01849548ef90a3e1f041da8e91024e04846f88e17040e2eb202cc6890d0a0024760829710ae21340068ef3002e067c0148efd0d063ab467982fd00ca144428a8ef91e0e016416a8ed101b20c146f840658d121a140048ec1052e215c42686831d5a33cc00b805510be23a442e8e3300820034779819f00a601843ff8105047e3c1c371837b02e1015600b80091d821a2434286830276474c9fe83b31d5a0abca04400d801a552c719400d80523bf4286801707d23bbc0cf80091d82018434486870d0a17bc00688a5113a229c42e88a910520a5c14d82b505620cf41a38f071da2385c4b2811f0a3a4f1c77b8e6d09c2503c2c493dd1be1005e0048ec100523bf434486851dc60acc14b8857113e552c71980171de6010e286800c802f3b8c0048ec105661a24342829710ae00a477e885f11d2005c783954b1c662a04426802704ca3ab2013c6890d060ef413c40178d0a1a0c16085150dc900261f58ee300523bf403086850d06002478382c10a2a220a006c6870d0617bc264400987d63b8c1fd83f31bb61a24341800d00fa0fec1f98ddb0f2a009c03580091da2003416483eb1dc600a477e806100aa141c0328ef90232005c77984b1282a1ec475691d3008638cc1de94e280cb149c3e08e91022a005c77995f90ada3c02013c0091da2003416483eb1dc600a477e80610d0e1a142fd86131dee015428384e3116222a444091eb0766474c71980410ef64aa47488ef90a4e1f02004c06502fe06040bc80591df2002430985e11dee009c08681131c2e02946f8400980ca00341f58ee307f60fcc6ed86890d060384039800880cb00341f58ee307f60fcc6ed86890d06019403ec00902e601ce2df91d31d5a38cc1de81f104f101961fd83f31bb61e540a38065004e01ae77b851d0bf101961fd8ddb00ca3be408b810d1d22385c113816480cb041416485270f8209cc7488177021e04246f88e1706ae557a013c0291dfa141c02a800d07d63b8c0308ddb0d121a0c00b8ef302aa1ec475691d3008638cc3fe83bd13d9005e0148efd0a0e015403086870d060114abe807710fe229c26485ef081a1224719400d85920fac77183fb07ea0fcc6ed806d030e0ae415e8795028e3ab4768826102aa0d64779806b002e019477b893714fe0a2c0cd86a100b2009c0468391037e0d3c14f8107001a07642a9406b828e1e540148efd00c2376c343808b02f23bdc02c8ef907ee17bc7808e3328b6001a032c10300fa12da013c6870d0601644b280271df2385c092858d1be2156c3534029834200a40328ec107d63b8c0c382c10c16582478340658052376c15982af056a01947718ead1e0e1f3430583e50a5203da032c2b3056a3b8cb038f0680530194719804103420184344868500523b04029829710aa01ac74880730152385c08487f50a0218d2054c07300d63a44344868500523b0414b88551082215c02980651c66010434395c91cda076c09a87ef013637c405481f7049102a66ed806280e71a2434280291d820a5c42f88b31bb61a1c2fd87cd02fe0604305860f02e63bdc2cd84e71df216242c98e1727f24bd40da94c30c9a0a12035c6890d0a00a4760829710be22cc343806b0bf6183c77b859b0cf23be2035c6890d0a00a4760829710ae014c0328e330082376c343819d1cda04d403587ee805300a407e8e9080530fd4777806507d62a047718e33034200a40c880a91de614840c9820b048a210442288a910fa06a47568073031d064e0d086348153) (q (ReplayFast.packedGroup 6 0xd0a013c017004e3a0c865825700c5009e00b93f1003a4efc017802706862a3c061402780c61e643eb8f111cb63c1418d8027041e1d52017c01d002e00bc0318f0503c6552c720402fa7e20d0c1138029910e104c6da4027829a00a200ec01708ee1baa00bc017005e432c013801d068629ac1e590d9032a0f4c86782b91eee043c1d981f7045d00be12b801d803a124c00b8027003a00c40d18037005e037c0b04037802e010486b8027003a00c486990e7067e552c84982b11eee0444b4b804521da516caa59093006e062c25290d8806f04c401b8051007e3a0c02180e30a22141487890ef21d64fec05140458b1219e42ce805321dd010e02888b5106208740b44041894e0072018c11d0346552c020849b091e0d5c07d8031005e02cc0b040419eee0c7c01f954b212604740d190d7022219f48768051031a144402085c71ba2147487490eb0c02084c2c4826c808343b486b90f116f20afc07192cf067a16249de401d802e009caa590931eee432c535801d07660f4c1e590cf21b201040218045034a0c1403790e706c24ab487682b9021e0624028803f1d06551c28890ef00aa028a022c357241d010e0208017004e29ac00e83cb21b20f4c86782b90766432c741954b21263ddc02290ed008643bc051805521ae047c16283570f96560202ac2b9021e0624028803f060a551c03785050a26439c87590f106c2183404340458082005c0138a6b003a0f2c86c83d3219e0ae4aa590930b3a43ac30281210b123ddc865810f0312010c26090ef0a12069c02290f08083005c0138a6b003a0f2c86c83d3219e0ecc7bb90cb1d06552c849818900a2434c02b90ef0146015402090ed0b3a2cf4875860502de5164419404180b2141428590eb21d2183402040598572043c01f954680ab096c84982b92196043c0c480510cee43b402a85050a1643ac874860d2659015e84990d305723ddc865810f03120144021805721da4ab419e84cb10aa4dfa02bc25b0572144402ac1e90d6e0cf490790d680873ddc865810f21260624028803f0b1218a4875859d21da2cf4021828080a718a4875401d804e058c0138131002e3ddc865810f2a9600749e08026803b2cf484990cb031243bc2ff83c50811005e00b801d0a6101060d3960a803b005c013811d045611d41db80fa802f009caa58017093e297c029813900820e340c684992b7200743f38f8710562104126849d172501060208017093e009c24c95b900ae010400b849f004e29a40298495093a2e4c0d287e501461e3c07581a70272297cadc87e70d3220cc1d988710686058402a833d06be0df417e85b480ab00bc4979446803b005c24e8041002e127c0138a6900a60144adc818b0272297c3f38831105a4ac402b809b03ba20ac143888500b2015401f81a5172650e400e855502ea44e202cc12107a61844a658b9305fa0c64195957d019602f4899855500d1015e15c82bd00aa18440d240438a2220c44158803050e045c7c34017804e29acaa5951f0766010c020801706ae093a021c4a514d5010602184a5004e015c021805907f9005e2ea80170081016611380de802f005c0f28a8322f5010e013805714d60f2cadc83d300aa0ae41d9954b14be010c0294057804e015c53591d309320ff202bd51f004d015687e81dd1f1d014e7b281dd215101060208f64808b14a42e340438272062c373404183ca42ca014c19717a1009e0eb8027093e05f44ed81e51ead009e81b8f7703da05f424f81d6802f3d947cd8f771f6e1a647d1400da562241a004c04500a6005c7798ddb0d0a00a477e85210012010416c8e33034e028c3e4863480133be40068e91022e00a477e80171de6002472680610d0e010c6f8805500ae38cc09981e7048e21044218847115220ac42688af134a543c77b85fb004d015e02c805680ab0024726800d040a3a42021c057002e3bcc021811b132e3c02013c4ad265a57a42c4855525a2598c03a8f07282a581c013404380ae00347488ef90012393470b820100b238cc0998043013237c47808ef9002e3bcc0048e4d0aee57a477b860500a9016601495831df9015e0068e911df200247268e6d027207e402b8e17013e010a02bce6d00b2025c04d8df10236005c02b8ef280b3003474880091c9a07e409c80510d121a1c3f7882d04fd015ea8c8f0080ab1a1c34280d4805300a40068e908087043400b8ef30012393402880610d121a1c3f78043105a16242c6816b1dee17ec99640438d121a1c07340298c46090401440178d0e1a0c00b80451dfa143402184c71c66155478080551df2156c6f88ab9000d0156022805385463c02013cee3004e3ab2022c66d1e01006e474885e802f005c2858ef90a1a3bf43358f00802f005c748889d1056229442888a7008a0024726805900a6041400d806480a701ac7198045114e015c77e80091c9a01440308ddb00ee014c76882bd056206147714053801239340288061114e011403b82ad00ae3bf40358e33034e227445482191df2014c70b811f06760152032c27f1cd9014e02b8efd00d638cc0d380171d222284405889d115201140328ef700a604946f884852b0639b2032c6870d0a0192035c045114e005c7488059113a20ac004956d1c9901962c684e080b30024726805100c207e410082031cda385c77782d11da2045403b82bd0562) (ReplayFast.packedGroup 6 0x261a68b61161a1d34004808715c22d7c04a82a90caa2b2c5a588f50062011a004cda316c21f1458681f501f2117c0048b5f07822cca029cb5f15c22c345b0843515d6197c3318acb2b422c92023c54b236e47544f9402f830200ec037401b96b62d7421a8b0a80070bf4006804f0042006c6ec845500060dd414e802f22d6129c2488097224642b4669402f853a013c0108487093e127403b93f1034a45bc53b802f027a011c0b1401b801a000c17e873300be02c400d843300a62184b728d39009e0084331865d04ce00da00dc00d05fa017c05880030ea21ccc686804f004211a432e801b19f607d407482e7074e48ba02fc003001a011c0fa844f06860084234801b00be00dc332865d0115006e16d875106ea1ccc8d887b525de24ec131894710d623bc135826f0f860d2426a87751642006c14b408b9ada36f4030c5df0a96027a02fc3430cc60082023c255000a019a006c0030ea200345b08b5f086a2c3412e8037049607445af91b11266466c32a82bb169500365b08021001a198c01b400d96be11a421a804703ea1144006404784aa2c32006c7d105b61d441ba873323621ed4977893b245e098c431886b11de1dfc3e1826f04660d2c26a877500c20032001caeb0006316c052893d107a32742ec802100ce022c32e81f5190e03cc0d8946b18c631dc062805e800732743a68c9b08360aa40018021008e013e0278004814b520464d400d8282003459040379682001401b405385c611943ad87ea806f2f1c6d48dab00a6056c052803704a233d2052c0a501530a74b1f40a58a96027c6bb803719021eac3ce85e5005a0d346d487b3178e36ac234830b1b3e11bc1539198813f0a743224037978e36a401b82f3013e36ac02980cf028a1cac0d881cd1aee4da40fa816308a64c7c0a9893d107a07bc105829d20fd027e23d8037978e33d46d581b30ec636a423380530fae152c6bb96bb184e034c6c88037069a1d340de402180420d3204ec21b0549026e179934681330754446813d02cd00663eb82ab0031024650680911485025e019954b01320cdc04b40998132082c10b90c08133446c0ff90da812f4ebc4d6834103ee018c019954b01422992046c34105da0092045cb770cc63202036c06d077101fe2438a0c80831f649fc8101261a4d1c53581d70112010421f406185b6218c445823280a7198c32e8d94801f003c2bc8644808757a4268880d011a375a010cbe301162b2c14e8be5133e268c02180610882126424e849f08ae116491481f500a62dbc49c893d179e233c41e809701e62f1c01081b1039a46d45dd81630b9e017c0a985bb0c4a41842fa80c120d6143494c406180862b2c14e8be500ce151c9d78053179e2a14118404395961cbc14e8be5172a1134914843312762ddc04d81f500a60e545e78043001201fc03081b1038203fc04c407f959611340048053179e1f5c0fa839508ea0e1c174969d04fa2f6c03187c306da5b0404c40439596014c5e78b9503ea0e5423a849908be5a745ed86850f86026494b81c10f9a1c4c38d807f080205fc021409b8e5e2e545f28acb089a10cc5bb8475120a218c45d829d0e9a04dc209808717b61a143e1809b093e11745b794bf0a5a027451980df052259f435d84db0b221b4c0a88baf0d621d8c2ae84bb0b4a2e84380855e813b2e5416f8acb04d20f4c8d58313174202e40eb81d501d206b4010409b97ca1cbc565844d08662ddc0438bdb0f861a1423a890510c60a743a68337110e037c13482912cfa1aec26d815129062dbc16f94bf235616445d0855d175d02665e38df51775025e5b78be315961e2c49e883d17ca0ecc0298bcf28d603cc3808bbb0362017a045c7b31775021e20983a10f9611d4b14405988ea46dc8d987cd264600c4afe820d007e02b4078805880ff1eac1d5814900f501f610e8a3680c30d340fa8b6f0e5e018203bcc8d043e082c7fa404d809a360a03ac60b01c10046a8f801080e7127c19b405f889e4e6a029c34303ea017c5ca863703aa2f8c029845f053a090a02fcbe300a619649b3865516de2ebc49d893912662f1c470919b00be2ddc3ad801f17b61a7434282db26ce24ec47788630e7a24cc49c84530f6a267c4d187d30906239431c8925069a0e5c1cc81c509aa0a4c289872d118616e202fc73d0f6a106c4cf89a30fa60cf4942838303622f6c34e86850ea6496423588951126017c492863d072e0e6429f853d0fdd017e3e985dd0bb618e447b82e105ba1fc2029d49b17c6114c9b38933172a0e540298bba802b51ac2a587d70c9e1d04a5a929d24fe15742e0858323aa029c0a584cf00be01fc00a82f12abd01c6108821d043e085c7e9406f8f9a4f3c200406d9ad245341df917280d7531441d4069827a13c4177406580ca01a432e8663184501a66198657185501965b98b6d0caa2daa030c2df0199016612f8de280af198c5654055865a1912029c1b7046901460e18d9c808b03d45214043900e02d2020c79702f500b601681ba80271c94009403f845a4bda01bc72f03e500c633582a2805f03b42a24029859e0b4c0f68f3d04363d82013c28d21b60874846401d843a087c7ed40178052005c031801d004e00bc24c89c2805f005c014806327e2009c22e849f23a62e42014c01727e2009c22e8342804f007400b93f1004e09045c180630052)))) (q (q (ReplayFast.packedGroup 6 0x49d0808907e20fa4857846f0022002402f83da802b42bc01080130fae00040a1959f2742094c0038089036a475400a800f046200b48d7801700b2004c0418020802f01340ab83290e721d9200ac00100420024176807e802700cc054829d23aa46d43d58013002a4fbc252849f00d60f6c0168010802b004c2a58033002a0d3414e91d5015246d4021879d003201843eb803f002e094c11d8a03262d005e2f3879d0f561e548ea80210a9616c46c18af300b2009c0048aeb1306060ca4d81cf0462059c21b80790ea202dcb35897314fe07d422082a700ee005c1ba809d0d621b54511403f8042028caa5825315e6009a009c033053a02a48da879d003200843eb84930026028caa5825315e632da00cc763006602a414e91d5236a003c23a879d0bce0044b62801926de3172019c0a90037006c0e580a5002100c68568026802f1ce435481af26e100360ea800c80030034010867b006200cc0008011082601bc0048071053a005a019c03100660044006849f234500ceaa58337093e0032018c493001b0084006829d10f626b438880310e461bacafa884b0b0500c63eb865119a90036010800d047a053c1a08013890e11bc19b8010801b0084006954b00b50036031804b00260044010800d00ea00ec0298032801b0044074800703ae0d345868b610e9a0cdc01f865d001a0aa45a640138096018c024803103ae004c019803b08e218642ce92ac8027012402583a92936004c309861509ae032405785b508790126025805504a60ea430780138092004c243843c80ab012c031803304a600ec029c4870141012e025805300a9016e14e8b3c80ab0004008405380a6012c008825308de490ca6b801280a7012c0088d0900264912025c29d00c6075c033800880031f64010924508de4a1438a871d006600040384049875210fc009c71d0e4e026c17980130b49009e013804781163f74104909e807f117422c8010806700cc11c8020805700ac229844f17e500ae5f48455189d004601584930056127c01584a7010a0044403803f01f2011c0248737027e09f2024c02b094e00fc07c804b0092042cb7d80112e2202140ea8021002a021cb008028809300fc025808500421994657403f805600440428021007e122c023801d803a0b3a023c0110056021441d81d5033a050c2ef805a807f00ac008808503aa152c01f819d053a4a5a01fc08500561294008829d03aa152c02a402b810a012c0088049008e00ac07c81d5007e12a48f48081053a191434b91b50e261c6c3788086807f021402580110092011c01580f9070e42b4043951b100e00840468025028602e4163402b900e008402996c5007e018c09e802a808f021400888070042011c4698063053a32da023c04700920214008804b01225b12023c4910092012c0238049010a004441d802123a6057469a808f01f25a840344091827a011a040c1d5100e1e543ce86410121017e0ea8021090e0a7402c96c525fa052c8da4049810a012c008804900be0084243829d00ff4b9c02c821d007e28da02fd51b0021016609792e680930214008880700c6234c05c848700420b1c013c08b0416087c7ea4011810a008401380490022121c4d68063068100460138011010a008402c8e7103fe3a5202cc027010a008400880c723a60124025805900c603ba024c04b004e01fc042802723a600440108049018d009e24f8011010a00840138215043e124c86d40278022017c7f680851ce2018c02580210926009c14e91d302f9017e008804b010a008410b8493004e404477891d3015627e2008c04b00be0044040808500421974998405f84b2129c07c8441012a02c420a805e8163291c02f4095a662012c04280210cba02060408ca719910206229844519f9017e14e86488023021401080110fae012c02f806300ff0a740eb405f810a0084008804b06820a7403f40598096021401080c71bca474c03180a080970d3402f804b03ea02140048b0d0042020457580590129017e004804b0bbe2c340fa8395010a00845b1809508ce007c9f6805916ae06c4575888f2455012e042802100962d3432e8b62809707d45868447143624cc8cd893b11de0214010808115d61cbc004847500be119c3a692590512012a02fcb4f00be2cda042c3430012095c161803b010902960748008813b2bac1ba8ae281274fbc2544003869a526c0018bf08117087404e400f88fa003a043c3430e9d01b6002847d00110056327801501a1017e0dc81c9088e0e5437f86fd0852239caa7405b853a01ea008c1f70021014e029911b043e3fe2017c4a3053a12440178009298a016c3b881f528f64b14036405b892210e4b68815f29460bfc4b9402f892200ba02bc1430296270c1fe8299288d014e10596bc8093121c0194047853a290a011c22d004500e60568143045a53140f593a1011256249e3401985e20bd400c40358e4e00d401c87390d4a0122011c0ad24c9006e1a180e9000900260048b40801b03a456d400996c20034004801b08ba024c23b805680371f14586800d15d607d45328022801b2d7c004800d08f2015a006c00d00ae11d400483870f8a2c3412b81df246a251421181f508ba3162006c009161a119c565847900b500260298b610f8a2c340048aeb08ca5a444a287f7003600345718ad9263a2b5200dc01b15bd) (ReplayFast.packedGroup 4 0x474c02c401580120d0c000955f0031002e00384610016095c00083a9086e502c0a194c6801711840058014802f00c40104015875259fa005c4612936004c254895d12e60a7415083bb275e015c09694fb0cfe55ec0054013ab12127c14e800700124a14a4d801700424da4230801300320164aa580148033002401080230031003e05380ad001d002e00580088033546c03e4017a6d20d0c0044015a6d20d0c0108461004d004e9b480090686008423093f11a9a009a007c009004e552c0124009801e0054004801308ae11cc92f802f0826024c5404015807a004a007c013001e019c586400f8836003c000401396c200440038b4b0caa197401b825d0041003e00880a503a9001e0098011000e003c036800127de01ca009c00f00da00040e683a908de001c14e849f00ba10da007c00701d2177c3e6946b002209d41d4949b0ece11bc33d84a501ba0ffcaf494cb0c5a1abc389809e800f0054074801108fa00040e682750f9a177c0098767001e094c06e800723aa4a5c03d803506dd003e00a80e9002211bc23e8001039e51aca4d80db00421f342128013053a00ec007804108de016401d401580da0054009800125fa06d45018252802b005c010829d002a32da00bc015003608da00ac06d00024e8400a80890286005c6c28156802f)) (q (ReplayFast.packedGroup 3 0x2c0008737001200840038461093e1294a4d8099075210dca058143003a0144234802a8007118400580010042001c009829d001e005c013955f000612a422b80188007002c01084610026000400b800509325314a69820b043a000c84b833f1431003e230800b00020084003814300ce005400781d280171764004400588c2006c1a6800b00120d0c06b800480170084230801b298a002c00984a50946526c04b800f003e009c4c1814307d61c64493401f8042118404b8007261a2bcc105821d00061d7c00f803921320dd4032401b8932002e0058457002b004c0048343000200840038461093e0a7400a80271a9a) (q (ReplayFast.packedGroup 2 0x752002c04f00ce001c006400380220d0c01081f7000200140fb806708de000c005829d008e00243ec80632a360112005c00903ee019cb88949b02b200142378003001609c439b400b893e00a2002c005093e07dc0a18547000e502a002c1f7000a001c6a64005aa9600242378003053a4b9a001c0130006) (ReplayFast.packedGroup 0 0x24001800504ae000c0338001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34055 : (runProg 6 (evenMask 217) (s34055,get4 s34055 0) p34055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h47 h60 h64 h78 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s34055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6941,(R u1 Z4 1)⟩,⟨Z710,Z4478,Z710,Z710⟩,⟨(R u91 Z1390 91),(R Z5086 u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2198,(R Z6016 u46 46),Z2198,Z2198⟩⟩,⟨⟨(R u68 Z164 68),Z3586,Z7143,(R u68 Z164 68)⟩,⟨Z899,(R (R Z4681 u60 60) u124 124),Z899,Z899⟩,⟨(R u91 Z1596 91),(R (R Z5282 u60 60) u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2507,(R Z6278 u46 46),Z2507,Z2507⟩⟩,⟨⟨Z332,Z3786,Z7413,Z332⟩,⟨Z1082,(R (R Z4798 u78 78) u127 127),Z1082,Z1082⟩,⟨Z1818,(R (R Z5574 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6553 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u91 Z538 91),Z4073,(R Z7755 u46 46),(R u91 Z538 91)⟩,⟨(R Z1207 u32 32),Z4943,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1973,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z6784,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3413,Z7047,(R u65 Z21 65)⟩,⟨Z732,Z4533,Z732,Z732⟩,⟨Z1459,(R (R Z5156 u106 106) u127 127),Z1459,Z1459⟩,⟨(R Z2241 u111 111),(R Z6086 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u1 Z192 1),Z3635,Z7194,(R u1 Z192 1)⟩,⟨(R u91 Z952 91),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1649 96),Z5329,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2599,(R Z6334 u46 46),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z367 68),Z3832,Z7448,(R u68 Z367 68)⟩,⟨Z1114,(R Z4851 u78 78),Z1114,Z1114⟩,⟨(R u68 Z1859 68),(R (R Z5677 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6634,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4110 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4999 u60 60) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2016,(R Z5809 u126 126),Z2016,Z2016⟩,⟨(R u121 Z2939 121),Z6834,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3469,Z7072,(R u4 (R u1 Z37 1) 4)⟩,⟨Z758,(R (R (R Z4578 u60 60) u106 106) u124 124),Z758,Z758⟩,⟨Z1500,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1500,Z1500⟩,⟨Z2328,(R Z6156 u46 46),Z2328,Z2328⟩⟩,⟨⟨Z242,Z3684,Z7297,Z242⟩,⟨(R u4 Z990 4),(R Z4742 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1724,(R Z5389 u127 127),Z1724,Z1724⟩,⟨Z2645,Z6409,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z7479 u46 46),(R u65 Z422 65)⟩,⟨Z1135,(R (R (R Z4873 u60 60) u78 78) u124 124),Z1135,Z1135⟩,⟨(R u117 Z1900 117),(R Z5712 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6726,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z623,(R (R Z4177 u60 60) u124 124),Z623,Z623⟩,⟨Z1311,Z5021,Z1311,Z1311⟩,⟨(R u112 Z2058 112),(R (R Z5837 u126 126) u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z6885,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,(R Z7114 u46 46),(R u4 Z145 4)⟩,⟨(R u65 Z840 65),(R Z4616 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u47 Z2419 47),Z6236,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨Z290,Z3733,(R Z7358 u46 46),Z290⟩,⟨(R u53 Z1033 53),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1788,(R (R Z5529 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2679,Z6486,Z2679,Z2679⟩⟩,⟨⟨(R Z490 u106 106),(R Z4008 u78 78),Z7643,(R Z490 u106 106)⟩,⟨Z1172,(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127),Z1172,Z1172⟩,⟨Z1947,(R (R Z5740 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u117 Z2845 117),Z6755,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z657,(R (R Z4301 u60 60) u124 124),Z657,Z657⟩,⟨Z1340,(R (R Z5053 u120 120) u127 127),Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6910,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z6964,(R u1 Z8 1)⟩,⟨(R u47 Z714 47),(R (R Z4501 u60 60) u124 124),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1394,Z5107,Z1394,Z1394⟩,⟨Z2217,Z6038,Z2217,Z2217⟩⟩,⟨⟨(R u68 Z168 68),Z3593,Z7173,(R u68 Z168 68)⟩,⟨Z911,(R Z4693 u120 120),Z911,Z911⟩,⟨(R u96 Z1637 96),(R Z5290 u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6294,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3797,Z7428,(R u4 Z339 4)⟩,⟨Z1093,(R Z4818 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R (R Z5582 u120 120) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6562,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4080,Z7803,(R u4 Z551 4)⟩,⟨(R u96 Z1213 96),(R (R Z4949 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1977,(R (R (R (R Z5783 u60 60) u106 106) u120 120) u124 124),Z1977,Z1977⟩,⟨(R u57 Z2927 57),Z6791,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3420,Z7053,(R u65 Z25 65)⟩,⟨Z737,(R (R Z4542 u60 60) u124 124),Z737,Z737⟩,⟨Z1472,(R Z5163 u126 126),Z1472,Z1472⟩,⟨(R Z2264 u48 48),Z6114,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3642,(R Z7198 u46 46),(R u65 Z207 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1653 96),(R Z5336 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2606,Z6354,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z377 68),Z3841,Z7455,(R u68 Z377 68)⟩,⟨Z1119,(R (R Z4858 u78 78) u127 127),Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R Z5685 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6658 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4116 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5003,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2026,(R (R (R Z5814 u60 60) u124 124) u126 126),Z2026,Z2026⟩,⟨(R u121 Z2943 121),Z6842,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3475,(R Z7078 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z781 u32 32) u48 48),Z4590,(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1508,Z5199,Z1508,Z1508⟩,⟨(R Z2345 u111 111),Z6178,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨Z250,Z3692,Z7302,Z250⟩,⟨(R u68 Z1006 68),(R (R Z4747 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,(R Z5395 u126 126),Z1736,Z1736⟩,⟨Z2649,Z6426,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3884,Z7506,(R u65 Z430 65)⟩,⟨Z1151,(R (R Z4879 u78 78) u120 120),Z1151,Z1151⟩,⟨(R u117 Z1909 117),(R (R Z5716 u106 106) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨Z640,Z4220,Z640,Z640⟩,⟨Z1325,(R Z5027 u126 126),Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z3039 121),Z6891,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3536,Z7123,(R u4 Z151 4)⟩,⟨Z864,Z4626,Z864,Z864⟩,⟨Z1573,Z5259,Z1573,Z1573⟩,⟨(R (R u47 Z2423 47) u48 48),Z6248,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨Z306,Z3750,(R Z7373 u46 46),Z306⟩,⟨(R u117 Z1053 117),(R (R Z4780 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,(R (R Z5539 u60 60) u124 124),Z1796,Z1796⟩,⟨Z2695,Z6514,Z2695,Z2695⟩⟩,⟨⟨(R Z514 u27 27),(R Z4020 u78 78),Z7647,(R Z514 u27 27)⟩,⟨Z1177,Z4910,Z1177,Z1177⟩,⟨Z1954,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1954,Z1954⟩,⟨Z2869,Z6764,Z2869,Z2869⟩⟩,⟨⟨Z664,(R Z4310 u127 127),Z664,Z664⟩,⟨(R u91 Z1373 91),Z5057,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2131 u106 106),Z5974,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u47 Z3231 47),Z6915,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,Z6992,(R u1 Z12 1)⟩,⟨(R u47 Z718 47),(R Z4509 u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5134 u120 120),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2225,Z6046,Z2225,Z2225⟩⟩,⟨⟨(R u68 Z172 68),Z3606,Z7182,(R u68 Z172 68)⟩,⟨Z917,(R (R Z4700 u60 60) u124 124),Z917,Z917⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5302 u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6309,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,Z7435,(R u4 Z346 4)⟩,⟨Z1100,(R (R Z4825 u78 78) u127 127),Z1100,Z1100⟩,⟨(R u4 Z1836 4),(R (R Z5586 u126 126) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6588 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4088,(R Z7819 u46 46),(R u4 Z560 4)⟩,⟨(R Z1231 u120 120),Z4973,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u47 Z1988 47),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u121 Z2931 121),Z6808,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,Z7059,(R u65 Z29 65)⟩,⟨Z745,(R Z4552 u127 127),Z745,Z745⟩,⟨Z1481,(R Z5170 u126 126),Z1481,Z1481⟩,⟨(R u112 Z2273 112),Z6126,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7248,(R u65 Z214 65)⟩,⟨(R u4 Z976 4),(R (R Z4730 u126 126) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z5368,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6370,Z2610,Z2610⟩⟩,⟨⟨Z387,Z3868,Z7462,Z387⟩,⟨Z1123,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1123,Z1123⟩,⟨(R u53 Z1877 53),(R (R Z5699 u60 60) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),(R Z6694 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,⟨(R u121 Z1280 121),(R Z5010 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,(R Z5824 u120 120),Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z6848,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,(R Z7091 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z790 96),Z4604,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1518,Z5224,Z1518,Z1518⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6202,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩⟩,⟨⟨Z264,Z3713,Z7321,Z264⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1760 u106 106),(R Z5410 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,Z6453,Z2665,Z2665⟩⟩,⟨⟨Z453,(R Z3975 u78 78),(R Z7527 u46 46),Z453⟩,⟨Z1157,(R (R (R Z4891 u60 60) u78 78) u124 124),Z1157,Z1157⟩,⟨(R u117 Z1917 117),(R Z5721 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),Z6740,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4243 u60 60) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1330,(R Z5034 u126 126),Z1330,Z1330⟩,⟨(R u57 Z2086 57),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6897 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3550,Z7131,(R u4 Z155 4)⟩,⟨Z879,(R Z4635 u120 120),Z879,Z879⟩,⟨(R u96 Z1581 96),(R Z5267 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6256,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨Z317,Z3763,(R Z7393 u46 46),Z317⟩,⟨(R u117 Z1062 117),(R Z4785 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1803,Z1803⟩,⟨(R Z2715 u120 120),Z6536,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7674 u46 46),(R Z519 u27 27)⟩,⟨Z1181,(R Z4919 u126 126),Z1181,Z1181⟩,⟨Z1965,(R (R Z5752 u126 126) u127 127),Z1965,Z1965⟩,⟨(R Z2881 u64 64),Z6770,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4402,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u91 Z1379 91),(R (R Z5070 u60 60) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z5989,Z2152,Z2152⟩,⟨Z3321,Z6932,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3386,(R Z7023 u46 46),(R u1 Z16 1)⟩,⟨Z722,Z4520,Z722,Z722⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5139,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2237 u111 111),Z6062,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3613,Z7190,(R u1 Z176 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5309 u120 120) u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2581,Z6318,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z353 4),Z3828,Z7442,(R u4 Z353 4)⟩,⟨Z1107,(R (R (R Z4846 u60 60) u78 78) u124 124),Z1107,Z1107⟩,⟨(R u68 Z1851 68),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6610,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4101,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1245 57),(R Z4978 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2007,(R Z5795 u127 127),Z2007,Z2007⟩,⟨(R u121 Z2935 121),Z6823,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3446,Z7066,(R u65 Z33 65)⟩,⟨(R Z754 u111 111),(R Z4566 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1496,(R Z5186 u127 127),Z1496,Z1496⟩,⟨(R u47 Z2306 47),Z6142,(R u47 Z2306 47),(R u47 Z2306 47)⟩⟩,⟨⟨Z228,Z3674,(R Z7283 u46 46),Z228⟩,⟨(R u4 Z984 4),(R Z4737 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,(R (R Z5381 u106 106) u127 127),Z1706,Z1706⟩,⟨Z2634,(R Z6386 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R Z7470 u46 46),(R u1 Z398 1)⟩,⟨Z1127,(R Z4868 u78 78),Z1127,Z1127⟩,⟨(R u53 Z1885 53),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6720,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z615,(R Z4150 u106 106),Z615,Z615⟩,⟨Z1299,(R (R Z5017 u106 106) u120 120),Z1299,Z1299⟩,⟨(R Z2052 u48 48),(R (R (R Z5832 u60 60) u120 120) u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2955 57),Z6854,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,Z7107,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R Z4610 u60 60) u124 124),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 Z1528 96),(R Z5231 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2415 47),(R Z6218 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨Z277,Z3727,(R Z7349 u46 46),Z277⟩,⟨Z1023,(R (R Z4758 u78 78) u106 106),Z1023,Z1023⟩,⟨(R Z1764 u106 106),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2670,Z6461,Z2670,Z2670⟩⟩,⟨⟨Z464,(R Z3987 u78 78),Z7586,Z464⟩,⟨Z1162,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z1162,Z1162⟩,⟨Z1928,(R Z5728 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2820 53),Z6746,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4278,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1336,(R Z5046 u127 127),Z1336,Z1336⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6906,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3581,Z7137,(R u68 Z160 68)⟩,⟨Z888,(R Z4642 u126 126),Z888,Z888⟩,⟨(R u96 Z1587 96),(R (R Z5275 u106 106) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u112 Z2498 112),Z6266,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z327,Z3780,Z7402,Z327⟩,⟨(R u117 Z1069 117),(R Z4794 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,Z5560,Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6545,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4052,Z7736,(R u91 Z529 91)⟩,⟨Z1195,(R Z4935 u126 126),Z1195,Z1195⟩,⟨Z1969,(R (R Z5759 u106 106) u126 126),Z1969,Z1969⟩,⟨(R u57 Z2916 57),Z6777,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z706,(R Z4418 u127 127),Z706,Z706⟩,⟨(R u91 Z1386 91),Z5077,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2162 u46 46),Z6002,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3337,Z6936,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z6942 u46 46),(R u1 Z5 1)⟩,⟨Z711,Z4482,Z711,Z711⟩,⟨(R u91 Z1391 91),(R Z5087 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2200 47),Z6022,(R u47 Z2200 47),(R u47 Z2200 47)⟩⟩,⟨⟨(R u68 Z165 68),Z3587,Z7152,(R u68 Z165 68)⟩,⟨Z901,(R Z4686 u126 126),Z901,Z901⟩,⟨(R u96 Z1634 96),(R Z5283 u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6280 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z333,Z3787,Z7423,Z333⟩,⟨Z1087,(R Z4814 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R Z5576 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6554 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z541,Z4074,(R Z7764 u46 46),Z541⟩,⟨(R Z1208 u32 32),Z4946,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1974,(R (R Z5778 u106 106) u127 127),Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3415,Z7048,(R u65 Z22 65)⟩,⟨Z733,Z4534,Z733,Z733⟩,⟨Z1469,Z5157,Z1469,Z1469⟩,⟨Z2242,Z6094,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z193 1),Z3637,Z7195,(R u1 Z193 1)⟩,⟨(R u91 Z954 91),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5330 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2600,(R Z6336 u46 46),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z371 68),Z3833,(R Z7449 u46 46),(R u68 Z371 68)⟩,⟨Z1115,(R (R Z4855 u78 78) u120 120),Z1115,Z1115⟩,⟨(R u68 Z1860 68),(R Z5678 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z6638 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4111 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1268 121),(R Z5000 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2022,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2022,Z2022⟩,⟨(R u121 Z2940 121),(R Z6835 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3470,Z7073,(R u4 (R u1 Z38 1) 4)⟩,⟨Z760,(R (R (R Z4580 u60 60) u106 106) u124 124),Z760,Z760⟩,⟨Z1505,(R (R Z5192 u126 126) u127 127),Z1505,Z1505⟩,⟨Z2330,Z6162,Z2330,Z2330⟩⟩,⟨⟨Z243,Z3689,Z7298,Z243⟩,⟨(R u68 Z999 68),(R Z4743 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z5391,Z1729,Z1729⟩,⟨Z2646,Z6410,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z7484 u46 46),(R u65 Z424 65)⟩,⟨Z1137,(R (R Z4874 u78 78) u126 126),Z1137,Z1137⟩,⟨(R u117 Z1903 117),(R (R Z5713 u106 106) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),(R Z6727 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z637,(R (R Z4178 u60 60) u124 124),Z637,Z637⟩,⟨Z1313,Z5023,Z1313,Z1313⟩,⟨Z2060,(R (R Z5854 u60 60) u124 124),Z2060,Z2060⟩,⟨(R u57 Z3010 57),Z6886,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3531,Z7118,(R u4 Z148 4)⟩,⟨(R u65 Z845 65),(R Z4617 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R (R Z5255 u60 60) u124 124),Z1567,Z1567⟩,⟨(R u47 Z2420 47),Z6238,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨Z291,Z3738,Z7362,Z291⟩,⟨(R u53 Z1038 53),(R (R Z4766 u78 78) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,(R Z5531 u127 127),Z1789,Z1789⟩,⟨Z2689,Z6493,Z2689,Z2689⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4010 u78 78) u106 106),Z7644,(R (R Z491 u78 78) u106 106)⟩,⟨Z1174,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1174,Z1174⟩,⟨(R Z1948 u46 46),(R Z5743 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),Z6758,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z658,(R (R Z4302 u60 60) u124 124),Z658,Z658⟩,⟨(R u91 Z1369 91),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3183 u46 46),Z6911,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6972,(R u1 Z9 1)⟩,⟨(R u47 Z715 47),(R (R Z4502 u60 60) u124 124),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5112 u60 60) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2219,Z6040,Z2219,Z2219⟩⟩,⟨⟨(R u68 Z169 68),Z3594,Z7176,(R u68 Z169 68)⟩,⟨Z913,(R (R Z4697 u60 60) u124 124),Z913,Z913⟩,⟨(R u96 Z1638 96),(R Z5291 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R Z7430 u46 46),(R u4 Z340 4)⟩,⟨Z1095,(R (R Z4822 u78 78) u120 120),Z1095,Z1095⟩,⟨(R u4 Z1831 4),(R (R Z5583 u120 120) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6570,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4083 u106 106),Z7806,(R u4 Z554 4)⟩,⟨(R u96 Z1216 96),(R Z4950 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z1982 47),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2928 57),Z6796,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,Z7056,(R u65 Z26 65)⟩,⟨Z739,(R (R Z4543 u60 60) u124 124),Z739,Z739⟩,⟨Z1473,(R Z5164 u127 127),Z1473,Z1473⟩,⟨(R Z2266 u60 60),Z6118,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3644,Z7200,(R u65 Z208 65)⟩,⟨Z966,(R (R (R Z4727 u60 60) u124 124) u127 127),Z966,Z966⟩,⟨(R u1 Z1663 1),(R (R Z5337 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6358,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z378 68),Z3854,Z7456,(R u68 Z378 68)⟩,⟨Z1120,(R (R Z4859 u78 78) u106 106),Z1120,Z1120⟩,⟨Z1865,(R Z5686 u127 127),Z1865,Z1865⟩,⟨Z2753,Z6666,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z590 68),(R Z4118 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5006,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2027 u111 111),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),Z6843,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z782 u32 32) u48 48),Z4592,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1509,Z5203,Z1509,Z1509⟩,⟨Z2346,Z6182,Z2346,Z2346⟩⟩,⟨⟨Z251,Z3694,(R Z7303 u46 46),Z251⟩,⟨(R u68 Z1008 68),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1738,(R (R Z5405 u60 60) u124 124),Z1738,Z1738⟩,⟨Z2660,(R Z6434 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z431 65),Z3886,Z7510,(R u65 Z431 65)⟩,⟨Z1153,(R (R (R Z4880 u60 60) u78 78) u124 124),Z1153,Z1153⟩,⟨(R u117 Z1911 117),Z5717,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),Z6737,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z641,Z4233,Z641,Z641⟩,⟨Z1326,(R Z5028 u127 127),Z1326,Z1326⟩,⟨(R u112 Z2071 112),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6892,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,(R Z7124 u46 46),(R u4 Z152 4)⟩,⟨Z869,Z4629,Z869,Z869⟩,⟨(R (R Z1574 u27 27) u32 32),Z5260,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u112 Z2491 112),Z6250,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z310,Z3754,(R Z7379 u46 46),Z310⟩,⟨(R u117 Z1056 117),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z5540 u126 126),Z1797,Z1797⟩,⟨Z2696,(R Z6518 u46 46),Z2696,Z2696⟩⟩,⟨⟨Z515,(R Z4029 u78 78),(R Z7648 u46 46),Z515⟩,⟨Z1178,Z4912,Z1178,Z1178⟩,⟨Z1959,(R (R Z5749 u120 120) u127 127),Z1959,Z1959⟩,⟨Z2875,Z6767,Z2875,Z2875⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨(R u91 Z1375 91),Z5062,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2140,Z5978,Z2140,Z2140⟩,⟨(R Z3233 u64 64),Z6917,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z7003,(R u1 Z13 1)⟩,⟨Z719,(R Z4510 u127 127),Z719,Z719⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5135 u60 60) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩⟩,⟨⟨(R u68 Z173 68),Z3608,(R Z7184 u46 46),(R u68 Z173 68)⟩,⟨(R Z938 u27 27),(R Z4701 u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5303 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2560,Z6310,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z347 4),Z3809,Z7438,(R u4 Z347 4)⟩,⟨Z1101,(R Z4838 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z5654,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6594,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4092,(R Z7823 u46 46),(R u4 Z561 4)⟩,⟨Z1235,(R Z4975 u120 120),Z1235,Z1235⟩,⟨(R u47 Z1995 47),(R Z5792 u120 120),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2932 121),Z6809,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,Z7062,(R u65 Z30 65)⟩,⟨Z748,(R Z4554 u106 106),Z748,Z748⟩,⟨Z1487,(R Z5171 u127 127),Z1487,Z1487⟩,⟨(R u112 Z2275 112),Z6129,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R Z7253 u46 46),(R u65 Z218 65)⟩,⟨(R u4 Z978 4),(R (R Z4732 u126 126) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),(R (R Z5370 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6374,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R Z7464 u46 46),(R u1 Z389 1)⟩,⟨Z1124,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R Z5701 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6714,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z602,Z4127,Z602,Z602⟩,⟨Z1288,(R Z5011 u127 127),Z1288,Z1288⟩,⟨Z2033,(R (R Z5825 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2952 57),Z6850,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3496,Z7096,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z792 96),(R Z4606 u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1519,(R Z5225 u106 106),Z1519,Z1519⟩,⟨(R u47 Z2412 47),Z6206,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨Z270,Z3719,(R Z7328 u46 46),Z270⟩,⟨(R u68 Z1015 68),(R Z4754 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1761,Z1761⟩,⟨Z2666,Z6454,Z2666,Z2666⟩⟩,⟨⟨Z459,(R Z3976 u78 78),Z7567,Z459⟩,⟨Z1158,(R (R Z4893 u78 78) u127 127),Z1158,Z1158⟩,⟨Z1919,(R (R Z5722 u60 60) u124 124),Z1919,Z1919⟩,⟨(R u53 Z2817 53),Z6742,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z647 u78 78),Z4266,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1331,Z5042,Z1331,Z1331⟩,⟨(R u57 Z2089 57),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6901,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3553,Z7132,(R u4 Z156 4)⟩,⟨Z882,(R (R Z4637 u60 60) u124 124),Z882,Z882⟩,⟨(R u96 Z1582 96),(R Z5268 u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u112 Z2495 112),Z6258,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z321,Z3775,Z7399,Z321⟩,⟨(R u117 Z1064 117),(R Z4788 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R (R Z5550 u106 106) u127 127),Z1805,Z1805⟩,⟨(R Z2716 u124 124),Z6537,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4042 u78 78) u126 126),(R Z7693 u46 46),(R u91 Z522 91)⟩,⟨Z1182,(R Z4920 u127 127),Z1182,Z1182⟩,⟨Z1966,(R Z5756 u106 106),Z1966,Z1966⟩,⟨Z2882,Z6773,Z2882,Z2882⟩⟩,⟨⟨(R Z677 u46 46),Z4404,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u91 Z1381 91),(R Z5071 u126 126),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2157 u46 46),Z5990,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,Z6933,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,Z7038,(R u1 Z17 1)⟩,⟨(R u47 Z723 47),Z4522,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1447,Z5140,Z1447,Z1447⟩,⟨(R Z2238 u111 111),Z6070,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3620,Z7191,(R u1 Z180 1)⟩,⟨(R Z943 u27 27),(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1646 96),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2582,Z6322,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z361 68),Z3829,Z7444,(R u68 Z361 68)⟩,⟨Z1108,(R (R Z4847 u78 78) u126 126),Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R (R Z5671 u106 106) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z6614 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4103,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z1253 57),Z4991,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,Z5802,Z2009,Z2009⟩,⟨(R u121 Z2936 121),(R Z6825 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7068,(R u65 Z34 65)⟩,⟨(R Z755 u111 111),(R Z4569 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1497,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1497,Z1497⟩,⟨(R u47 Z2310 47),Z6146,(R u47 Z2310 47),(R u47 Z2310 47)⟩⟩,⟨⟨Z230,Z3675,Z7293,Z230⟩,⟨(R u4 Z986 4),(R Z4739 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,Z5385,Z1712,Z1712⟩,⟨Z2635,Z6394,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7474,(R u65 Z415 65)⟩,⟨Z1128,(R Z4870 u78 78),Z1128,Z1128⟩,⟨(R u53 Z1887 53),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2761 53),Z6721,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,⟨Z1300,(R (R (R Z5018 u60 60) u106 106) u124 124),Z1300,Z1300⟩,⟨Z2053,(R (R Z5834 u120 120) u127 127),Z2053,Z2053⟩,⟨(R u57 Z2956 57),(R Z6870 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3503,Z7108,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z814 1),(R (R Z4611 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,(R (R Z5232 u60 60) u124 124),Z1531,Z1531⟩,⟨(R u47 Z2416 47),(R Z6220 u46 46),(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R Z279 u78 78),Z3729,Z7353,(R Z279 u78 78)⟩,⟨(R u53 Z1027 53),(R Z4760 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1765,Z1765⟩,⟨Z2672,Z6462,Z2672,Z2672⟩⟩,⟨⟨Z469,(R Z3988 u78 78),Z7633,Z469⟩,⟨Z1163,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1163,Z1163⟩,⟨Z1937,(R (R Z5729 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6748,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z653,Z4282,Z653,Z653⟩,⟨Z1337,(R (R Z5048 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u57 Z2100 57),Z5914,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6907,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3582,Z7139,(R u68 Z161 68)⟩,⟨Z890,(R Z4646 u127 127),Z890,Z890⟩,⟨(R u91 Z1590 91),(R (R Z5276 u106 106) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6270,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨Z328,Z3782,Z7405,Z328⟩,⟨Z1070,(R (R Z4795 u78 78) u120 120),Z1070,Z1070⟩,⟨Z1815,(R (R Z5563 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6546,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u91 Z531 91),Z4056,(R Z7737 u46 46),(R u91 Z531 91)⟩,⟨Z1198,(R Z4936 u127 127),Z1198,Z1198⟩,⟨Z1970,(R (R Z5760 u106 106) u127 127),Z1970,Z1970⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨(R u91 Z1387 91),Z5079,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z6944,(R u1 Z6 1)⟩,⟨(R u47 Z712 47),Z4493,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2207 47),Z6030,(R u47 Z2207 47),(R u47 Z2207 47)⟩⟩,⟨⟨(R u68 Z166 68),Z3589,(R Z7159 u46 46),(R u68 Z166 68)⟩,⟨Z903,(R Z4690 u127 127),Z903,Z903⟩,⟨(R u96 Z1635 96),(R Z5284 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6286,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3789,Z7424,Z334⟩,⟨Z1088,(R Z4815 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1825 4),(R (R Z5578 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6556 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z546,Z4077,Z7797,Z546⟩,⟨Z1209,Z4947,Z1209,Z1209⟩,⟨Z1975,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1975,Z1975⟩,⟨(R u57 Z2925 57),Z6788,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7049 u46 46),(R u65 Z23 65)⟩,⟨Z734,(R Z4538 u120 120),Z734,Z734⟩,⟨Z1470,Z5160,Z1470,Z1470⟩,⟨Z2244,Z6106,Z2244,Z2244⟩⟩,⟨⟨(R u65 Z202 65),Z3639,Z7196,(R u65 Z202 65)⟩,⟨Z956,(R (R (R Z4724 u60 60) u124 124) u126 126),Z956,Z956⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5331,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2601,Z6342,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z372 68),Z3837,Z7451,(R u68 Z372 68)⟩,⟨Z1116,(R (R (R Z4856 u60 60) u78 78) u124 124),Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z5679 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z6646,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4112 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1270 121),(R Z5001 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2024 u111 111),(R (R Z5812 u120 120) u126 126),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2941 121),Z6839,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3471,Z7076,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z779 u32 32),(R (R Z4585 u106 106) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1506,Z5194,Z1506,Z1506⟩,⟨(R Z2342 u111 111),Z6170,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨Z248,Z3690,Z7299,Z248⟩,⟨(R u68 Z1002 68),(R Z4745 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,(R Z5393 u120 120),Z1734,Z1734⟩,⟨Z2647,Z6418,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z427 65),Z3882,Z7501,(R u65 Z427 65)⟩,⟨Z1140,(R (R Z4875 u78 78) u127 127),Z1140,Z1140⟩,⟨(R u117 Z1905 117),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z6732,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z638,(R Z4182 u126 126),Z638,Z638⟩,⟨Z1316,(R Z5025 u120 120),Z1316,Z1316⟩,⟨(R u112 Z2061 112),(R Z5856 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3011 57),Z6888,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3533,Z7119,(R u4 Z149 4)⟩,⟨(R u65 Z849 65),(R Z4618 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R Z5257 u127 127),Z1568,Z1568⟩,⟨(R u47 Z2421 47),Z6242,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨Z302,Z3739,Z7364,Z302⟩,⟨(R u53 Z1041 53),(R (R Z4767 u78 78) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1790,Z5533,Z1790,Z1790⟩,⟨(R Z2690 u60 60),Z6494,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4014 u78 78),Z7645,(R (R Z492 u78 78) u106 106)⟩,⟨Z1175,Z4905,Z1175,Z1175⟩,⟨(R Z1949 u46 46),(R (R Z5744 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z6760 u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨Z660,(R (R Z4304 u60 60) u124 124),Z660,Z660⟩,⟨(R u91 Z1370 91),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6912,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,Z6973,(R u1 Z10 1)⟩,⟨Z716,(R (R Z4504 u60 60) u124 124),Z716,Z716⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5113 u126 126),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩⟩,⟨⟨(R u68 Z170 68),Z3595,Z7178,(R u68 Z170 68)⟩,⟨Z914,(R (R Z4698 u60 60) u124 124),Z914,Z914⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5298,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7432,(R u4 Z341 4)⟩,⟨Z1098,(R (R (R Z4823 u60 60) u78 78) u124 124),Z1098,Z1098⟩,⟨(R u4 Z1833 4),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6578,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4084 u106 106),Z7810,(R u4 Z555 4)⟩,⟨(R u96 Z1219 96),(R Z4951 u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1984,(R (R (R (R Z5786 u60 60) u106 106) u124 124) u126 126),Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,Z7057,(R u65 Z27 65)⟩,⟨Z742,(R Z4546 u126 126),Z742,Z742⟩,⟨Z1476,(R Z5168 u120 120),Z1476,Z1476⟩,⟨(R (R Z2267 u48 48) u60 60),Z6121,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7228,(R u65 Z212 65)⟩,⟨Z970,(R (R (R Z4728 u60 60) u124 124) u127 127),Z970,Z970⟩,⟨(R u65 Z1689 65),(R Z5338 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6361,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z379 68),Z3861,(R Z7457 u46 46),(R u68 Z379 68)⟩,⟨Z1121,(R (R Z4862 u78 78) u106 106),Z1121,Z1121⟩,⟨Z1871,(R Z5694 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6674 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4119 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5008 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2028 u111 111),(R (R Z5816 u126 126) u127 127),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2945 121),(R Z6844 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7083,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z783 u32 32) u48 48),Z4598,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1510,(R (R Z5205 u60 60) u124 124),Z1510,Z1510⟩,⟨(R Z2347 u111 111),Z6193,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z254,Z3696,Z7305,Z254⟩,⟨(R u68 Z1010 68),(R (R Z4749 u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,(R Z5407 u127 127),Z1744,Z1744⟩,⟨Z2661,Z6442,Z2661,Z2661⟩⟩,⟨⟨Z436,Z3954,(R Z7518 u46 46),Z436⟩,⟨Z1155,(R (R Z4881 u78 78) u126 126),Z1155,Z1155⟩,⟨(R u117 Z1913 117),Z5719,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z6738,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z644,(R (R Z4241 u60 60) u124 124),Z644,Z644⟩,⟨Z1328,Z5030,Z1328,Z1328⟩,⟨(R Z2079 u120 120),(R (R (R Z5863 u60 60) u120 120) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6895,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3547,Z7128,(R u4 Z153 4)⟩,⟨Z873,Z4630,Z873,Z873⟩,⟨(R (R Z1576 u27 27) u32 32),Z5262,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6253,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨Z315,Z3756,(R Z7384 u46 46),Z315⟩,⟨(R u117 Z1058 117),(R (R Z4782 u78 78) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,(R Z5541 u127 127),Z1799,Z1799⟩,⟨(R (R Z2713 u120 120) u124 124),Z6526,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4037 u60 60) u78 78) u124 124),Z7650,(R Z517 u27 27)⟩,⟨Z1179,Z4913,Z1179,Z1179⟩,⟨Z1961,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1961,Z1961⟩,⟨Z2878,Z6768,Z2878,Z2878⟩⟩,⟨⟨Z669,(R Z4382 u106 106),Z669,Z669⟩,⟨(R u91 Z1376 91),(R Z5063 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2150,Z5982,Z2150,Z2150⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3384,(R Z7005 u46 46),(R u1 Z14 1)⟩,⟨(R u47 Z720 47),(R Z4514 u106 106),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u91 Z1423 91),(R Z5136 u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2235,Z6058,Z2235,Z2235⟩⟩,⟨⟨(R u68 Z174 68),Z3609,Z7186,(R u68 Z174 68)⟩,⟨Z940,(R Z4705 u127 127),Z940,Z940⟩,⟨(R u96 Z1643 96),(R (R Z5304 u60 60) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2576,Z6312,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z351 4),Z3823,Z7439,(R u4 Z351 4)⟩,⟨Z1103,(R Z4840 u78 78),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z5655,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z6602,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4097,(R Z7828 u46 46),(R u4 Z563 4)⟩,⟨(R u57 Z1242 57),(R (R Z4976 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2000,(R (R Z5793 u60 60) u124 124),Z2000,Z2000⟩,⟨(R u121 Z2933 121),Z6819,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,Z7063,(R u65 Z31 65)⟩,⟨Z752,(R Z4556 u106 106),Z752,Z752⟩,⟨Z1490,(R (R Z5180 u60 60) u124 124),Z1490,Z1490⟩,⟨(R (R Z2292 u106 106) u124 124),Z6130,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3671,(R Z7261 u46 46),(R u65 Z219 65)⟩,⟨(R u4 Z980 4),(R Z4734 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),(R Z5371 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6378,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3874,Z7468,(R u1 Z392 1)⟩,⟨Z1125,(R (R (R Z4866 u78 78) u106 106) u126 126),Z1125,Z1125⟩,⟨(R u53 Z1881 53),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),Z6716,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z603,Z4142,Z603,Z603⟩,⟨Z1290,(R Z5012 u106 106),Z1290,Z1290⟩,⟨Z2040,(R (R Z5829 u60 60) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2953 57),Z6851,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,Z7097,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u112 Z793 112),(R Z4608 u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1520,Z5226,Z1520,Z1520⟩,⟨(R u47 Z2413 47),Z6210,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R Z275 u78 78),Z3725,Z7333,(R Z275 u78 78)⟩,⟨(R u68 Z1016 68),(R Z4756 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1762 u106 106),(R (R Z5413 u120 120) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6455,Z2667,Z2667⟩⟩,⟨⟨Z461,(R Z3978 u78 78),Z7568,Z461⟩,⟨Z1160,(R (R (R Z4895 u60 60) u78 78) u124 124),Z1160,Z1160⟩,⟨Z1924,(R Z5723 u126 126),Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6743,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4270,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1334,(R (R Z5044 u60 60) u124 124),Z1334,Z1334⟩,⟨(R u57 Z2091 57),(R (R (R (R Z5869 u60 60) u120 120) u124 124) u126 126),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6902,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,(R Z7133 u46 46),(R u4 Z157 4)⟩,⟨Z885,(R (R Z4638 u60 60) u124 124),Z885,Z885⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5272 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6260,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨Z322,Z3776,Z7400,Z322⟩,⟨(R u117 Z1065 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,(R (R Z5556 u60 60) u124 124),Z1808,Z1808⟩,⟨(R (R Z2717 u120 120) u124 124),Z6538,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z523,(R (R Z4046 u78 78) u127 127),Z7733,Z523⟩,⟨Z1186,(R Z4933 u120 120),Z1186,Z1186⟩,⟨Z1967,(R (R Z5757 u106 106) u120 120),Z1967,Z1967⟩,⟨(R Z2883 u64 64),Z6774,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4409 u60 60) u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u91 Z1384 91),(R Z5072 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2159 u46 46),Z5994,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,Z7043,(R u1 Z18 1)⟩,⟨(R u47 Z724 47),Z4524,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1450,(R (R Z5145 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2239,Z6078,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z182 1),Z3632,Z7192,(R u1 Z182 1)⟩,⟨(R u91 Z945 91),(R (R Z4718 u120 120) u127 127),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2585,Z6326,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z365 68),Z3830,Z7445,(R u68 Z365 68)⟩,⟨Z1110,(R (R Z4848 u78 78) u127 127),Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z5672,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4108 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1254 57),Z4993,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,(R (R Z5804 u60 60) u124 124),Z2010,Z2010⟩,⟨(R u121 Z2937 121),Z6829,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z7070,Z35⟩,⟨(R Z756 u111 111),(R (R Z4574 u106 106) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1498,(R (R Z5189 u120 120) u127 127),Z1498,Z1498⟩,⟨(R Z2320 u46 46),Z6150,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z236,Z3677,Z7295,Z236⟩,⟨(R u4 Z987 4),(R Z4740 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1718,(R (R Z5387 u60 60) u124 124),Z1718,Z1718⟩,⟨Z2636,Z6402,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z7475 u46 46),(R u65 Z418 65)⟩,⟨Z1129,(R Z4871 u78 78),Z1129,Z1129⟩,⟨(R u53 Z1888 53),(R (R Z5707 u126 126) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),Z6722,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z621,Z4169,Z621,Z621⟩,⟨Z1302,(R (R Z5019 u106 106) u126 126),Z1302,Z1302⟩,⟨(R Z2055 u48 48),(R (R (R Z5835 u60 60) u124 124) u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2981 121),(R Z6874 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,Z7109,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z817 1),(R (R Z4612 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1537 96),(R Z5233 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u47 Z2417 47),Z6226,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R Z280 u78 78),Z3730,Z7356,(R Z280 u78 78)⟩,⟨(R u53 Z1030 53),(R Z4763 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,(R (R Z5417 u126 126) u127 127),Z1782,Z1782⟩,⟨Z2673,Z6470,Z2673,Z2673⟩⟩,⟨⟨(R Z487 u78 78),(R Z3994 u78 78),Z7637,(R Z487 u78 78)⟩,⟨Z1165,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1165,Z1165⟩,⟨(R Z1945 u46 46),(R Z5730 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),Z6749,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z654,Z4293,Z654,Z654⟩,⟨Z1338,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1338,Z1338⟩,⟨(R u57 Z2102 57),Z5947,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3180 u64 64),Z6908,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3583,Z7140,(R u68 Z162 68)⟩,⟨Z895,Z4673,Z895,Z895⟩,⟨(R u91 Z1591 91),Z5277,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6272,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨Z329,Z3783,(R Z7407 u46 46),Z329⟩,⟨Z1076,(R (R (R Z4796 u60 60) u78 78) u124 124),Z1076,Z1076⟩,⟨Z1816,(R Z5564 u126 126),Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6549,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z532,Z4058,Z7739,Z532⟩,⟨(R Z1203 u32 32),Z4938,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1971,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z708,(R Z4474 u106 106),Z708,Z708⟩,⟨(R u91 Z1388 91),Z5080,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2194 47),Z6010,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z6961,(R u1 Z7 1)⟩,⟨Z713,Z4494,Z713,Z713⟩,⟨(R u91 Z1393 91),Z5106,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2213,Z6034,Z2213,Z2213⟩⟩,⟨⟨(R u68 Z167 68),Z3591,(R Z7168 u46 46),(R u68 Z167 68)⟩,⟨Z908,(R Z4692 u127 127),Z908,Z908⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5289 u60 60) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6288,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3794,Z7425,(R u4 Z335 4)⟩,⟨Z1090,(R Z4817 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6561,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4079,Z7801,(R u4 Z548 4)⟩,⟨(R u96 Z1210 96),(R Z4948 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1976,(R (R Z5782 u106 106) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R Z6789 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3418,Z7051,(R u65 Z24 65)⟩,⟨Z736,(R (R Z4541 u60 60) u124 124),Z736,Z736⟩,⟨Z1471,(R (R Z5162 u60 60) u124 124),Z1471,Z1471⟩,⟨Z2246,Z6110,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z206 65),Z3641,Z7197,(R u65 Z206 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4725 u60 60) u124 124) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5332,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2602,Z6350,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z373 68),Z3839,Z7453,(R u68 Z373 68)⟩,⟨Z1118,(R (R Z4857 u78 78) u126 126),Z1118,Z1118⟩,⟨(R u68 Z1863 68),(R (R Z5684 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6654,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4113 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1271 121),(R Z5002 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2025 u111 111),(R (R Z5813 u120 120) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2942 121),Z6840,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3472,Z7077,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z780 u48 48),(R (R Z4586 u106 106) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1507,Z5197,Z1507,Z1507⟩,⟨(R Z2344 u111 111),Z6174,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z249,Z3691,Z7301,Z249⟩,⟨(R u68 Z1004 68),(R Z4746 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,(R (R Z5394 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2648,Z6422,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z428 65),Z3883,Z7502,(R u65 Z428 65)⟩,⟨Z1146,(R Z4878 u78 78),Z1146,Z1146⟩,⟨(R u117 Z1907 117),(R (R Z5715 u106 106) u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2805 u120 120) u126 126),Z6733,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z639,(R Z4186 u127 127),Z639,Z639⟩,⟨Z1320,(R (R Z5026 u60 60) u124 124),Z1320,Z1320⟩,⟨(R u112 Z2065 112),(R (R Z5859 u120 120) u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3013 57),Z6890,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3534,Z7122,(R u4 Z150 4)⟩,⟨Z859,(R Z4620 u127 127),Z859,Z859⟩,⟨Z1569,(R Z5258 u106 106),Z1569,Z1569⟩,⟨(R (R u47 Z2422 47) u48 48),Z6246,(R (R u47 Z2422 47) u48 48),(R (R u47 Z2422 47) u48 48)⟩⟩,⟨⟨Z303,Z3741,(R Z7366 u46 46),Z303⟩,⟨(R u53 Z1043 53),(R Z4775 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1791,Z5534,Z1791,Z1791⟩,⟨(R Z2691 u60 60),Z6502,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z493,(R Z4016 u78 78),Z7646,Z493⟩,⟨Z1176,Z4907,Z1176,Z1176⟩,⟨(R Z1950 u46 46),(R Z5746 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2865,Z6762,Z2865,Z2865⟩⟩,⟨⟨Z663,(R Z4306 u126 126),Z663,Z663⟩,⟨(R u91 Z1372 91),(R (R Z5056 u126 126) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2128 121),Z5970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u47 Z3230 47),(R Z6913 u46 46),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z6976,(R u1 Z11 1)⟩,⟨Z717,(R Z4506 u126 126),Z717,Z717⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z5114 u127 127),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2224,Z6044,Z2224,Z2224⟩⟩,⟨⟨(R u68 Z171 68),Z3596,Z7179,(R u68 Z171 68)⟩,⟨Z915,(R (R Z4699 u60 60) u124 124),Z915,Z915⟩,⟨(R u96 Z1640 96),(R (R Z5300 u60 60) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,Z7434,(R u4 Z345 4)⟩,⟨Z1099,(R (R Z4824 u78 78) u126 126),Z1099,Z1099⟩,⟨(R u4 Z1834 4),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6586 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4087,Z7818,(R u4 Z557 4)⟩,⟨(R u96 Z1222 96),Z4970,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z1986 47),(R (R (R (R Z5787 u60 60) u106 106) u124 124) u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2930 121),(R Z6802 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,Z7058,(R u65 Z28 65)⟩,⟨Z743,(R Z4550 u127 127),Z743,Z743⟩,⟨Z1479,(R (R Z5169 u60 60) u124 124),Z1479,Z1479⟩,⟨(R (R Z2268 u48 48) u60 60),Z6122,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7229,(R u65 Z213 65)⟩,⟨(R u4 Z973 4),(R (R Z4729 u126 126) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),(R Z5339 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z6362,Z2609,Z2609⟩⟩,⟨⟨Z384,Z3866,Z7459,Z384⟩,⟨Z1122,(R (R Z4863 u78 78) u106 106),Z1122,Z1122⟩,⟨(R u53 Z1874 53),(R (R Z5695 u60 60) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z6682,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z595,(R Z4120 u127 127),Z595,Z595⟩,⟨(R u121 Z1279 121),(R (R Z5009 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2029 u111 111),Z5823,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,Z6846,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,Z7085,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z784 u32 32) u48 48),Z4602,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1517,(R Z5206 u126 126),Z1517,Z1517⟩,⟨(R u112 Z2376 112),Z6194,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z257,Z3710,(R Z7316 u46 46),Z257⟩,⟨(R u68 Z1012 68),(R (R Z4750 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,(R (R Z5409 u60 60) u124 124),Z1750,Z1750⟩,⟨Z2663,Z6450,Z2663,Z2663⟩⟩,⟨⟨Z440,(R Z3971 u127 127),Z7520,Z440⟩,⟨Z1156,(R (R Z4882 u78 78) u127 127),Z1156,Z1156⟩,⟨(R u117 Z1914 117),Z5720,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),Z6739,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z645,(R (R Z4242 u60 60) u124 124),Z645,Z645⟩,⟨Z1329,(R (R Z5033 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2083,(R (R Z5865 u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6896,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3548,Z7129,(R u4 Z154 4)⟩,⟨Z875,(R Z4634 u120 120),Z875,Z875⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5265 u60 60) u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u112 Z2493 112),Z6254,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z316,Z3757,(R Z7388 u46 46),Z316⟩,⟨(R u117 Z1059 117),(R (R Z4783 u78 78) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,(R Z5542 u106 106),Z1802,Z1802⟩,⟨(R (R Z2714 u120 120) u124 124),Z6533,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7656 u46 46),(R Z518 u27 27)⟩,⟨Z1180,(R (R Z4918 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1963,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1963,Z1963⟩,⟨(R Z2880 u64 64),Z6769,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4386,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u91 Z1377 91),Z5068,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R Z7018 u46 46),(R u1 Z15 1)⟩,⟨(R u47 Z721 47),Z4518,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5137 u127 127),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2236 u111 111),Z6061,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z175,Z3610,Z7189,Z175⟩,⟨(R Z941 u27 27),(R Z4706 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1644 96),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2580,Z6316,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z352 4),Z3827,(R Z7440 u46 46),(R u4 Z352 4)⟩,⟨Z1105,(R (R Z4845 u78 78) u120 120),Z1105,Z1105⟩,⟨(R u68 Z1848 68),(R (R Z5660 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6606,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4098,Z7835,(R u4 Z564 4)⟩,⟨(R u57 Z1244 57),(R Z4977 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2004,(R Z5794 u126 126),Z2004,Z2004⟩,⟨(R u121 Z2934 121),Z6820,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,(R Z7064 u46 46),(R u65 Z32 65)⟩,⟨(R Z753 u111 111),(R Z4558 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1495,(R Z5185 u126 126),Z1495,Z1495⟩,⟨Z2295,Z6138,Z2295,Z2295⟩⟩,⟨⟨Z225,Z3672,(R Z7274 u46 46),Z225⟩,⟨(R u4 Z982 4),(R Z4735 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z395 1),Z3875,Z7469,(R u1 Z395 1)⟩,⟨Z1126,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1126,Z1126⟩,⟨(R u53 Z1883 53),(R (R Z5704 u120 120) u127 127),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),Z6718,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z609,Z4146,Z609,Z609⟩,⟨Z1296,(R Z5016 u106 106),Z1296,Z1296⟩,⟨Z2046,(R Z5831 u127 127),Z2046,Z2046⟩,⟨(R u57 Z2954 57),(R Z6852 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3500,Z7098,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R Z4609 u60 60) u124 124),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u96 Z1527 96),Z5227,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2414 47),Z6214,(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R Z276 u78 78),Z3726,(R Z7339 u46 46),(R Z276 u78 78)⟩,⟨Z1018,(R Z4757 u78 78),Z1018,Z1018⟩,⟨(R Z1763 u106 106),(R (R Z5414 u120 120) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z6456,Z2669,Z2669⟩⟩,⟨⟨Z462,(R Z3986 u78 78),Z7576,Z462⟩,⟨Z1161,(R (R Z4896 u78 78) u126 126),Z1161,Z1161⟩,⟨Z1925,(R Z5724 u127 127),Z1925,Z1925⟩,⟨(R u53 Z2819 53),(R Z6744 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4274 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1335,(R Z5045 u126 126),Z1335,Z1335⟩,⟨(R u57 Z2093 57),(R (R (R (R Z5870 u60 60) u120 120) u124 124) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6905,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,Z7135,(R u4 Z158 4)⟩,⟨Z887,(R (R Z4640 u60 60) u124 124),Z887,Z887⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6262,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨Z323,Z3778,Z7401,Z323⟩,⟨(R u117 Z1067 117),(R Z4793 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,(R Z5557 u126 126),Z1813,Z1813⟩,⟨(R (R Z2718 u120 120) u124 124),Z6541,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4048 u78 78) u127 127),Z7735,(R u91 Z525 91)⟩,⟨Z1192,(R (R Z4934 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1968,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z6775 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z705,(R (R Z4410 u60 60) u124 124),Z705,Z705⟩,⟨(R u91 Z1385 91),Z5074,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z6935,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7044,(R u65 Z20 65)⟩,⟨(R u47 Z725 47),Z4530,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1458,(R Z5147 u127 127),Z1458,Z1458⟩,⟨(R Z2240 u111 111),Z6082,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3633,Z7193,(R u1 Z186 1)⟩,⟨(R u91 Z948 91),(R (R (R Z4721 u60 60) u124 124) u126 126),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5312 u126 126) u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2597,Z6330,Z2597,Z2597⟩⟩,⟨⟨(R u68 Z366 68),Z3831,Z7447,(R u68 Z366 68)⟩,⟨Z1113,(R Z4850 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1857 68),Z5675,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4109 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1256 u27 27),Z4997,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2013,(R (R Z5808 u60 60) u124 124),Z2013,Z2013⟩,⟨(R u121 Z2938 121),Z6833,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3458,Z7071,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z757 u111 111),(R (R (R Z4577 u60 60) u106 106) u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1499,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1499,Z1499⟩,⟨Z2326,(R Z6154 u46 46),Z2326,Z2326⟩⟩,⟨⟨Z237,Z3679,Z7296,Z237⟩,⟨(R u4 Z989 4),(R (R Z4741 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1723,(R Z5388 u126 126),Z1723,Z1723⟩,⟨Z2639,Z6406,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3879,Z7477,(R u65 Z421 65)⟩,⟨Z1134,(R (R Z4872 u78 78) u120 120),Z1134,Z1134⟩,⟨(R u53 Z1891 53),(R Z5708 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),Z6725,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z622,(R Z4175 u120 120),Z622,Z622⟩,⟨Z1305,(R (R Z5020 u106 106) u127 127),Z1305,Z1305⟩,⟨(R Z2056 u48 48),(R (R (R Z5836 u60 60) u124 124) u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6879 u46 46),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3506,Z7112,(R u4 Z144 4)⟩,⟨(R u1 Z819 1),(R Z4614 u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5247,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u47 Z2418 47),Z6234,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨Z281,Z3732,Z7357,Z281⟩,⟨(R u53 Z1032 53),(R (R Z4764 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨Z2678,(R Z6478 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4002 u78 78),Z7641,(R (R Z488 u78 78) u106 106)⟩,⟨Z1167,(R (R (R (R Z4901 u60 60) u78 78) u124 124) u126 126),Z1167,Z1167⟩,⟨(R Z1946 u46 46),(R Z5731 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2844 117),Z6754,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,Z4294,Z655,Z655⟩,⟨Z1339,(R (R Z5052 u120 120) u126 126),Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z5954,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6909,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3585,(R Z7141 u46 46),(R u68 Z163 68)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨Z1593,(R Z5281 u120 120),Z1593,Z1593⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6274,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨Z330,Z3784,Z7412,Z330⟩,⟨Z1077,(R (R Z4797 u78 78) u126 126),Z1077,Z1077⟩,⟨Z1817,(R Z5565 u127 127),Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6550,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u91 Z535 91),Z4068,Z7743,(R u91 Z535 91)⟩,⟨Z1205,Z4941,Z1205,Z1205⟩,⟨Z1972,(R (R Z5767 u106 106) u127 127),Z1972,Z1972⟩,⟨(R u57 Z2920 57),Z6783,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4475 u106 106),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u91 Z1389 91),Z5083,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2196 47),(R Z6014 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34055 ok34055)
