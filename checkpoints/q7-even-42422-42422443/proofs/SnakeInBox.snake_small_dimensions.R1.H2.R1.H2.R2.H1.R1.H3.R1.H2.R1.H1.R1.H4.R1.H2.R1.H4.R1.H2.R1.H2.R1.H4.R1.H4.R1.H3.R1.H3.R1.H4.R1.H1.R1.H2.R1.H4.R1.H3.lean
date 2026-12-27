import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s27172 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 8707709974640019669132) (lf 1022420479036063758) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 8560226086891635212320) (lf 52232238784583) (lf 52232238784583)) (lf 15906709681)) (node (node (lf 3288473613) (lf 7084360466799689891884) (lf 3288473613) (lf 3288473613)) (node (lf 1107989973884518550) (lf 1130506872911527992) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 8117540287063797563540) (lf 16712130775)) (node (node (lf 1810581) (lf 136351522422836) (lf 1810581) (lf 1810581)) (node (lf 69823350956063) (lf 7231952416195958210572) (lf 69823350956063) (lf 69823350956063)) (lf 16980353243) (lf 3416479)) (node (node (lf 55528357437477) (lf 138552290541646) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 8191029990041315360788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15638257893) (lf 3391803))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 1482931) (lf 1022420479438716948) (lf 1482931) (lf 1482931)) (node (lf 8191291231262545068174) (lf 7969840217733447778360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 811091)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025091634) (lf 1022438074309378108) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 119311441748119) (lf 136905775456473)) (node (node (lf 34636831121431) (lf 116560715481146) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356228145) (lf 7969660050658608447502) (lf 35738356228145) (lf 35738356228145)) (lf 69825364353055) (lf 3195157)) (node (node (lf 10846892702916925472774) (lf 138552827412566) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1777861) (lf 7010483406417541988374) (lf 1777861) (lf 1777861)) (lf 614443) (lf 3211591))) (node (node (node (lf 13624254603) (lf 12885426181) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 1022418281220735008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933395) (lf 8117423179721670639676) (lf 5704933395) (lf 5704933395)) (lf 1728691)) (node (node (lf 10256777027746147745798) (lf 927847081589604398) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738221977645) (lf 1022435875822960708) (lf 35738221977645) (lf 35738221977645)) (lf 66526426882133) (lf 2072827)) (node (node (lf 88521357582479) (lf 9150512907644345892928) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691323553) (lf 7969714093854136991758) (lf 106115691323553) (lf 106115691323553)) (lf 827491) (lf 3277089)) (node (node (lf 3154485291) (lf 138555109113976) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 8191210135125922136086) (lf 13758980235) (lf 13758980235)) (lf 9224444023323630321834) (lf 3424597))) (node (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (node (lf 12416606359) (lf 1022431475628900388) (lf 12416606359) (lf 12416606359)) (node (lf 51132995510293) (lf 8117450202418946539582) (lf 51132995510293) (lf 51132995510293)) (lf 16712114357)) (node (node (lf 1794207) (lf 1135033558256893998) (lf 1794207) (lf 1794207)) (node (lf 12953559221) (lf 1044959923018727518) (lf 12953559221) (lf 12953559221)) (lf 14967087323) (lf 9335178535360133824700)) (node (node (lf 1297054836638023696) (lf 9371900864724097204300) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1613893) (lf 8191201123528620867598) (lf 1613893) (lf 1613893)) (lf 128108474179749) (lf 3408175)) (node (node (lf 90673421238059478307651596) (lf 1022413881831981068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 7010591498306157215776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980484269) (lf 3244381)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 1022425976594284558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 8560289137286418513952) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130857723297968)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 66524279119897) (lf 1022435875017654328) (lf 66524279119897) (lf 66524279119897)) (lf 9003002018649834291348) (lf 2089207)) (node (node (lf 10805747853) (lf 9371981916323250487348) (lf 10805747853) (lf 10805747853)) (node (lf 69823216607263) (lf 8560117989505461846028) (lf 69823216607263) (lf 69823216607263)) (lf 16980353229) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 9371909876321398472788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036163) (lf 8117288049742616723476) (lf 14430036163) (lf 14430036163)) (lf 1908965) (lf 3522875))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 1532083) (lf 1022435872601735188) (lf 1532083) (lf 1532083)) (node (lf 8781650092016033906830) (lf 7231979461982978293816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023669)) (node (node (lf 10182981044251920580612) (lf 125355869110316) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819341499) (lf 1044938474623098940) (lf 12819341499) (lf 12819341499)) (lf 119311441649815) (lf 136905641107641)) (node (node (lf 52231030448159) (lf 126456320278586) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362592289) (lf 6789077437138304417806) (lf 4362592289) (lf 4362592289)) (lf 140202699612367) (lf 3162391)) (node (node (lf 15503515811) (lf 126458467762266) (lf 15503515811) (lf 15503515811)) (node (lf 1908953) (lf 8560009908611962896406) (lf 1908953) (lf 1908953)) (lf 2056429) (lf 3375437))) (node (node (node (lf 1400971) (lf 16643981319) (lf 1400971) (lf 1400971)) (node (lf 103916265447573) (lf 1022424878290599968) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 8117450201319434911804) (lf 14698586323) (lf 14698586323)) (lf 8121131109)) (node (node (lf 2214797335) (lf 1116998268757737518) (lf 2214797335) (lf 2214797335)) (node (lf 11658630518499585720364) (lf 1044959921273897028) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 1549304248486494232) (lf 2072701)) (node (node (lf 122608365609119) (lf 119859653066816) (lf 122608365609119) (lf 122608365609119)) (node (lf 7121298999747529801888) (lf 7010501416418004992014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1876195) (lf 3260709)) (node (node (lf 11611234467) (lf 9372063007504822370404) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 8560289131788860375062) (lf 14698504387) (lf 14698504387)) (lf 7315693613) (lf 3178841))) (node (node (node (lf 81605370651179753903570950) (lf 116558836432926) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416508055) (lf 1022420480646676518) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726246480931749908) (lf 8560262132181328658494) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443547861)) (node (node (lf 1794187) (lf 102266661453876) (lf 1794187) (lf 1794187)) (node (lf 16980123837) (lf 7969633027961332547596) (lf 16980123837) (lf 16980123837)) (lf 9224371956933029675210) (lf 1148555360443678942)) (node (node (lf 1297071879269580816) (lf 9371927886321861476428) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 11953940565910645915652) (lf 7969876223440722624526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1892455) (lf 3309873)) (node (node (lf 97318390292621) (lf 1022424876948422668) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 8191183119025716002848) (lf 121510062301387) (lf 121510062301387)) (lf 7449927727) (lf 3424613)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 1044959917650018318) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609573945547) (lf 8191345250811324891172) (lf 122609573945547) (lf 122609573945547)) (lf 129757943038128)) (node (node (lf 1220755) (lf 9371783753541599313964) (lf 1220755) (lf 1220755)) (node (lf 94300641436780481642561560) (lf 1022424880169648188) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 65427317923927) (lf 2039929)) (node (node (lf 14832377997) (lf 8043645209526441345082) (lf 14832377997) (lf 14832377997)) (node (lf 17114341567) (lf 8191237151226128269324) (lf 17114341567) (lf 17114341567)) (lf 69825364451415) (lf 3293449)) (node (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 7010609506107596963860) (lf 118211393151171) (lf 118211393151171)) (lf 893027) (lf 3547567))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 1482805) (lf 846759199962005526) (lf 1482805) (lf 1482805)) (node (lf 184723389923344) (lf 7969930289725995352120) (lf 184723389923344) (lf 184723389923344)) (lf 2007219)) (node (node (lf 14295408787) (lf 9371972904725949218860) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 1130517868430622782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122609976533143) (lf 1121531563521802424)) (node (node (lf 52231030431759) (lf 9371972912422530613306) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362575905) (lf 8191029986742780477454) (lf 4362575905) (lf 4362575905)) (lf 140202699579551) (lf 3326231)) (node (node (lf 3825541159) (lf 9372081016405773746266) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 7010591492808599076886) (lf 6107537483) (lf 6107537483)) (lf 2056431) (lf 3457359))) (node (node (node (lf 9887652990688889487364) (lf 17046683655) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996881045) (lf 1022408385884373028) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 8191246184813662093372) (lf 14430134467) (lf 14430134467)) (lf 8389566549)) (node (node (lf 3825410069) (lf 14227767342) (lf 3825410069) (lf 3825410069)) (node (lf 139101174472891) (lf 990910671921840216) (lf 139101174472891) (lf 139101174472891)) (lf 16711885013) (lf 8389500989)) (node (node (lf 12819095695) (lf 138551351017536) (lf 12819095695) (lf 12819095695)) (node (lf 869299194036617376) (lf 8191102044336818536462) (lf 869299194036617376) (lf 869299194036617376)) (lf 1876069) (lf 3309863)) (node (node (lf 12550758539) (lf 9372081032898448162936) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688581) (lf 8191093047033168429088) (lf 51132458688581) (lf 51132458688581)) (lf 1941733) (lf 3293529))) (node (node (node (lf 13825597578) (lf 126454441230366) (lf 13825597578) (lf 13825597578)) (node (lf 12819161239) (lf 846773493613166640) (lf 12819161239) (lf 12819161239)) (node (lf 121510330785989) (lf 8117504250012521594950) (lf 121510330785989) (lf 121510330785989)) (lf 8523817079)) (node (node (lf 14698373279) (lf 9371810779537410097204) (lf 14698373279) (lf 14698373279)) (node (lf 16980091053) (lf 5903633720499123699724) (lf 16980091053) (lf 16980091053)) (lf 68725718605901) (lf 9408965512754617893054)) (node (node (lf 2617548835) (lf 138552156323916) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8117540248023215046670) (lf 125907840311491) (lf 125907840311491)) (lf 9076870068535266394278) (lf 3522869)) (node (node (lf 130304007577765) (lf 1022438071088152588) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8117414157129253093408) (lf 130305886822541) (lf 130305886822541)) (lf 1958119) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 1022408384810631188) (lf 12953460909) (lf 12953460909)) (node (lf 122609439695047) (lf 8117414165925346115632) (lf 122609439695047) (lf 122609439695047)) (lf 1007735)) (node (node (lf 12013723795) (lf 112161729380396) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 1022431477239513148) (lf 136902151184565) (lf 136902151184565)) (lf 52232641372183) (lf 8121032761)) (node (node (lf 14832607373) (lf 112162668904506) (lf 14832607373) (lf 14832607373)) (node (lf 17114325151) (lf 8191345237617185357836) (lf 17114325151) (lf 17114325151)) (lf 69825364451359) (lf 3293453)) (node (node (lf 1026919682631049378) (lf 9298185950421209350228) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712327) (lf 8191201126827155750932) (lf 1712327) (lf 1712327)) (lf 909387) (lf 3260741))) (node (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1022438071759241238) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712333) (lf 8191345261806441168952) (lf 1712333) (lf 1712333)) (lf 2023603)) (node (node (lf 47830836387863) (lf 12080021550) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723839311931) (lf 1130524465500487742) (lf 68723839311931) (lf 68723839311931)) (lf 9076770979996205891734) (lf 1024123)) (node (node (lf 10805829783) (lf 112163071557696) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 6789122473134578204686) (lf 4362477601) (lf 4362477601)) (lf 1144036915530088606) (lf 3522847)) (node (node (lf 3825606697) (lf 139653278580836) (lf 3825606697) (lf 3825606697)) (node (lf 5302214667) (lf 7969840199041750106134) (lf 5302214667) (lf 5302214667)) (lf 1859755) (lf 3260753))) (node (node (node (lf 13758472331) (lf 1134993975837835294) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 1022420480512458788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8117540273311982485564) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 5973155865) (lf 16643981358) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 1044959922616074328) (lf 12685107373) (lf 12685107373)) (lf 12765696389844770185298) (lf 1139548161054703836)) (node (node (lf 8191210140627843072142) (lf 113263388508236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161584323) (lf 8191183109130111352846) (lf 14161584323) (lf 14161584323)) (lf 107598678076773038304280644) (lf 3375405)) (node (node (lf 26941055082509) (lf 1022399588180606988) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 6789194540624220913696) (lf 44535388872717) (lf 44535388872717)) (lf 16980484325) (lf 3473755))) (node (node (node (lf 2214731791) (lf 11543101484) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974287270054) (lf 1022438073504071728) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311307415701) (lf 8560289168072744091736) (lf 119311307415701) (lf 119311307415701)) (lf 8523800663)) (node (node (lf 1548449) (lf 8412670159695316156468) (lf 1548449) (lf 1548449)) (node (lf 35738356244511) (lf 7674566187574735667212) (lf 35738356244511) (lf 35738356244511)) (lf 121510733455565) (lf 8389599297)) (node (node (lf 11476983971) (lf 117661569302606) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 5903633724897170210836) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738601) (lf 3277113)) (node (node (lf 130303739076749) (lf 1022407284896333838) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8191210140623480274976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911055) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 8707709976289488437388) (lf 855762001170251790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 8191327234213792120864) (lf 44535523106831) (lf 44535523106831)) (lf 15906513073)) (node (node (lf 5435957261) (lf 7527082324569524437036) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1130507972423172152) (lf 1515577) (lf 1515577)) (lf 9003002018649834406036) (lf 2040055)) (node (node (lf 1548429) (lf 138550545711156) (lf 1548429) (lf 1548429)) (node (lf 34638576082975) (lf 7674674273965792755724) (lf 34638576082975) (lf 34638576082975)) (lf 139103053717709) (lf 3514795)) (node (node (lf 55528894308389) (lf 139651802185806) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 6789122476433113088020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712016103) (lf 3440955))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 1022424877485293588) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 8117414170323392626744) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 811059)) (node (node (lf 46730922074131) (lf 117659287601196) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751533025091626) (lf 999902478013808700) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 122610110881991) (lf 136905775325369)) (node (node (lf 52229017165847) (lf 117660227125306) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738356228129) (lf 8191020979543525720078) (lf 35738356228129) (lf 35738356228129)) (lf 122610245099727) (lf 3227925)) (node (node (lf 10847144904496058220550) (lf 139652339056726) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1908933) (lf 7969714098252183502870) (lf 1908933) (lf 1908933)) (lf 109412288176133264657432618) (lf 3260743))) (node (node (node (lf 1171595) (lf 12885426183) (lf 1171595) (lf 1171595)) (node (lf 103916265447603) (lf 846764697520144416) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107619411) (lf 8191210156016643063868) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 14429708439) (lf 963875879145439278) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 1022438074846249028) (lf 68723839311925) (lf 68723839311925)) (lf 1549287205854937112) (lf 2089211)) (node (node (lf 105014166282391) (lf 9371873836529263165504) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557171377) (lf 8117288046444081840142) (lf 106115557171377) (lf 106115557171377)) (lf 843875) (lf 3293473)) (node (node (lf 3959791659) (lf 139654620758136) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 8191246163922941165590) (lf 13893198019) (lf 13893198019)) (lf 1941613) (lf 3490133))) (node (node (node (lf 25840603766799) (lf 112160789856286) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819308711) (lf 1130525563267301412) (lf 12819308711) (lf 12819308711)) (node (lf 102762974726248130400632900) (lf 8191246185913173721150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549861)) (node (node (lf 1532051) (lf 1135043453861691438) (lf 1532051) (lf 1532051)) (node (lf 139101174472885) (lf 1130531064717836382) (lf 139101174472885) (lf 139101174472885)) (lf 14832853203) (lf 2089087)) (node (node (lf 1297071879269629976) (lf 117661435084876) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 55531042086981) (lf 7969849201842958352398) (lf 55531042086981) (lf 55531042086981)) (lf 9003074085041039229124) (lf 3440943)) (node (node (lf 90673421238057828838834188) (lf 1022418279878557708) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 7674674284960909033504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906480301) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 91277957943850287122169870) (lf 1022431474152505358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 7674674287159932289060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1071986469257216176)) (node (node (lf 1204243) (lf 9371756731943835041836) (lf 1204243) (lf 1204243)) (node (lf 11511056563710483300376) (lf 1044959920468590648) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1761367) (lf 16577781975)) (node (node (lf 12684894357) (lf 9372062981116543303732) (lf 12684894357) (lf 12684894357)) (node (lf 12953575611) (lf 7010609501709550452748) (lf 12953575611) (lf 12953575611)) (lf 1135028616763703500) (lf 3211529)) (node (node (lf 99517413499043) (lf 119860995244116) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 8191075026037589147668) (lf 14430101703) (lf 14430101703)) (lf 16712016101) (lf 3277117))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 1466531) (lf 1022439171136667668) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 7969849224932702535736) (lf 1712209) (lf 1712209)) (lf 2056437)) (node (node (lf 83418980840614172431630340) (lf 136350985551916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107371) (lf 1044959920737026108) (lf 12685107371) (lf 12685107371)) (lf 122609976631495) (lf 136904835801273)) (node (node (lf 34636696838159) (lf 136351925076026) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575929) (lf 6936651389728249266190) (lf 4362575929) (lf 4362575929)) (lf 140202699612319) (lf 3211543)) (node (node (lf 15436406946) (lf 136354072559706) (lf 15436406946) (lf 15436406946)) (node (lf 1663051) (lf 7010501420816051503126) (lf 1663051) (lf 1663051)) (lf 1941707) (lf 3457357))) (node (node (node (lf 1663115) (lf 16912449541) (lf 1663115) (lf 1663115)) (node (lf 101716973625493) (lf 1022431475360464928) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 8191237177614407335996) (lf 14295916739) (lf 14295916739)) (lf 8121131093)) (node (node (lf 3825410071) (lf 1135012667535654958) (lf 3825410071) (lf 3825410071)) (node (lf 106115557187765) (lf 1022438074980466758) (lf 106115557187765) (lf 106115557187765)) (lf 14564384981) (lf 8389566557)) (node (node (lf 10671546511) (lf 125357211287616) (lf 10671546511) (lf 10671546511)) (node (lf 869299194305118384) (lf 7969732108252646506510) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892579) (lf 3309861)) (node (node (lf 12550774955) (lf 9372081021903331885156) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 6789140497428692369440) (lf 14698504331) (lf 14698504331)) (lf 8389501005) (lf 3211609))) (node (node (node (lf 113810124955787) (lf 117658348077086) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577405079) (lf 1022424878693253158) (lf 16577405079) (lf 16577405079)) (node (lf 102762974726248130400518164) (lf 8191345265104976052286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443547829)) (node (node (lf 1794235) (lf 8412553066105004310580) (lf 1794235) (lf 1794235)) (node (lf 12685058221) (lf 8117206980551277395980) (lf 12685058221) (lf 12685058221)) (lf 1810525) (lf 1148555360443678910)) (node (node (lf 12953329823) (lf 125358016593996) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565911115702276) (lf 7969885230639977381902) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 57731273252903) (lf 3375413)) (node (node (lf 95119232770189) (lf 1022425976460066828) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 8560118000500578123808) (lf 121509793849541) (lf 121509793849541)) (lf 8523735119) (lf 3457381)))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 11215841098488869093392) (lf 1022399588717477908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945543) (lf 6936804530807277813808) (lf 122609573945543) (lf 122609573945543)) (lf 958563)) (node (node (lf 12013707411) (lf 105564659515436) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 891816086956720188) (lf 12953526453) (lf 12953526453)) (lf 52232775720983) (lf 8121147497)) (node (node (lf 12684796045) (lf 105565599039546) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117023) (lf 8191291194421656813580) (lf 140200686117023) (lf 140200686117023)) (lf 52232909938719) (lf 3326217)) (node (node (lf 98967590576290) (lf 136353669906516) (lf 98967590576290) (lf 98967590576290)) (node (lf 127008023109831) (lf 7231970434992514236436) (lf 127008023109831) (lf 127008023109831)) (lf 893003) (lf 3178821))) (node (node (node (lf 335897) (lf 3383707) (lf 335897) (lf 335897)) (node (lf 29140480991253) (lf 1130507970141470742) (lf 29140480991253) (lf 29140480991253)) (node (lf 184723389906960) (lf 8117504242315940200504) (lf 184723389906960) (lf 184723389906960)) (lf 2056439)) (node (node (lf 14295670933) (lf 9371981911925203976236) (lf 14295670933) (lf 14295670933)) (node (lf 1548349) (lf 972881979761164350) (lf 1548349) (lf 1548349)) (lf 9076798002144061571270) (lf 9187586568371679461560)) (node (node (lf 10551960982613844549654) (lf 9372062984415078187066) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35737953509409) (lf 8559964868217642598414) (lf 35737953509409) (lf 35737953509409)) (lf 140202699514015) (lf 3359007)) (node (node (lf 7046766631) (lf 126459138850916) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 8191183113528157863958) (lf 5167996939) (lf 5167996939)) (lf 1958091) (lf 3490127))) (node (node (node (lf 9887797105876965343236) (lf 1144052852273938439) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936804533563976614036) (lf 1022413883442593828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 7969930291925018607676) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 5972893717) (lf 14362001454) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 1022438076188426328) (lf 103916399665325) (lf 103916399665325)) (lf 136354006221012) (lf 8389369917)) (node (node (lf 14966579343) (lf 139650862661696) (lf 14966579343) (lf 14966579343)) (node (lf 869298094524989600) (lf 7969786151448175050766) (lf 869298094524989600) (lf 869298094524989600)) (lf 59930430971973) (lf 3326247)) (node (node (lf 837764100167843978) (lf 138001326563388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 8560027928508030550048) (lf 42336231399437) (lf 42336231399437)) (lf 2072813) (lf 3359067))) (node (node (node (lf 13825720463) (lf 136350046027806) (lf 13825720463) (lf 13825720463)) (node (lf 16577454231) (lf 1022424879364341808) (lf 16577454231) (lf 16577454231)) (node (lf 117112149942421) (lf 8191345269503022563398) (lf 117112149942421) (lf 117112149942421)) (lf 8121147495)) (node (node (lf 981886983952547978) (lf 112162266251316) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 9298023808194401697964) (lf 8191029985643268849676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68725718556749) (lf 8523849849)) (node (node (lf 11208532131) (lf 139651667968076) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 8191327224318187470862) (lf 125908377182403) (lf 125908377182403)) (lf 9076870067985174806694) (lf 3178809)) (node (node (lf 103915728511117) (lf 1022439170599796748) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 8191201133424225517600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089199) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 12886352044) (lf 1022413882368851988) (lf 12886352044) (lf 12886352044)) (node (lf 122609439662223) (lf 8117450194722365145136) (lf 122609439662223) (lf 122609439662223)) (lf 974947)) (node (node (lf 14161207443) (lf 9371864818334892130348) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 972880880249536572) (lf 136352328261812) (lf 136352328261812)) (lf 103367511432038939215151174) (lf 8120901689)) (node (node (lf 990895282853150860) (lf 9371864826031473524794) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1144019871287689374) (lf 5534689832924518449166) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 69825364418639) (lf 3326221)) (node (node (lf 125356406571173) (lf 119861129461846) (lf 125356406571173) (lf 125356406571173)) (node (lf 1777863) (lf 8191345242015231868948) (lf 1777863) (lf 1777863)) (lf 909355) (lf 3293509))) (node (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 1044959918186889238) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 8560289150480558047288) (lf 1728595) (lf 1728595)) (lf 2056419)) (node (node (lf 47830836371475) (lf 12482723886) (lf 47830836371475) (lf 47830836371475)) (node (lf 33539064504365) (lf 1022425980218163268) (lf 33539064504365) (lf 33539064504365)) (lf 9076798002144061472918) (lf 1040507)) (node (node (lf 10805829775) (lf 9371864829330008408128) (lf 10805829775) (lf 10805829775)) (node (lf 106115691421873) (lf 6936696425724523053070) (lf 106115691421873) (lf 106115691421873)) (lf 1144036915530023070) (lf 3178785)) (node (node (lf 7046832169) (lf 136354877866086) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 8117414151631694954518) (lf 13893214411) (lf 13893214411)) (lf 2056395) (lf 3293521))) (node (node (node (lf 112711552835723) (lf 98966650126366) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 1130507971080994852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076869) (lf 8191327249606954909756) (lf 51133264076869) (lf 51133264076869)) (lf 16980582645)) (node (node (lf 1302675) (lf 16912449582) (lf 1302675) (lf 1302675)) (node (lf 139100906021037) (lf 999920070199853148) (lf 139100906021037) (lf 139100906021037)) (lf 12765696389844770185290) (lf 1139548161054703804)) (node (node (lf 1318945) (lf 8412643151291691417676) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 7010609502809062080526) (lf 13624729795) (lf 13624729795)) (lf 107598678076773038304280612) (lf 3440941)) (node (node (lf 33538393350157) (lf 1022405085738827788) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140365) (lf 6936768493214165762080) (lf 51132727140365) (lf 51132727140365)) (lf 15906676941) (lf 3490139))) (node (node (node (lf 3288473615) (lf 1135001672419229740) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287270038) (lf 1022439173015715888) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 134704738771093) (lf 8560289170271767347292) (lf 134704738771093) (lf 134704738771093)) (lf 7986798679)) (node (node (lf 1810593) (lf 117659824472116) (lf 1810593) (lf 1810593)) (node (lf 69823350956091) (lf 8191075021639542636556) (lf 69823350956091) (lf 69823350956091)) (lf 14832853205) (lf 211114689232960)) (node (node (lf 8338730055520019054755) (lf 119860592590926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 6789077440436839301140) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13282196222757368004648) (lf 3309881)) (node (node (lf 6936768500368374268044) (lf 1022408384407977998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 8117450185926272122912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415) (lf 3359083))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 1130507969604599822) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 8560262115688654241824) (lf 52232238784527) (lf 52232238784527)) (lf 15638077617)) (node (node (lf 3288604689) (lf 7822230229749414133804) (lf 3288604689) (lf 3288604689)) (node (lf 66524816023605) (lf 1022424879901212728) (lf 66524816023605) (lf 66524816023605)) (lf 9002984002601856041108) (lf 17114783975)) (node (node (lf 1810573) (lf 139650057355316) (lf 1810573) (lf 1810573)) (node (lf 69823216705583) (lf 7969822179145682452492) (lf 69823216705583) (lf 69823216705583)) (lf 14832804045) (lf 3547567)) (node (node (lf 55528894341157) (lf 9372062995410194464846) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 7010483405318030360596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1908967) (lf 3473723))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 1022425976996937748) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 8191201146618365050936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 679987)) (node (node (lf 46732801155093) (lf 119858310889516) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104750433446281258) (lf 1022439173821022268) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 135804653084887) (lf 136905641238745)) (node (node (lf 34636831121423) (lf 119859250413626) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592313) (lf 5903633721598635327502) (lf 4362592313) (lf 4362592313)) (lf 140202699612375) (lf 3277077)) (node (node (lf 10847144907794660253702) (lf 8486529212276024311894) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1777873) (lf 8117288050842128351254) (lf 1777873) (lf 1777873)) (lf 1958125) (lf 3293511))) (node (node (node (lf 11476787339) (lf 14227767303) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1022420480244023328) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586579) (lf 8560145037491505184828) (lf 6107586579) (lf 6107586579)) (lf 2007157)) (node (node (lf 117658348609682) (lf 12885426222) (lf 117658348609682) (lf 117658348609682)) (node (lf 68723839311917) (lf 1022439174357893188) (lf 68723839311917) (lf 68723839311917)) (lf 12691900403601495457816) (lf 2056411)) (node (node (lf 122606352326807) (lf 116561118134336) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557105825) (lf 8191075022739054264334) (lf 106115557105825) (lf 106115557105825)) (lf 811075) (lf 3178789)) (node (node (lf 3959808043) (lf 139654889193596) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 8191291199919214952470) (lf 14698537163) (lf 14698537163)) (lf 8389501029) (lf 3424599))) (node (node (node (lf 43432789794827) (lf 9371864810638310735902) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819308695) (lf 1044959919126413348) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400632852) (lf 8191291221909447508030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549845)) (node (node (lf 1794195) (lf 1144052852273938478) (lf 1794195) (lf 1794195)) (node (lf 12953559213) (lf 5903597691702104670220) (lf 12953559213) (lf 12953559213)) (lf 14967070931) (lf 8523604031)) (node (node (lf 1297071879269629968) (lf 9371909871923351961676) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 11953868503918561476612) (lf 8117423154432903200782) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9003074085041039229092) (lf 3457327)) (node (node (lf 97318390292645) (lf 846753702403866636) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 7969822190140798730272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735143) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 91277957943849737030778894) (lf 972855591482097678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 7010609514903689986084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130857723101360)) (node (node (lf 1543675923) (lf 7084387488397454164012) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 855787289937690684) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 52232775721043) (lf 2023655)) (node (node (lf 14832378005) (lf 9372080995515052818484) (lf 14832378005) (lf 14832378005)) (node (lf 140200686117051) (lf 8191201122429109239820) (lf 140200686117051) (lf 140200686117051)) (lf 1826911) (lf 3227913)) (node (node (lf 125905692565667) (lf 8412697198885266473044) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 6789194534027151147028) (lf 15503843527) (lf 15503843527)) (lf 2040041) (lf 3309885))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 1466515) (lf 1044959918052671508) (lf 1466515) (lf 1466515)) (node (lf 184723389923404) (lf 7674728341350577111096) (lf 184723389923404) (lf 184723389923404)) (lf 2007267)) (node (node (lf 10182981059645284720644) (lf 138550008840236) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819325107) (lf 1022424880303865918) (lf 12819325107) (lf 12819325107)) (lf 118211661586583) (lf 1121531563521933528)) (node (node (lf 52228882882575) (lf 138550948364346) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221944865) (lf 7010438366023221690382) (lf 35738221944865) (lf 35738221944865)) (lf 140202699579599) (lf 3227927)) (node (node (lf 2751782949) (lf 138553095848026) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 8191093041535610290198) (lf 5302231115) (lf 5302231115)) (lf 1941675) (lf 3490125))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 1022435873407041568) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 7969885255928744820796) (lf 14295916691) (lf 14295916691)) (lf 8121131061)) (node (node (lf 5972893719) (lf 13690830894) (lf 5972893719) (lf 5972893719)) (node (lf 106115557187757) (lf 1044959921408114758) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043093) (lf 8389566525)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118368) (lf 8191093037137563779086) (lf 869299194305118368) (lf 869299194305118368)) (lf 1859779) (lf 3162407)) (node (node (lf 11611234443) (lf 9372063008604333998182) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 7010501426313609642016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8389500973) (lf 3227993))) (node (node (node (lf 10604372106) (lf 119857371365406) (lf 10604372106) (lf 10604372106)) (node (lf 12819259543) (lf 1022425978204897318) (lf 12819259543) (lf 12819259543)) (node (lf 121510599237843) (lf 8191291225207982391364) (lf 121510599237843) (lf 121510599237843)) (lf 16443416757)) (node (node (lf 12550660243) (lf 9371783757939645825076) (lf 12550660243) (lf 12550660243)) (node (lf 139100905971885) (lf 8190993956846249820172) (lf 139100905971885) (lf 139100905971885)) (lf 51133398294605) (lf 1148555360443547838)) (node (node (lf 12886220958) (lf 126457528238156) (lf 12886220958) (lf 12886220958)) (node (lf 14295802051) (lf 8117459183229922230286) (lf 14295802051) (lf 14295802051)) (lf 108203214782563847118798918) (lf 3424565)) (node (node (lf 103915728511141) (lf 1022431474018287628) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 7010609512704666730528) (lf 112713566560397) (lf 112713566560397)) (lf 8523735087) (lf 3506533)))) (node (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 11215908654132681310224) (lf 1022405086275698708) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858267791) (lf 7969822198936891752496) (lf 114912858267791) (lf 114912858267791)) (lf 958547)) (node (node (lf 14161191059) (lf 8412580083304722071596) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1022425979681292348) (lf 16711622837) (lf 16711622837)) (lf 48934106488855) (lf 66528440295481)) (node (node (lf 14832279693) (lf 9298023806540972556346) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 8560226075896518934540) (lf 17114325179) (lf 17114325179)) (lf 69825364451407) (lf 3195149)) (node (node (lf 125355869642914) (lf 138552693194836) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035945575865442498) (lf 7969840197942238478356) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 892971) (lf 3195205))) (node (node (node (lf 9740061028098951397380) (lf 3408255) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 33538930286629) (lf 1022424877619511318) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448525) (lf 8560226100085774745656) (lf 14027448525) (lf 14027448525)) (lf 2023651)) (node (node (lf 116560313360530) (lf 9372062976718496792620) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738222026805) (lf 1022435875420307518) (lf 35738222026805) (lf 35738222026805)) (lf 8191327264458147414166) (lf 1121531562716496056)) (node (node (lf 10551960982613844549646) (lf 9372080998813587701818) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4362543153) (lf 6125039686479826386958) (lf 4362543153) (lf 4362543153)) (lf 1144036915530088654) (lf 3408159)) (node (node (lf 3825541157) (lf 136354743648356) (lf 3825541157) (lf 3825541157)) (node (lf 5302214723) (lf 7010609507207108591638) (lf 5302214723) (lf 5302214723)) (lf 1958059) (lf 3211601))) (node (node (node (lf 9887797121270329483268) (lf 94568603549726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002857885867424759972) (lf 1022418281489170468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 8117504244514963456060) (lf 14698569923) (lf 14698569923)) (lf 7852564565)) (node (node (lf 3825475609) (lf 14630469678) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 999917871176597592) (lf 12685107381) (lf 12685107381)) (lf 1794139) (lf 114852565098911132447113276)) (node (node (lf 14966841503) (lf 9371972915721065496640) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 6936804512115580141582) (lf 4765294659) (lf 4765294659)) (lf 59930430971941) (lf 3260715)) (node (node (lf 1417261) (lf 1022395190134030348) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 7969741125347505913888) (lf 51132458688525) (lf 51132458688525)) (lf 1941709) (lf 3391835))) (node (node (node (lf 113260302033034) (lf 138549069316126) (lf 113260302033034) (lf 113260302033034)) (node (lf 16577257623) (lf 1022425978875985968) (lf 16577257623) (lf 16577257623)) (node (lf 134705007239381) (lf 8191345275000580702288) (lf 134705007239381) (lf 134705007239381)) (lf 8121147479)) (node (node (lf 1319061) (lf 113261777895476) (lf 1319061) (lf 1319061)) (node (lf 1564735) (lf 6051252709085342334988) (lf 1564735) (lf 1564735)) (lf 1567303803656110156) (lf 8523849793)) (node (node (lf 11476967587) (lf 9372081008709192351820) (lf 11476967587) (lf 11476967587)) (node (lf 14295867589) (lf 8191345238716696985614) (lf 14295867589) (lf 14295867589)) (lf 1908841) (lf 3211577)) (node (node (lf 130304812916909) (lf 1130525561656688652) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 7231979448788838760480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958095) (lf 3211625)))) (node (node (node (node (lf 106663500726410) (lf 3449251) (lf 106663500726410) (lf 106663500726410)) (node (lf 1466419) (lf 1022418280415428628) (lf 1466419) (lf 1466419)) (node (lf 131406606491791) (lf 7010609525898806263864) (lf 131406606491791) (lf 131406606491791)) (lf 974931)) (node (node (lf 1466515) (lf 113261241024556) (lf 1466515) (lf 1466515)) (node (lf 1531963) (lf 1022435875286089788) (lf 1531963) (lf 1531963)) (lf 103367511432038939215151126) (lf 66527500640313)) (node (node (lf 1302559) (lf 113262180548666) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 5903624714399380570126) (lf 1581121) (lf 1581121)) (lf 52232641437727) (lf 3162383)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 6789122477532624715798) (lf 1908935) (lf 1908935)) (lf 811083) (lf 3342661))) (node (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337380) (lf 1022407286104293408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 7674701321951836094524) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 10256524826167014998022) (lf 1135009369000722478) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 68723570860085) (lf 1022431477776384068) (lf 68723570860085) (lf 68723570860085)) (lf 9076798001593970114710) (lf 1007707)) (node (node (lf 12819112095) (lf 113262583201856) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 7010483402019495477262) (lf 106115691389105) (lf 106115691389105)) (lf 1144036915261587614) (lf 3211553)) (node (node (lf 7046897705) (lf 138553901154406) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 8191201127926667378710) (lf 13758980291) (lf 13758980291)) (lf 2056363) (lf 3342673))) (node (node (node (lf 13758734477) (lf 102265185058846) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 1022424878559035428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133264076821) (lf 8560262131081817030716) (lf 51133264076821) (lf 51133264076821)) (lf 16712114405)) (node (node (lf 1302667) (lf 17046683694) (lf 1302667) (lf 1302667)) (node (lf 16980091067) (lf 1022439175968505948) (lf 16980091067) (lf 16980091067)) (lf 12765696388745191374922) (lf 1139548161054572732)) (node (node (lf 35736342749201) (lf 9371873843126332932172) (lf 35736342749201) (lf 35736342749201)) (node (lf 14161633475) (lf 7969840194643703595022) (lf 14161633475) (lf 14161633475)) (lf 107598678076771388835266596) (lf 3457325)) (node (node (lf 33538124849165) (lf 1022407284762116108) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 8117360113933724549152) (lf 51132458639373) (lf 51132458639373)) (lf 15906676909) (lf 3539291))) (node (node (node (lf 5435957263) (lf 1144008871808188460) (lf 5435957263) (lf 5435957263)) (node (lf 1107986675349635222) (lf 846777891659677752) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 134704470204565) (lf 17114800375)) (node (node (lf 1220749) (lf 119858847760436) (lf 1220749) (lf 1220749)) (node (lf 35738356146207) (lf 8560009903114404757516) (lf 35738356146207) (lf 35738356146207)) (lf 139103053766861) (lf 3162371)) (node (node (lf 1351717) (lf 125358150811726) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7010438369321756573716) (lf 1630279) (lf 1630279)) (lf 1621361843598311464) (lf 3326265)) (node (node (lf 8707709976289488486564) (lf 1022413881966198798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 8191237162221244547104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040927409) (lf 3391851))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 34637770711055) (lf 1022424877082640398) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 8191345248612301635616) (lf 52232104501263) (lf 52232104501263)) (lf 130857723298000)) (node (node (lf 5436088337) (lf 8043591158634331406380) (lf 5436088337) (lf 5436088337)) (node (lf 66524279119913) (lf 1022431476971077688) (lf 66524279119913) (lf 66524279119913)) (lf 9003002017000365523092) (lf 17114783959)) (node (node (lf 1810621) (lf 9371972909123995729972) (lf 1810621) (lf 1810621)) (node (lf 69823216705567) (lf 8117396131735627300876) (lf 69823216705567) (lf 69823216705567)) (lf 16980353237) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 117661971955796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165251) (lf 7969714097152671875092) (lf 13893165251) (lf 13893165251)) (lf 16712016101) (lf 3506491))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 1022431474555158548) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 8560136028093227171896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111830139851395718072385586)) (node (node (lf 10182836929063844724740) (lf 9371927868729675431980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957909034) (lf 1130525564877914172) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 122610110881943) (lf 136905641238713)) (node (node (lf 52229017165839) (lf 125356808634426) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592305) (lf 6124994650483552600078) (lf 4362592305) (lf 4362592305)) (lf 122610245099679) (lf 3326229)) (node (node (lf 10847144907794593103878) (lf 125358956118106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908945) (lf 8191075027137100775446) (lf 1908945) (lf 1908945)) (lf 1941731) (lf 3342663))) (node (node (node (lf 13624270987) (lf 16643981317) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 1130507970812559392) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 7969876248729490063420) (lf 14430150867) (lf 14430150867)) (lf 8389599349)) (node (node (lf 1677910037) (lf 1035933474257109038) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1130525565414785092) (lf 68723570810925) (lf 68723570810925)) (lf 1549304248486510616) (lf 2056379)) (node (node (lf 105014166282383) (lf 117660629778496) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 8560009904213916385294) (lf 106115288670369) (lf 106115288670369)) (lf 811043) (lf 3195173)) (node (node (lf 90067113590792198824411146) (lf 9150621013826612281444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893197963) (lf 8191345243114743496726) (lf 13893197963) (lf 13893197963)) (lf 7315693645) (lf 3473751))) (node (node (node (lf 43433863667727) (lf 113260301500446) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454265) (lf 846767996055027750) (lf 16577454265) (lf 16577454265)) (node (lf 102762974708232082422267924) (lf 8191327250706466537534) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16980549813)) (node (node (lf 1532043) (lf 7084387492795500675124) (lf 1532043) (lf 1532043)) (node (lf 139101174472877) (lf 7674485122781442850828) (lf 139101174472877) (lf 139101174472877)) (lf 14967070923) (lf 115457101795695841518534718)) (node (node (lf 10625612834976808763408) (lf 119860458373196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953940561512599404548) (lf 8191210130727875624974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074083391570215076) (lf 3522863)) (node (node (lf 103915728511147) (lf 1022420478901846028) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114897932) (lf 8117396142730743578656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449927759) (lf 3375461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1022435872199081998) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 8117423166527531106340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130857454665904)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242289688) (lf 882808887701962812) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 52232775721031) (lf 2023639)) (node (node (lf 12684894349) (lf 7896071256936496496698) (lf 12684894349) (lf 12684894349)) (node (lf 12953575583) (lf 8117423153333391573004) (lf 12953575583) (lf 12953575583)) (lf 52232909938767) (lf 3260681)) (node (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 7969822183543728963604) (lf 15503909063) (lf 15503909063)) (lf 909421) (lf 3350935))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 1022413882503069718) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010252525584) (lf 8117450199120411656248) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2007251)) (node (node (lf 12147925139) (lf 139649520484396) (lf 12147925139) (lf 12147925139)) (node (lf 12819325099) (lf 1130512370872401982) (lf 12819325099) (lf 12819325099)) (lf 135804653068487) (lf 1121531563521933496)) (node (node (lf 52231030431767) (lf 139650460008506) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362575921) (lf 8117243010447808053262) (lf 4362575921) (lf 4362575921)) (lf 122609976598687) (lf 3277079)) (node (node (lf 3288670247) (lf 139652607492186) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 6936804516513626652694) (lf 5167996995) (lf 5167996995)) (lf 1958115) (lf 3440975))) (node (node (node (lf 42334217707533) (lf 17046683653) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 1044959918857977888) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 8117459208518689669180) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 2214797333) (lf 1144027563506122798) (lf 2214797333) (lf 2214797333)) (node (lf 12953559227) (lf 1022438075651555408) (lf 12953559227) (lf 12953559227)) (lf 16711885015) (lf 8389501021)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305052832) (lf 7305658328797149446158) (lf 869299194305052832) (lf 869299194305052832)) (lf 1859747) (lf 3211559)) (node (node (lf 12550758563) (lf 9372081023002843512934) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 8117306070738196004896) (lf 1679437) (lf 1679437)) (lf 7315497005) (lf 3277145))) (node (node (node (lf 113260302033034) (lf 125354929586206) (lf 113260302033034) (lf 113260302033034)) (node (lf 12013854871) (lf 1022431475763118118) (lf 12013854871) (lf 12013854871)) (node (lf 119311307530389) (lf 8191345268403510935620) (lf 119311307530389) (lf 119311307530389)) (lf 2023543)) (node (node (lf 12550660235) (lf 105565196386356) (lf 12550660235) (lf 12550660235)) (node (lf 16980091061) (lf 8191020978444014092300) (lf 16980091061) (lf 16980091061)) (lf 68725718605909) (lf 1148555359906676926)) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8117504219226196017166) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266394310) (lf 3473717)) (node (node (lf 97318390243469) (lf 972854491970469900) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 7969840204539308245024) (lf 114912724033677) (lf 114912724033677)) (lf 7449731119) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 11215908654132547092496) (lf 1022407285298987028) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609573945487) (lf 8117396151526836600880) (lf 122609573945487) (lf 122609573945487)) (lf 958515)) (node (node (lf 1237139) (lf 9371810775139363586092) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 936852083230507068) (lf 16711688377) (lf 16711688377)) (lf 65426915254295) (lf 8121032793)) (node (node (lf 14832607381) (lf 9371810782835944980538) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866527) (lf 8560262104693537964044) (lf 140200551866527) (lf 140200551866527)) (lf 52232909873183) (lf 3244301)) (node (node (lf 125356406513826) (lf 139652204838996) (lf 125356406513826) (lf 125356406513826)) (node (lf 1630405) (lf 8117414150532183326740) (lf 1630405) (lf 1630405)) (lf 909411) (lf 3227973))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 1022431474689376278) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712335) (lf 8191327247407931654200) (lf 1712335) (lf 1712335)) (lf 2023635)) (node (node (lf 1237015) (lf 9372080991117006307372) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 990896378270679102) (lf 35738222026797) (lf 35738222026797)) (lf 9076798002144061571222) (lf 1121530463204868280)) (node (node (lf 10551960982613777367054) (lf 7600977398250670227520) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362543137) (lf 6493974567954688507918) (lf 4362543137) (lf 4362543137)) (lf 1004422578034032798) (lf 3490079)) (node (node (lf 7046766629) (lf 138553766936676) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 7305757412386998288406) (lf 6107553867) (lf 6107553867)) (lf 1859787) (lf 3244369))) (node (node (node (lf 11610988683) (lf 10603577374) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 846766896543399972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 8191291220809935880252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533)) (node (node (lf 5972959257) (lf 15301640238) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 1022439175700070488) (lf 139100906021045) (lf 139100906021045)) (lf 104576584825608357357961290) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 9372081002112122585152) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 7010591488410552565774) (lf 13624713411) (lf 13624713411)) (lf 57731139018789) (lf 3309867)) (node (node (lf 24741897609229) (lf 1022398488668962828) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140421) (lf 8191102054232423186464) (lf 51132727140421) (lf 51132727140421)) (lf 1941677) (lf 3440987))) (node (node (node (lf 1140973581) (lf 139648580960286) (lf 1140973581) (lf 1140973581)) (node (lf 855785096216887446) (lf 1022431476434206768) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 121510599237781) (lf 8191345279398627213400) (lf 121510599237781) (lf 121510599237781)) (lf 8523800679)) (node (node (lf 1319053) (lf 116560312827956) (lf 1319053) (lf 1319053)) (node (lf 35738356244527) (lf 6789122472035066576908) (lf 35738356244527) (lf 35738356244527)) (lf 1567320846287667276) (lf 8523817025)) (node (node (lf 12013838499) (lf 116562057658446) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 8560289127390813863950) (lf 15369674949) (lf 15369674949)) (lf 66527500755045) (lf 3227961)) (node (node (lf 130304007577741) (lf 1044959917515800588) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 8117423164328507850784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718439) (lf 3309929)))) (node (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 3959857203) (lf 846758100450377748) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 7674692312553558081592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974899)) (node (node (lf 1728659) (lf 9371873825534146887724) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550665770) (lf 990895278759051324) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122610110882003) (lf 113643491687329514818043960)) (node (node (lf 18144022421519) (lf 9371873833230728282170) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592317) (lf 7010429358823966933006) (lf 4362592317) (lf 4362592317)) (lf 69825364418591) (lf 3178773)) (node (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (node (lf 1712325) (lf 6936696430122569564182) (lf 1712325) (lf 1712325)) (lf 811051) (lf 3162439))) (node (node (node (lf 11476770955) (lf 3309953) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1022408385615937568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603027) (lf 7969849227131725791292) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 84023517438318590189256710) (lf 1144016568389681198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860077) (lf 972885278296047684) (lf 68723570860077) (lf 68723570860077)) (lf 1777753) (lf 1007675)) (node (node (lf 14966595743) (lf 8486430120989594075200) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 7674566188674247294990) (lf 106115691389089) (lf 106115691389089)) (lf 1859683) (lf 3244321)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8117423158830949711894) (lf 14698520779) (lf 14698520779)) (lf 1663147) (lf 3375445))) (node (node (node (lf 112161729912970) (lf 9297996769550045495326) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819308723) (lf 1022425978070679588) (lf 12819308723) (lf 12819308723)) (node (lf 48933972254741) (lf 8191345264005464424508) (lf 48933972254741) (lf 48933972254741)) (lf 16712114389)) (node (node (lf 1532063) (lf 1135032458745249838) (lf 1532063) (lf 1532063)) (node (lf 106115557138605) (lf 1044959922884509788) (lf 106115557138605) (lf 106115557138605)) (lf 12765696389844703002698) (lf 1139548160517701820)) (node (node (lf 10625612834976808763408) (lf 116561923440716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8338874188302428700867) (lf 8117414147233648443406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 134705812644005) (lf 3522861)) (node (node (lf 90673421238059478307651620) (lf 1022408384273760268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625468941) (lf 6936804522011184791584) (lf 59929625468941) (lf 59929625468941)) (lf 16980484301) (lf 3195229))) (node (node (node (lf 2214731789) (lf 6862999537914772619308) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287171734) (lf 1022420481854636088) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 9003002018649834406084) (lf 16712130791)) (node (node (lf 1548437) (lf 125356405981236) (lf 1548437) (lf 1548437)) (node (lf 69823350956079) (lf 7231862344203410636812) (lf 69823350956079) (lf 69823350956079)) (lf 14832853197) (lf 3227907)) (node (node (lf 55528357404707) (lf 136353267253326) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 7969669061156398088212) (lf 56630687948871) (lf 56630687948871)) (lf 1621361843598295080) (lf 3359035)) (node (node (lf 8707709976289488486540) (lf 846754801915494414) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 8191291205416773091360) (lf 1695823) (lf 1695823)) (lf 16040730801) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p27172 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73c321845188a2114c00e4c1381a635c25edcc1317be0cd45ed4c13866e0ce46094dc78236371601e805e9b8719746e0c5870d5936fe2e48dbd830a077a692c9ad0a3221d24d8c6bd0d7626c264cc6810bea152c2c18d2498f717a433b86e697bb0cdc5ee4c1198f630442ab8c6e8ac7197464c85629b771a0432f84cd0d6136e622384848d6f260428a89ac8d6b1ad431486b69b6f0e6c1d0835e9b6b17d41dd84249b67197c224864298cb2d9c632840318c536c62fa84350c1936be32f84d10d5936b62fa858d1b5710dc3034b37966e0cd459c477f8432080a383c7070efd36a62a087e70ed6156c11e857505061aba6d3c64f0b8a150435c87e70ed6208c2ae824108c21b526cfc54b1b3d369633e8d848edf1dbc3aec8090eb9368e1db8c849b4317d43044c8d838a32326cfc5830cfe36020f3c1e70b8136766cd819d041e08226cdc5830be218226ccc3151b091ec640487b09b2306146c84d97843e08f26cac449090d364e11e87eb8fd620243b74d918cae15042e4821103820b042ad8d8f83be1d6e3f4881d0eb536362da860c9b171d943c24cad995a189a6c4c18514b1359601a8d6500a9361e21a86069b0b17cc3754d83852e0c3c1a84d818be215c26bfc5311a2135f614b86830d5d1fc62a48d7c8f5f1fc440e87ae9afb19742c385629af720243f54d798f72201c3a0816882cf10c40b38d778f72201c3a0470d902e1c3401a4d3d886234f401a4d75860a2312446c6f510ed1ca640f8728901b209c40686269103239c44682bd1101239e15f82c711cd35ce04281689ae3009422f84c901521f2c390c8210e4132ce15e8cb29adf1bd44a24d6d935e13c44b947cd8f9a205c6b14d6b857a223a6b4c88b1acf0af44484d658e2a1c2a6b1c73f02d11dde06a81670e7e205c3bb828e9ac3262c27989669abf13c4277895e9abb023405f4d5b9ab6260c28789a29ab7144428a89789ab326bc4bd851b1335355e4a989490a22251a6aac94909de25126a9c9ad12e213b44ca4d51938a26b428889a091cb004c00b80f29197239418282fb1195239647282f712ad353e32b880f903a203c3134d4d902e1f3238ec81f0e39352e0b087cd102e1cfa674c6770bca12e425b850d06fa1b9c674856c8f8f19ec24d87c70ad935263da871590421c52319c6330b6218ac2c686071a8f0e943564d4582b60d4a6a1c2f506a134ee69d89b884bb00d412e87ce9a7b34f43864d4181ae132469fc4330f9a34f640b87b69a771bd44a54d39816e04ca3edc6790a22110c26c87db0fca1e1c41d82a30b361b9a69bc1c3057e0a8a69ac6c10a0e31fa699c2a31a62137a244c09701891206240862f091134c63c487910fb934be36186850bee1baa696c6c10cca141c36c4d139a261baa3e2c81d0f891ece3f287b29a571e443c447f390121fca66ec5a319ba1e12694c5ef00ce349e108820a9a4b0e4c2b74d239956208a65cc6bf05f2348415085a11971348617c8c829a3f0dfc2b64d1d8ba61b6a68dc7411a33097401a4d178e7e1f4640b87768ef71f443f1877a8e0f1c1c3ac4d158baa181a689c6390561200640085a29a2317cc3744d0f8bae34361e28cfe904b019c5b047018e022092685c6310c82120a683c5e31a0d34260e582d91a0f01740ff47d390661f4a682c6650a0e1b72681c2dd0d8e177c28486de8ddf17cc3774d018896113400e44bb8d8e0c5c37844b5897618dc25a4cff8bea17021e1c3c707860072679c3bb19e533f634386e899b7152c2a781aa87c70f8c66d87a90c421fee38387fb0b451c0e38187da99f701741004cf9904e1f521dec3c1077a0072654cca90fa933de025835d013e0072674cce9106d33d62a6854f00391eae40487aa99e7178c6634cf1887e13b426b4cef8a92198c2ec856499db15242ee8cc68ecf1a3c061827a8e0b1c143b34ceb84520b446714ce9903a1fc2673c1c504111ff63fe85a299cb0b9c65a47c78fe620243e34ce38b6a16c418582b099c31b9c66b820899bf168c3ec8cdd9012200266dc4d707c61f4c41987a899b31f4c41988228ecb20243b24cd78eca202441c470f811e02d212ec8070e1d094e0b98196812b094c318825c81270254049864299ab088c1584cd38d1e0312252c22104f5127e24f84a50c8533460b981950326333e3358256999b05cc0ca4ccb998e170436280f288331064664c39707320fca20cc41906b5331e36381cb0b81331627385c099870efc2e04cc1895e12ac321474790421d1a3cfc81f0f3d1e063c088270e6932fe35c8cbd09b60a843e986170e0e208c36a4cbd8d721dfc3c387070e06208c3ed84d909b618542c986d499770c0c03381349973189426e4cb7839604141004cb58d82176433186da9967194435d8679087a32c665886d510461c1c3bf880b053e167c3134cb18b221654657c627053e32b6407881d0f0532ae419877e99531c0441a4ca78bc20b9c0ff4c898a82195c2e48c88994b088c12d4ca38a92158a650c68f0c85327e0be820f03bd327610781e099370a6412b4c9987421ab264bc37100393256362844f0a460f142744c938a920de42b34c91906a323e4138780991b087c14f4c8b8a8232260c2855c990f168c41a87fd904e1ff2642c6bd087e13bc26b4c838d7a0a8a418c83310613206059825698ff1994370435b86b60e5263ec6890de1) (q (ReplayFast.packedGroup 6 0x3a0617e8e7f838238b26f0c2951bc1389615c82f91c4939f634483150dd539ee0e28c829cf3178436d4e778452190a6fdc4bf1bf5395e3308e569ceb19b43214e738bc20b9c36d483f8bda20fa738c22906160ac2737c5f90d160e4c2b74e6d8722108a735c1850cae156a734c5a1054d399e1858297059e0d3270cc0b30526088470c4ccf852608846674e658c3e1b9a731c2bd101537861108de09cc30c2c14982cb0699397e1668e0c9cbb199c36d4e5b8cfa0bd43754e23861a0b44710ce211c461b6a339c673101d0b8e33382e30db5320614982210cda0b846404e59860633ea72bc2950d61395618181c50fba34ac1534dbb852e36ea729c5950da93946110829504a9393e33586429c9b01fc02a4e4b830a08f2724c65f052e1ac2723c43f09b139161b1855c9c87064412d4cd585aa3352720c0b31c3138fe1e185c08e0b1c142d14e1f8dda31f431c8e1e9c0717e47014e3d8b3a135a719c6530b9a38ca71dc05d0322080a71cc5cb0da91276260849c9c6f172c6f24e3583221592719c2c70da910862f784209c6319b405984849c5f083c716c0670bde082a68dcd1b02bd38ae10e82b09937198464d4e298b7e07fa713c3b700ce17bc2054e25997a0a82711c5a50b5a206a710c6290c621bac70fc5b50561387633680b30905386e2d084de9c3319b412b4e17832217742b34e15877e3802709c1c3043e0a92708c2b703860a8a707c43d08c538360e582b09c17088c3214e09809a0f92022c04500e9381e0e58cd49c0b073c0e88d009c070e4c20f46858d0a17dc3744e018bc601741fc4dff8cb2203a6fec3630b8e1f646bd85589bf715d43564df9889211fa324c6490886130469b4df7888e11fa6fac09719a537ce1b2878f006937c62ec86630db1162e02384228ac7162c2b14def8d760c1c10f86e7101a20d269bc3631a6d37b6021806c9bd7197c26886b09bd3379426d4789860e1e244134c05808601d25eacbd50ad6301268fc44706f2141423f42158e161da410a4c798b8e347a61dc69b0d2e30ea61bcc79186d34de2768d370f71379e41a8cf90f71379666c86d49bc7173436a4de18cc2095a6efc0c10e521bfa6eec5df0db1376e17486de9bb319f437444f989f2375e22484e89bab1f0c3f64dd385d232d227ec5df09fa1b626e8c2d11969373e2ef86da9b6717ec67e4da98bbe140c36c4c798d3231e26ccc5090bbe1b7a6bfc5090db135c622184f11acb0ec426b4d5d887e35061db84d69a6f118c3e087d6842f1c2c3b482169a67113c2744d1f86c61562689c5c50da933ee0e282a699e319f4674c5fb0dd110860e087f8817716cc21040b9817202ec37e86fe8f730ec43dc4ce18cae36a2658c6bb19d10f8e35e83e2991b00b469e4c7b803e3592473c6bf1a6520fe35d8ce090671ae46584821838635c23e3c5430f8d1f6e35f87da8ac715242b1481f810e350240ec67b1a3d206e3618d12902f1aec63d4815858a239a409c6c51b6520463618d9890171afc646480980523572403c6c31afd1dfe2eb877e90031afc69b47e58bc633ea3dcc6bd19e10a8e35f82a28ab315042ac40a78042029a2b6c5430ad906260118188830f008c0c34367804a0d9a1b2c02506c90da6012836880a3007c0284053803e014a02ac01f00a9030601480c0817f00a405f40bd805202f2055c021015501a60138068834700ac0d141a1805606820d3c02b034d02b601080ac86d700941b541a580560692054c02101510e0e0168382870b00b41c24381805a0e023abc8330ead1cce4198732838f201c0e34799900e1e623a4c8070e911e8e40387b88f2f201c3d1400f902e003a3c8c8170f2d1cb640b872c8e47205c39147718f221dc23afc7910ebd1ce63c887388f871f943e147ad8fca1eb239bc7e50e6d1fe640488008fd3207440d476d903a1db23e0c81d0f811e7640e87e88f1f1e3c3ce47e38f1e1fe23dec78f0f791e9e3c787a68e231f8c38847f78fc61fda3c6c7e30f191da63f187688ea31f8c3a8474b8fc61d2a402c7e3107d1f7e41087de8f2b20843ca46fd903e1bf23a6c81f0e99189e40a86269007204c31347ff9022189a3abc80b0c4d168e40285a28eab200c2d147138ffe168a0e3c755038d1c463ab81c6806b1c4c01a470b8e2200d2384c70b00691bfe3848034801f1bfc0074dcd86c6171c32a83e5009a08046e5c17d0ab91e263c487911b9320f437348278a320c1c15086250d760a8c2d0861f0b361b9c3eac835104e1f5426f429f8d7e0a7a153c6bf054d0a8635f82a0854b1afc15246d58d721b52373c6bb0dcd136e35e84da89bf1af426f44d78d7a135a26cc6bd09b1137635e84dc8ab715042ad455d8a8215726dbc54d1b6d36963618da49b0b1b0c6c24d818a9636026dac4351b6936c62ea8db09a13178c68446ef8d861bba68ec6c11a3934463618d1099fb1b0c67e4ce38452338a63fc6c118fd34163608d0499ab1b1c66a46ed8d861bb2375c6c30dd51ba636186e88de31b0c3784c7d8d8631f2274c6c509d11b7636086dc82f7153c0bd435f8a9a0d7a2b9c54b0ae515962a485648ae3152c2b8456f8a9615ba158c6c70561159e2a485668dc31b0437046df8d821b7a36dc6c10db51b6636086d893631ae44d847f18ba21fc26b8c2bf197a320a37ec6fd001d011e0368045008e1702229c5b903a2) (ReplayFast.packedGroup 6 0x23da71dc2b3057a38ec47b4ce59f7e33944c74fbf8b8617242e385c51142257c4ca82e71f7b142436f4fbb9a620a927dccdd313293ede1748d1c9f6b05cc0d54f0784420a4c7834fb38b0e19746be45738d1a15ca23ec6f5132d11ce239847d0c853ec60a58dec9f5f07bc440801300bd3eb632e85649f5714bc25a4fa9882e15860a9807286cb15840cb42678bae182a002c0250f221c340028364848b16942da81fc8097099c1224049809601227d3c2250039012602485c09f4b17d41dd85d50b813e8e3438d849c171b1c7054fa18a123b2a663ccc71f3f039c0718cf49f3b17540238db49c1f13cc7074f9b875a0f82782c2211e093e6631786370d613e5e1748d048c33186c30c85a29f2b1b7432d8667120125e6433853112f13cc62ec8f309f27160c35a4f9184520c2c72f4f8784520c2c7c34f8d9f1a04d27c7c44f0a4a13a27c6c73710753e2e14984a49f13175430283a307e53e1e14b827a9f0b17c42b74f838a561bb27b4c35508023da2764c0c71d911f3e68c87cf098d3e062e885649eff0fbc02f409d813e02727bec0371ef9324e2ed8c92834b081c0d24f7d80ee014a0f5c1eb0b81024e35186a901253dee68c874102c106962b581a4840704740b041fb83f616b41014427884e0e127bcc39b0979393e1108e4e9eef020c1ec80528e371c6c3de84329eeb1a1c2968ecc9ee721dc43a86f310e53dc61d483a50c1d3dbe34486ea9edb04e4244406980ee01a276fc5870ba21822139cedf018909b613682730c853dae0a584889ed312641c04c7d84ce097c321424d8bf631f2122c24d048a190a7b3c14f1ecd3b0638a8ec0991b00b41aa8df2849f25ac4d384f1136d091e05a8247049e190a020c1b5004603540438c8c807f00fc02085c09ecf129c244472d811a1cb27b2c405024e01a27b1c08700fa2ce27b0c3550ad60e0a0a8c1511bd93d7e33286dc9d9b17ec3784db3856a0bdc4054d618a5a36ca1bdc2ed1d990d661ac837a9aa73d7c6b08d529ebf357c6a94f5d829e12222afc55f04a53d6e25380c49eb30e5400a80709eaf06ac00980709eab009468c4f538cce198c0cb4a55808633d250ec5b91ea508d611a8a5514fe08ec50e4a0b80f2282a7a9cf4b0401293650a80d3149902f6063808d01793d4631a863f028e05041404e9984763a62514c0d7019e28a2510c03b00d908d67a88a21046a285a7a8c237047229627a7c025004629724f6c07f010e27b2760c7211d813d363fc878505492a1e655876a93c72a1c54283d913c52a2e06480be95132a2c34b869915112a2e545869b15b13d2e2a4854f032d3d26524845f14993d1e3fb870a842708141094f458b1a181a7a1c6350c5a0e9c6a34f418a36219a79fc52112f13cf632b855704793cee4d1837f13053ce60488f37807a33d279ac62d0db13cce3ee8d2b05413cc633186e09e5f03a4072801c9e5b17ec2998c7c9c6b19ac71a477b8a22248a12ec25d09851316147877b09893cae2ee8ca29e530f142124f2782e6064a6d4c6651b513c96114868d04f508be11781cf05613c8e2ed83710acd3c862f182008c07180c2ff85c09e3f110c26f4f1d877e13a2742c65b1d093c6e2f885830c0d3c662e98f1785ae397273ac4471ce938de341827a8c2335c42788e368c1f18442d2860e9e2b150c40e4f138cb63472788c12b16753c3e66c84dc9e1b0e4c34584b29ac71c346b14e778d0639da785c2d11ce13c261b085589cef1b1c73b4eb78392073475b4c938cd2324a783c66b03223c1616f82549e0706ac13c4d97850a365a780c22905613bfe1f0842b0c0d322e1b18c8a9dfb16042f886069df717cc67e4ef98d2e118a77bc7f90ffd37063408dc09deb35ec3ec47ed8ab20f843d687ec9de71b0c3448ec69de3070c14f4eef86f21fc2776c55d06c20fea775c0b3090d3ba611380af04ad3b9e10181ff0316073400e4ee5889213ec70e4ee38d060a542524ee186f2121a71ac5dd1c69026e04d80c5094209b435046a59142229427788ac8137026404d86a18d4a1a8432141a1840e068276fc09b0132190a76ec14100d93b6e25480c487fb16942d983f687eb0ff42d583f49db31ca405e811d00d93b5e2d685bf07f13b5619881688f9b00cc01887cd09851da612580b48e6319ac2b344278f4e1cc205dc0bb084d084e385876904253b4e1b2878f0e3513e61df84f89da318a431b84829d9f14142414ead84423ab2766c5e11d97199c370427f836a008c01480cb1a3109de13f863904ed1cb639680c09d9302340544ec78442190a762c177032d3b0e04880b49d83029c00380509d7f09ac1308642813b02743214ebd83461d343a24ebb8de62542749c0a71d2602fa75cc09d00393ade113801c9d6b18c413d4eb3807601ba758c63f0c6a09f2757c66d0166065412d4ead8d0609e2755c0871a793aa601d805e9d4f264427789a89d4b223c162892c9d4714444d34ea1995a202a74fc26704c636023ddc7f70f7515fe38587f70afd3a7631c8641096d3a6e0e2820a9d3305c40c3488183de065243fca2d0476299240ac881102a0ae4161887e9d2f0c0c0e28cbb0f020a8a650c6c70452328274ac5f9035215ca749c7210e553a461848e8f8bda1b9a746c6511c71378e3288de29d17171c7224e89843e0ad41504e8787620f92742c5e105b61b6a741c6831cad))) (q (q (ReplayFast.packedGroup 6 0x1c4a807c43f201d413e28684d6987710fc61d504d923213b4492504b875a407a824c7c108c5327e2a185e7076e1fe2339c5430ce52c0e64f85648e6306443988b031865411e34784528e471c8c3db496989e613bc4b450458bf215ba771c66104420a547718fdf04b1410e32886b9208310f4806459f8b3e188c14f44918922203a81fc50f1b4540f63418661052a1aca81dc4ef1c8d3fa62778fe8a07315d463c50378cfe15ba81ac3ad0ff140ce2f787f8a06332ac3e982b909de32e2817c4ef205939fe1088e7ea05b145c6ae4dcb86c6372c04a502b85fa38b26a4cd49085d40a618a8e06a01b150c8064e518cc23942813c2f7038a0a8a812c5c70ab1408e3e08468a043173c15a864b030a0d8c40e87eb0ab9407e2a185e70ff140766688094a037113c3214e8789da3a1a80cc01b06e2159a80bc1c3056a077c3b7881ca02b1374809c5a105452c0e1b080a108d12c0658183d716013eee7dd8c08a0231674407500f99be3022806c67b101d402e3ce871282f708940bd5009837e1fe266fc6bf0fae1f744078d2b0b3e0a9a604c4ed18292ea627683b119bd2d1e6048b47025a2ea20bdc1c902f5401e2d585bf040140161db88e69fcb3f94079500380b201b26cbc43f09da0ec46cb8c82893b19d424e48bd8c660e8c71a485f87760fe242cc8bd10be0bdc42c4019803203ca721c09d01e522f617c82fd117930ce3358e42960f30cc1ec8b06a00316ac3054cc38baa330a7ffc4ed1fe13fe62a08ff89ffb025412b866b0329337e66f8c149ff738b464b8cf90ec13fe62e48fce9fef173c3fc4ff596762e7c0968bf286af0d5c1e64ff396862e940968c0697672ecc5de812716552ece091811f16c12d665ac8be9173a04b459c4b5996b22ecc0938b28963b2de45c5812d16392bc657d8ae5025a2bc2703c2d31c0d325e21f8517076e137a1f8c66b192d0fb61f683f10b813fc632a83631fe2305621f83b109b92e3660b8c1508ba2e327f8cef50ab93fbe2d285b307e52d7e5af8bf1023e2eea64bc5db1946325c2b24fed99be13727f5c5b50b7216fc2c54fe9887e137222bc35d08ad3f9e1de83f89fcb005422b4c97831e325a2b3c1930acd3f8e10c8fe18bae18327efc08f01893f3e2f7821103823f3a7eec17d0ab53f6e107860e8ab71714327855a9fb33f6479743cb879600727ecc455079213a27ebc3bf00ba178c1fd417b831605ea7eacfd50c8213a27eac4e90c5e115412a818b1e5d3f4e0e28fd1906a323c1534fcf876e3f363828e2c9f97174c6c286290db53d3635f8f4c9f930ad40c28ef1150e20727e3c2c1042207046df4fc39cfa16d47124fc18cfa1baa7dfc1cb1e0136766ce8d9e9f1b17b429080671f1a1b9a790c1971e4137a61d884f11bd13ef635d85ed038a0c143fc87850fb20a9c31284dc9d570aec7554ef1843e0aec7784fa78cae1e143c18d7b0eda156c34c823c9d57087c0e1829f0f0a1e0c3ae876d0cae06146df823d041e0a0c1a540b9805202e2396c0c70e59131606c84c49963150c65843e387620f8a707c0d71d55114e3638452815f0bac0574d378ca2383a0d2c1b303491dee3bd89248f1314643c44c3b8caa34da61bcc3b186d3e862e98fc89e0b0a4c7824f6580fa3d92727c5491c9d3a660d68e989edf033c0544ebb8dee3aea724c6831c913c561778fa0943b169c50e4ead852a3ab277ec5e71e293a562e88efc9d0b1a3474a4809818e2022403c687100d204634488109c2f0c6479646338cd6385a2d4c5a90c652d6608f812316b1389618a8f00844f089c7d34d978f0e1c0c26e481d8c9a365a2c8c591103a389449082d90b86263c2e385c512be3ef44ca4591903a389449082d903961b1c2e185490b22265c2f985c1196a26542e5895f0fca063472ec0e30779164672e89930b221bdc4a24e5d903a38944908591128a170c74289950b8a39744c74e25903a16444a285c31c4a0bc44ca85c5131e3dbc72ece5d08f93dbe40e8e2505e226542c88f239ede2512712c81d0b8638947e589971f9226542e2898f0b2225147b78e5d8cfa158a712cfbf11ee087c72e850d0b2225142758f23132a172c4af84ff1316389443486f90dea264c4cb83191b493c8e2848fc112bd397640e85c31e46397447b4f239f8e3c8c4c584ff0a02257c2e589949e473f1c2758591128a3c8c74487870e06164c26e8443130e3bec4cb86f5132a14247e14fc78b22251440e85c31f96265c7e48fc71329389e28b8e269f9716444a2881d0b861bd44ca8fc985e21b7a7e3c6f91a2219f44c94fc58cfa3442791c2f711a102be33581910fca3c8c0e681c9003a089c057825a9f87257c2e58995103a0bc47e0c5c7196a263a7dfc81d0b8639767df899505da39727dfc591128a20742e2898f1c6a161c7b74fb98df225127b7c6f9132538ee1cb856e99cb145426d481d914217244c785cd132a173c4af85091be116467df898f0b2222842e68fb88b233f0c4cb85f30b2224840e582cd10370c3440d45918b221e147df898f19ca265410c8fc3132e17cc2e185cb12be165471d8fc1053e0bd47b7459199ca26547df898f0b8608647e189970be618242c089910b96257c6d889770aea183421585910b1e1ec43f9881d130e1a1c77d8525100e14344c588691c4e23427e1cce5132a3efc4c786f31f66264a7e0c21f1e0e) (ReplayFast.packedGroup 6 0x10fc18e864b0d223cc440e89b906c6171c6048ff10fae08ec811501782fa171c7f850098aca0c9c80486f905ba25c2804c32712e63f0c2b2c6f70ac93bfe3d58d7b0a82171c8048dcc9d3f16047374e3b831e06aa6cbc36311fd1a4e2c08e3b1945176628f899a8acb0c9c3258d970aca25cc4d7892f0d7a10fc34982ef120a0bc445785cf204226e433185d911ba087c6d982110f06405c339817d212e26fa349c9af087e1af419389730c9632d44dc83630b8e174c36d8667120a087c3498d319b662372349c5410f0a1e0c6bd880f0d26156240ec29b184515966cb8e9f103a0c9c2e982ef11d20a1448c8925209a0acc325868920e641d46888eff117641f428689270f72198c3ec87d70eba1d943f482f1111e173c73f81c1042235840ef892302fa130433a85650d3f15d434f481d9d3e365c19382ef05661a248398d111b0a143417a881d087e419c698906920ee23cc46684eb0f0a37c43ae896b05e23f1c44c481d8d12361417a90730ba60bbc35f82b30c96235443688fd038a087c6d982f10f0a1e0c83c88a50eca1db43318211103a38b40be897b0aca35842c0899b208226a274fcd97064e192c65a90630c523a7c82689251232249c77fc5c706c60ec42f985d31a2214343dc87d91af61eac77f8c789d3f199c3148e9ea1030e8c1cf86069d3f1afc65a83270c9617cc6888d852102259c47e89a711aa0a1415a821f0a8236cc3c28d2b1af631e42ba86930d2e15dc31389a9087a15bc74f899b09463082698c2f9181234c483b5081887e32d42f985d31a22361436f850d05ea13ac26c90690fb20ad46bd87ab11e623fc63c83b106c6171c77fc5751dfd419e83388630f0e1c0c3dc5069a0ee34c426c50639a3a365a824c5411959365e82490870566365a824d0872092365c845908d03aa41a449650499b2e3a942eb84590d120c9c45e8d530c96344428686f912e226b44db864920913a968408ea49b2f1a2483183270df225c44d6892d11b607146cb50998a2a357284bc5810ac9203635f8c8f10193d062f688da9e7f3cfc28f8f409e7f3cfc43544fd90f2235c0c285c90ab90c9e1938d03212d0c9e84b85df09fa426437b892f120a14246f886df13720bc44578fc90b9206141939016a13732a46a050999a42425e27e9086a12b0bfc45d5089a112424e84985210a3225ea849c9af0a2e260a848c159211f010c038508d85720ad4481508ba116240c16088aca1170b0c1628888a11321dc436851510cd1ade35b89c4a10f0c7475d86f91389421617d908385ee2372840c2b9056e22b283fc2c310b541f645d82fd10b93e0e2948ce89e2b1a246c8c3191f05349e29886ec9a43177c78a44fd89fa34841df86f90baa13fc6c88b4181d624b227ecd210df213fc0708b411a4e21d427e8df11f4218a47fc906385ea3612693cb411a4213fc2f98cfd0df2192c17c8d27087a13042f98cfd09fe0be469383bf0baa1a2483188191b231b7c081843907f1206633a82f90d7e240c46d8981050a087c83681c51b6617bc033876110321e0c106869f201a06742ba8d811379349e4d08df11f42416a5a0cd210d2211642f98cfd09a61be42ea8f15134213042f985d51e2a038443a86c3063a418c46d898100ce349c602833102da2d02693c5d51e2a236c43a898100ce17bc0e282f91b0e0bac4568d270ec2323c7084d87953a01145ae4d219a4241d437c8d210baa36446c385091be21b647d086291b0a344417a81551ff1416e47d899d1f92228a7fcc85b10de3f2442a4d918df234842ea8f151b0f41cc43a4d219a423fe408e86f90baa17cc83e905b0a121b7c6f886d91f420b744938629111e23a445d8d911a2215d46c38536a0fb1be42ea8f1520b720444964d2185f23fe437c85d5063a192c83e843f1a42416c28486df1be23e84159908120f641be8378db0a0b70be435f89031342236c10f82b51d1219d428981c50f0640444734d218df20be483e8ff90baa17cc18e864b1e2a268426086750a26236c0e2905b086a36c4303857520de13ac72387d70fba1fa4695869f0656348282dc2f920b541f62ea89ad1e2a41fa7fcd07d1f460bd46b086f90baa420c40886bd125a247445d85091be23e844938ff9111d420e4d689250a120b7436f5081887e325c82c87dd038634ac7448888a0ff26b42848df11f4241e283ecfa305ea358437c85d520b63c5428486df1be23e84159907920ee1e1c3818c9720f723d444e8fc912f941e647e88a51f92269a82dc9ad1302236c21f81c520b541de8138e89117101160228cc299fb149467e50758be639f4344907110b941ce344907186323612837d057043541b664786bf056a087c17c880d8b3e2032835c2f91d1141a615982c311d24144444506790ae36cc42d506585ee0be442b506381c213fc42f8529200636d25b9c0670a3a2dca73fc8bb1cfe2472830c2f90545217e2ea843510bd25e64bc88670a5a21aa4bcc11d0a6625e282fcb65177e047c5fb505d886a0eec1fb505b992e145c82c8ffb0fba0cb439c8cbaa0b30edc17c851711cd415e21a83bb1c01415617581cb198e1f940c58e5ca09325c44d089b7076230243ec8d7b0f5637340df88db0b8e150435e8c0917521f642f485ef1af626f48248980a0a7172c4b5505183963892824d0391cdd1c4e1d884ed087e15042e383632092)) (q (ReplayFast.packedGroup 6 0xc9c834906301c21cb2568cab3195d1cb639689a30cea130421e869108b2134c43b86b90c9623741818ab315a2241410f8cad1cc52b46170906d187e086415f88ae8e5b0c9c325887711ba0c0c3968c9509d603ec84688af0ec70afc3b18de28e5b21dc46e8303038a11644c18ad1120a0af473187850f0e34ac3b28737105e38b43968e3992e613cc71c472d80ce0c0c227848b1e3a14340728c051d2e04dc05a80c9010a2c7c0b4872d0e7d2b4643b88dd1306019c18182e120da086403988af057e2d6a410c6f3064e2b444108dfd12a60c2c4974dfd86220c54489482185ea1bcc193864b1042254c4d7830f11ba071481982bd057e1b4448288af0bae086478389b90a8241dc2fa8db10c1225cc2ba8dfd181141de4d786b92112260c81d903fa0421f62819c4ef19061e1c6958703105e41ea410c2f50d720c9c3258689062223144a481c5087e13bc688850d207620843ec87d70fba224c3e08d2b0bae0a8c1538e6305661b44311821d11de1cc44a59021127a14b44a384c10c92118c49c836100ba4172810c3b720652b463798ad12042037c831892ea0430c9c37990690d22116481f86890d1e26bc43b89a30a7224bc26984c10a263e44167902118b622bc1638904a07f41f46c289af125e13bc3638f91059e22bc6718e710b7240844828e3310461f4c817903b1812260c2868f9d12e54086167822f04523e441498e6101ea3ff2568c3270de641a435c864b0d22116483b84d3214205ac83189af1346423421f84ef098219d44579021057e378c48288291046087c3e087d31f9a203c231903f0a822b441b089831372142c08c85d120b94286348845920ee134c379909d135e21dc4d185390982144c633909f8606237284ec689212f1bac37685fb0a6d41de19386f320d21a3c83b816b01863e2c69389af120a13bc15e821f211a22bc0e18e331cf6208a846c2e520f308641a750778d1e1bcc83e9079060641da83ecd8510ed41e6379868f20ee0c9c834864b20f2398c15e87871a561c0c4178d85135e13bc83dc6d50b263fa283cc68f1f462414110829305c241b413c834d043203d480e50779b0a2372836c29305c20d2a834c95320c71a246c2420985c20a4c110868f04f20674104820d041e019c1a4898120b703ec64a4f1d89fe3c726e5c55d02fa1dfa399c6c5089e1a3c72789b90a8208844158d7b0e66372c1d583c50ff217bc4c14dcb89d213fc0808dcb12e51cce411873310561d94347850d0a46260c03385ef041a067413e80b7026d328e2e88ca2a057246418288cca047175c0ff499b8d22116426989af1336130446a80df0a7221b428f830918cd4086170829306994026288886a9ff308bc0d54f799ef212da7e6c64b087a130433a8a9b101d3c5e27f8fd69d7332f42b24e7b99560a9242cc11b007a03ca40cc6890b3f0c446c24565860639ea193d023064e1be42b2892c864f1a4422c885909a60c9c2cf864b0dee206484389a3120a10f4260867511ba087c15a86bf1b661e0c40782f1153515962cf8abf0ac9206642c859f0aca1a2478a8f83157e1be4193864b134221d421e84c1103121662b2859f10b22afe2f082f120110dee1158eb8864f167c17690870b3e0c9c176c6670bc20bb436d432786f61594193859f0d1222f417580eb1e2a3e0c7e68abf1e2e1be419789b7125a21d44c085410b8e1afc0e283ad0bde1c148154fcd8d221164269859f064e1be44b889b7134217cc2eb908106c613046234f1792320ae44b8437b8aca167c1bd88589cff0e8c1cf860a957f22ec15c88da87970f241e5437b8a020dea42cd067210d1fa62e986d88b3f3f342b283270b3e1fa416e850105de1bdc6f8892f115e25cc482902113711fa62cf90868ec7348c400469f938a21d429089808b3f408c7e68565063a192c834859f05e6140434f888f1146222435f843d0cea087c43c8db30f06203c2a08df111511a7e2b2831d1f9a167c17985010d22116483484d30d123c547c18df11e2e216421e84c10cea1d8c2e986d90c5a17cc34f47639e2e1d8c3c18abf1de21fa410888b8957f3c5c73f885c8fd31e0c3b18ff9038641ec778902b11711a7e193831d1f9a0bcc2e990811e2e416c325879d0fd2322c55f820f066a1a7c3044c8b8b9e249c64588e8957f1594362864b1ff2070c83d8abf06c623fc46b906d0ec238b255fc6bf157e203c023821f16d2019c45c505b923223cc7e4896a90b3416c491459f9f9a0bbc8318fcd05de1a241598565064e1be478a8f8312e224b446d898110b221d42e786bf038608441d685ef1c5a1d84647859f0ff941d608384e8a0d31594833c5251df541963b2902a9f1f3e3c2d98cfca0c71be44564fcd9f9a408e07585649f9b1bdc1938fcd12e624bc84388af196a174c4dc86db2042199c4824fcd9f9a159480bc5d32013140436f4fcd8df21594193869108b23a944b8892d115a17cc35f85cf038633f426989a109822a6c78a868910b221d446d8f83042226041d685ef1f993c5e832907c903b0a0c1b1864b0f3a1f047228c7902fa1a7404a80a108d5159637b85650c96402481189af210e13b42e98f1720c622bc16d8cb5103a26e480b8cb6a0c70b742e78f17120a32d44dc81851c8a1fbc3af8fc711b941360be8ff0a04720442b24e8184223a02349c5f10d252076482828509da) (ReplayFast.packedGroup 6 0x13ac2808509135e25cc2e38ff102fa06144578219211a04440fd43ef9032030619389530d1241c402283270c96218483182f51bfa23140608947087a19d41f78425129111966f8894a884b140435f85d3157e08246f8889311de252c778821f20910fbe33a843d064e192c289820b043e23bc69082ef127209463248cb51295082e35f8e5919be1e0c80884de8413199c17786da81830c9c83188c51bfa1a2402280c11292149468840c185ea0c9c43081c50be6174c6b0893d192e3fec3ec820f0f6218342158e26808b011406089c5064e254410488db0bda0c3c43a830b125a19c4325869108b2082c481825109a6268421e84c10a3e37bc2a0854315aa26dc4de853d0d1a17c42c08e95082615ba128c045064e2544104830b125a082c481821f11b60714187887505ea094406089c50ce21a3c22783ef084a09947bc850d0d6d10961938951084a325482d810706a5109610f88db038a271443a86710e590fbe185892d11b6071418782f5041e1a7c2fa83c50a4637b421b842484170114193895104120c2c49688db038a03044e285ed061e21d417a82510ce21aec325869108b20a4c170860309a6268421e84c10a3e3a4441c8837106a35ec3e087c5093a126c05b820b06a60fbc2fa8db112e211942eb8f070c1240e44db446585c20a4c11088ad0b9e1194050901d04ae18a413e446585c2119423383dd06c60f444db87fd199e04244f743ef934221d446d83ef1301082e1be88db138a0c3c43a8e9110721d94185892d038a17b417a820f06821a7c41f820b0bea0f140ce8061023e15cc21189bd0c0a2f52301c2e1052608844e288db10ea180c1a9815b20b63e344c0460385c2236c362820f04321a7c2fa83c5192a148c07480e51bda040467a8f29012a3ff40ba86028d3f21d44e289810d3e38b466b8e90841309440228b4104a2038402280c1138a19c4325869108b221d418382091206203426989a1087a130428f8ab31e8237ba406c0450412240c06089c510ea0c1c128832712a2203482d8c950a46423408388ad057637b4410cc4317da20760938b5a901b011406089c50ce2082448188db038a087c43a83070e5b1a7c35bcfd11d21082602280c1138a21d418382510d8a19c419389510d22116414982e120da0d3446d81c50412134c4d084c10a3e30ac6338ab50d3214f463485f5078a10dc1ce86010b1508264e285ed10ea082482d87650d3e20e47484251808a03044e28671064e25444d6843f04a20c3c46d88751a4a3a4441a8cf9192e1ee426f84d9130225c41d584eb0bea175421a83f30746181a128c04501822714338832712a2094449686c7135a271416780df19c639c411788751a4a236c07380e30b7216fc748801d106a33e43dc8c9712e226047ce8673886a37b4736853884a301144d6843f0182271433886bb064e2544325869108b20944481821f0e5a05ac84688ad03860aec33984d313421304568830511b519ce022832712a203044e2867104a2240c32589ad087e1cb40b5908d115a0aec10f86bb11b60c142f68ef1101a1e0c41a8673101e1b9c4de85410d6e39bc2c089b68e5b087c4d688751a4a0c1c66f84df0b3216746f7425185260b84836834d041e056c0b588db10ea349418281c51d2220fc41d819d0e6e34e413b40c1864e011440c8950808b208439686f3008a0c9c4a9830f10ee2374185892f0d220bd435c864b08b2030426989a3087a19d41288905057a087c73188330f0613cc7e6900d101e25cc19d89bf0a8217542f889b90e67160430442518de6237443b80c113461304348845909a60c9c4a9864b05c209444b987330bea207415f88af0bae08647838609137215d41b18c791baa34da40ec5cb09e60c9c4a982931346130421e869108b2134c3258c210daa20a43e0881d08ca26e40508cce8e67268c43b88dd13060fbe29e807316e5094617082930de60efc27f8251057e22bc82b853d1fa9094617082930d22134c610869918ba09447c48db084a3268c43b89830a7a147462d40c18de61ae43258251120a0af410f8e630f0a1e0c3c38d2b0eca1cdc4178e39089e122c0e283270c9613fc78e8c950a1a260c74b85ef00ce38b41068137010a06bc06481690e761ca43a680c10016110433981a284a3113c34781c50de60c9c4a986c50d72192c14982e11c9e26e42a085c50e66094436a82bf115e08641a983ef12e60d8c82d8983075a1c143f387a91c12372a382c5ef075a1fea1f7c5d709fe341c7eb85b51cfd094622781c509d613cc3698c9512e6260c78e850d1d2e0a8c0ad878506a61d94717404585ea0c9c325869108b21a2478a8f83062237f42f98cfd09a6251c21e84c10cea011412888ee808b2184462893d00ce1b1435c82bd043e398c419878309e6203c49c853f008a2832128c947087a2184462893d00ce071435c825107de24e42e583ad0e0a2ba444985d7117a252c73f807306c62da2574c6b9057e378c419882b0c461082382c0670bde083c0398e2d141a1c121f7c6c509fe2b4c0228b7084a3251c43088c5127a019c36284f30da624e46c385d505d6224c657860d0c1201cc5a98251164211845b4839707de2dac574837f03b225345a58581199a15ca128c25102262d2c0ec8ae8995f07141078e2d0ec2323c151472d90421bcc396906301d624ba396c6f31042)))) (q (q (ReplayFast.packedGroup 6 0x1247214f53808603ca6bfc65b1afd3cae32d8fb69e5317441dd8379086a14141f94f1587360e9405d4f0d871602ea785c447099a12da049c29b0126134405a4ef9808e17d40394ef7a10e270437a89c29d9707cc10d4eb78ba63a4e32d86d89d170e5c2594e6d85ba3412735c3bb086a0fca64ec0b30cda096a581c4430a1e3502305c5c9077610d442f85f50c16013464e47338ba21ccc2c08b02986713ac243419185d602cc319819118660dcc75b4cef87621fe22b8ccef1e4e15c2734c2bd057223c2722c6551c8939562ed901899871b146614c2b8cf230aa70ac4ff1c2938fe32a8e8a9c7b175482e4c798caa31e26e0c5c91cd5177632e8dc08323177417580b30c6606441008c3306e6015c1134e3982d60d226c9c5c91cd606146c94e2f8baa182263fc50705e2178463f438f8b020e3a713c2e5116d388621a841e9c130ba46cc4e038be63f8a6fec2e116d1349e34383131a4d37be0468e929bcf071414f42678aea10ac1334dd581fa401a69ccc8f19f234e26e9c6691e55372e2fa84228fd717ac3f5460b8c160fcc2ba8f089b0f17d471f4d399cd2137a691c5cb206934562a085c719d71afc2f681c50ff12ba6574878299af14bc7864ccf9bce1b9a657cc670a2a426a654cd2b107a1e1c38184430a221b9c2cc84de8b2f34ac41e8783088614442cb880e99171bcc4ca4c698ba634b24cdc5f51335319e2f585150dcd30ae2f5851b0dcd1a2e2d585b30c1107c60f281f10b8115be2c2838f8d1617c41c7856e9407019c50143c180b20f041fc4c1580ce14845b34bd5838a2d025b9ccab10152dc62fa8f9c96d71cec0b14b698432341c5a9c5b516412d2e2eb860896830a7c69186d48e6717c43994b218bae086430483a71fc50d960e4836495d31db411e4ad59cbe18e46c24ad1886a37b42114ab584323422559c06716b50c9e2bb85c9064d2a1e28087fe93df086431341659052208c40787d31c79058e0b1802f02c9266e21a8d149087210c49647338ba21cca4b5c1c50e09210e379892e8b2f165c373484182d6423241bc2dd1c411fae1d68ff68eb708646d847579ac224f2389c30310151ade666827c8c971d6c6df46498d1a411227ec20f05060d42193c1851cd61fac1204215843e070c0c282a5150e0902060c57508563f6a022c215018219c435d80450c96192421f83270e2615042a8875709d6142441b823110820d8c2e384fd0e26171c1d885510a821aec45d85ed0d6e21740b5830f211a223c0e0900b1915210648c80df119a218c28c8e911952136227ecf0b1f2206fc6048ba90fb217b46bd84fc906f14242a086bb1f6e199c47488f31e16171c0df88b90bda2ea23abc0450ffe0c9a389c2e90d3e142465a892712d6037c46b886f0d6f302428c870310763a42193c649018219c41938045042a244c06f8861118a1464748883519f21ee468189388c93085402283270c920ba480b8045042a0c9c06086e30c920ba44928f0b19d60c2c07380e3045e174c2df899b08a20074840838906bd19264a483ef81d6244a128c30f0ecd08563258045018219c435b821507de20dc28488410c92210c2a084eb087e0ba435d8713043e203c3ab87830fce1efc4f78ef104a2226410c88cd1cb2218c506c16b061e0d3a4f7c6bb087e150440787d7053a30548154713808a1adc32580c10ce20fbc41b85091082192442188f31172171c1d885410d76192c2f681c50e261fec34b87e718f1210e47f896b10860c1446b4843843e403a420c0450d6e085441fc2e90cce3472324c6b70c92085241bc6b7008a1ffc10a480d8bc21b7a2bcc5c90af11ade02285010d6e1ffe174869e8ee33e9c15246b7808a140406083270ba61adc4a586d711de1b7c17888930b9215e4183872d81c2218236bc2ef1d951ade2808df08c93374c02243ef808a085417480c10c96174c34f8209196a142447e89a712ce087c2e383ef05ea23540e28579114a086431387e719560a9a313c5c71c8a31e40be8575048a18222bcc21f05763bc40c28fa687df0ba465a89a70ba6082447e869f1a3a0fbc75588a504324234088877f194e07247a943ef860a2352128c3631df231e210ac327129210fc4218841018219c4022864b0ba60fbc28489390762094415982f105de1b5c44988ef0386173c10a821f129610944a6868d0d25109635d842484a30c9c4a4804507de142449c80c10af2189c4a3851104a1189e19388ef043e01141f7850912720ec4275843f018219c435d864b0c4e252c2a085c706c61ffc4078d7b0f561f5c7458c7907ca0f843dc909902fa06142bb804d0856143449e8893129a401c7014627996a01122bcc04508cb174c10444258a86179477b43ef808a0c9c2e9843f10862104060864b07de0acc17882ef112623bc2328215843e070c33886bb0a8217240c287ff0c4e35ec3ae87711a5639ac6df81e3047a0a7c2bc808105120c1410a43ef8dbe0112060c0450c9603041f78425061e037c0b5892f05d2174c34f908d196a0b8c1a68509115e26e4482828312e617240c282bb043e364c722442587de011406082e910ee1094185892f11ba192480b89ae8d3f174c36f464985d2174c36f82e30a1224144b9821f1caa3022212c3ef008a10940604603999a09da24eccab0fcd119e110829304f1109617485d305c632d436f89051372) (q (ReplayFast.packedGroup 6 0x136a16bc5f30be2270c4dd80eb01be26ac16b8f91129d39862eb905485af179433b88730a32003c1808e610dce24ac41a8cf91e2e0b5c36e850389d6391c26d89930762140c4b74f178dc63bda730c5e5060219dc28c86e7106a33e43c482b3056e0ae445589c118fe373c4c987b912dd3886362901a901b0b9c4064e19860e14843734dcd85660ae415e894f1c3224026bbc50d1d2223626a2cc8519cf41cc4394c8586062362623c30511b12e562ef82b30cb20b74178892b11563bc410f81c30b9206143c287830f0e35ec3ae876d0e06182c2ae824112fe11846ae45979de2087c2cb4b5384423f6a4f7c3110ddd25ae29b86e88fd70c447c547cf972a1184623466d877638821f3c6bf0f9d003e007804507cd199e17e8fce87cf0f9c3368667001e1be440c89448e731ce426f47cf8a2e1eee1db900d0f0a1f643dd8e588ccf199c33689948f77189426f47b7876e32ec39a8cf9191e137c3128cfa8e731f7439c81368f571ae480c4705877e17547fb46bb8d7e25aa335c17503a519861f9811907ed0f9e33683e7001e191602289968b3f04ec03944bb833a339a235c5f5083d059e06b808702cd11066bb843087cf003c02283e6881703540b48d1705150f9e333866d132a1bcc00743af98d604945ba417f820a0fca007c4bb0cc2003c4e141358a2e337a007c00f0c5a18ac330859f13de05fc09a897f1f4a06fc1dd84351156253c2ea866b201e171432288d90bda0ebc17a830f0616102c495850d057e1b9c35d861f07e613ac5a043af8baa18b43158fa5086a0eec2fa83af07cb0e744cd43af8c523e2c3158423083e055c7f541358cc22364330859f13de05fc80783af1156253c2f583e512560afc0e182930c620c1461586e7133e187c7ed829f10e61e143c380670eca1cdc1708e9b026a083c6a243e58cc2167c730894e875f1984007862f0a1a145478e89aa82ff1984007859f129e0b7c10c85d502fe2d4c0ff417f80ba003e00785d70f76403c330866d132625bc279884710921ae4335864502fe26ac1d883af10e614643dc8f470fb2166c77f43af8cda1984335900f132625bc27983b10b8a150406f892b03af3ef446c417f8cc2003c075892b0b3e253c4b7866d132619ac80785c50d7215043228f170fce23640e2870512fe028e2fa84371fc5003e80786610cda264c4b784f30b3e253c33585c50c8a22ac0078dcd0da9025607589aa801f1984455866d132619ac4b78363201e13cc2e286b90a8220ac6bd87ab1c7e31e474b818103ae0f941d889ab190a1984336866b0a82403c35c85c51056264c4b784f306c622ac6bd8e3f03ae25fc63c87ab1d2e06041f283b113560ebc1d9817f02fa20a43e0875d0f76167c4a7884710921914007804f014602841498094814719842cf894f108e212433689930c8a11ac234843d0f9e267c06c80d720b60a4c5ef400f87ce078404484311a7a1edc0078441014611a23ddc6610b3e0b844a7457d85260d4a1f2c7ab0ff20f841f285e5010615f43dd843083af1eac1d681d70fd53c5e2eb821905be189a74bc5a103ad1ff60e087fc9b230c1c15149ef8cc219b44c988350e02323c335900f0b8a19144f786d5207e13cc4d5896f01d639bc49580e1115621cc183880093df19842cf894f0cda403c4f78d911bfa22ac6e6c2bf1cc224aa6c8c9ab132620d467c8c0912dd27be80786610b3e253c170866d132620e46bd866b0c8a36444b78c851156175c4f74c85857e32126c8c661201e03ac737892b057e22aa2cfc4bb0cc2199c77b44bba01e198431484bb208a167c15c89ab1b2221cc17c8d111f0614344bf88d900ce17bc8138e970f0a0ce47eb4c8581d624aa25dc6610cda264c80b90490b3e3c5c1db866d0cc2403c81f85f30cd6171435c85410c8a18a449584bb190a337c3ec82b3058a35ec3d59021115606fc2eb90551b9a25ba25dc50d0a2e12ec43950498b3e3c5c3368661201e40fc33585c50d72150432282b90daa20ac80688d88b3f19844a786290b3d40360e290209e2f40343308873209218a478b50498cc225fa806d00d0cc235844bf500da01a411421f8661200619b4807903f0cd6171432284d90e0620b436a82b91032253a822c6610c52361418a892aa07f13bc4c950038a26267a66fcda309de37923b0ccdf09bd1aee21a83bb0bea1754316862b072e162a205c435077617d46da841f20060e5c71e40c18b8e17b435d854100ce0eb438285210eaa1ff43f387b30ec231e420580c11c5940e621f836309da11a281ac5d7048a18327fbc4ff07e5399635d85eb075a1fe43c288391cca0a7a7a3c3b109da10fc2e383630d7615047e687b918761f643eb8d7b0f561fe43e08c7907ca0f842f28469036e020c0698f469cc318c43148e6105260c2c07a8ff6a05f17ec815c3110dd540767c189aaa03340fc81750178cc223627fbcff708cd403e33386611381403633686611325402e2898d709e2f14cc674466b8cc219ac4da80450cda19ac4c74e6f9c2a0e7c78b4cd79cde0ea466b50078c021702673c20f19cd3ff61898d849ff70e9c3064ff785963e4480e4fdb852609427ebc7651d353f5632f86b083af075c1f24fd18cfa158a7a3cf470af93f363dc8ef51c7d3ede27f8c949f3b0f1429484e89f1b1a043594f8986de3c5a7bcc2192045158e2e885629c87) (ReplayFast.packedGroup 6 0xc4e1898f2c904b0ec412887031812264c63f89c109e2206e80584db133e143428b868719d225fa057ce6f1356236400782eb1b9e270405789b50c9e17142a0804f12560c0c0e283e712fe37f44a782b92066264c28290568f570bac4c9865104a21c0c2e584f30daa2a7c411863318920e5c62787ab103625fc64a8c091355206e027892b0d771aec46c47ab89e609443e1899f1a6e123c24a8c5f1eba2eea375c8d90ce70b9433985cb16d225ba339c2e51032270c027892b1cc634ac41e882f0ca60af436a82190ce62834439467389d619cc4bf905712de13c427989ab1326112464a83c5133e13a433c8d768ce717b4027892b038a0b942908e190c362da4732896e8c670d841b186331369176e68b816885af148428f897f192a267a128c5db138209444a782d70f0e013c49582ed120236cc46c45db84a2253c027892b0f0e0ae42ed86c91dee351415145db809e24ac0e288d88b7f171c327856789e21b52128c8d910761e1c027892b1032270c2f683050ace26ac67d804f1256087430f821f0dce240428885190526267c12888728acf013c495881913860c143c3856711563bc4480883f100227022b3c04f125620644e183050bda20ec10c85670c3e087c373890105260b7c1a9834b061e21cc290851f12fe416c4cf4567809e24ac40c89c3060a1e1c67d4413861e210216bc8ab11b21e1c027892b056e409a160c04f12560be4155ce1710e5063e10f8e63057a194c57440958a0a41ba027c04f012902b66028ab2809f02b416e89c105aa240432982b305ae22ac2e6818f13860b0406f8873082637a44b782ab01c6039c67a804f129e1af440d86c71f4a25fc60288d914063f3a209cc330d0e400a056c2d711560b040c789c3009e3f2c4e085cd1036253c0568a8d01be21cc07186bd11b23f3c4bf8ded1eea05b406283f196b62fb41abc11f17690b060c7831513850abe5aa811f175d02b616b88ab05820b144808f191381013e027896f05ae22ac0c789c31c4627042e6830d01be038c07382cf10e608bc00e83bd055e02b4026835701f6040428289930ca20fc44808dd5058e176c72a8371026a18a431783f712fe0d7c2098ecc87e30c34167822f077a007416b800f0446335412d85ad032a0dc41f883f70c0a0d3a1abc04d045e206c16b88ab18820b1c0ee8901181e33540ca85ad06e20fea157c22f05ae13ac81f8d0106de0abc24380b31caa3752157c00f0cd23752056c2cf1c462704186881b05ae22ac05682af058e24041118567161e03f41ab456784460b3c08083578526095a157cc41020a2c2a056c30d0c523612027c18f1386388c4e084d505ae0f3c27880e301ce33d4027805f055d013e0c789c3061a388c4e084f1059e038c0738cf510360b5c455804f18820b1c480800f19aa0d5c2da86370dd5013e16b88ab009e063c4e1830d09aa388c4e084f1059e08bc07180e719ea0ec41e7831d103603ec080850b08b2340405682c706ae003c48040ad97da2e4406781690e7a1c8405680a91c661114787435785ae22ac1638ef312010abe18682cf045e388c4e0881b05ae22ac5878b0b0a160b1c6808901055b003c779418f831e146456a418f8dc6206c16b88ab19ca27041ab818f09d6040465b88231c662404007822304ae3bdc149894e831f33941ab82d71156270407180e719ea037c2b382af055a19cc480818f0b7e0b14185894e831f003c328864f132626d4059825b031e00746808373090d16fe16b88ab1382173443986e309aa1b1c2df467385ae22ac4e085cd10e61b8c26a86c7058e194c2dfcde912de3e9446c897f0a76301441243578dc60b3c1ab456785ae22ac67289c10b9a039c071822f003a159c31882231202375416386531caa37a44b7456781c6039c117801d19ca0b5c45589c10b9a037c40d82b1037e16b42da85bf0ce61eac680866906e63bac2b347ab91b217b437186bd09aa264c81f8c6b156e14ec29c8ba907222b444b7467391b217b415885bf0b6a06fc07180e7045e007467282d7115627042e680df10e61b8c35e84d5103626d42a08dd51d5e264c81f87ab175231ac4bf867312dd37564da822f10360b5c455890103320b1c0c28c0c99cb0b5c45582dd19ca3cc44da8dd51a0a36644c98fcd12dd375679889b5030a3e52672c2dd10360b5c4558849108e13ac2848507196e25bc4c987a90b9e32d44da865506c63f3474b8f46996f1f4c41884db09b2166430e86e69037236440d894f05fa2b5606f88729037037c439881b13860c2446c481b85ea206c1678f00903716d473e42db876e339216bc2d7136a206c4e082db1969206e3648f91129e0b648288ef686bb17cc40d42d785b20b5c7c8894f1dee17841ae896f0b8e1b6c36f866509d632dc4c9817d1fe2025216bc2d7061a2b52619c50d0a2e3b344bf42d786ba25bc2e382d7138203ac2f08d050dbe26ac4c984eb209a32da16bc94f01be21cc16b890106ba25bc2e38657058603ac4d58de9079b143477d900286bb072c1ae8e2513850d761ae8d0313810d7655a86f5129d0d5e77b894e85af0b5c81489c285af0b5c2eb82d31cc203ac4d58e0705ea088c00781cb0d8e037c07380e3198e21cc67a851906ae25fc6c3818b1baa32921abc96f13560ec400783ff0bd60f341ab835d0c8619bc3738ccf106a264c67c80b31866))) (q (q (ReplayFast.packedGroup 6 0x10f4275806b10e60aac027892b0172270c0c88901043e32ca0c8c191129e0b840078061135602bc27d89930ca213fc4b784eb04a21f0c110829304ae0284234836106c626d40cfc589194506760c8894f00c226ac05784fb132613ac03588730556013c495810701f61d8c45582e3043215f448040b980c20672025c06100d621cc02589c30172267c28e897f033b1a2480e40b98a1a012c77d89c28097143403089ab015e13ec4c984eb00d621cc15586c5009e24ac371851f0a4206444cf897f129e113c1e2905b01d241d408280e519ea1d8c45586eb043242343bf890100960d4a057c06b10e601844d580b913860b5c05780b90322270c46c85ed00d621cc027892b038a0aac03089ab04a21cdc42488470dce187c33c8cfb133e1e1464a876512fe019c65d8e2d026e08340648085035e358a057c0b90322253c035887311b2013c49581c5055620e441a8d7b191e398c40082a3120222ac1598dcd0d9a02bc78382190bae0e4c4c940b991b201ac43982ab00c226ac128873705da25fc0338f8f133e147409b806113560bb44bf804f12562364128873700d621cc7c7899f0a3a32ec2f78067038a0aac05b819d0f0a1d9405c820c833b1a24027892b038a398c151890105721fac4a740b9833a17bc035887300ce013c49581c5055609443d988471c5a06bc04283cd13760dfc0cf840f07720ed405c43cd8bde01ac4398067009e24ac0e282ab00c226ac12887b30bee34bc2b9831106fa253c207840d1a520eb421588ab1c2a25ba1e3c6770dcd0c4e31b84e50dd10bb67ce863720390b8e0c886eb129d0aae0278c85125506a62fb81a90ae501ae03080e113550186035806113820bb44c982510e0630241e64209887e37fa035c061138201ac634899280d70aac4e182e30a2a25fc027892b129e0bec104899f00c2270435f843f00d60c4c17882ef11562404778821f0cb21e0c40785410a8626d474f89ba86270b8c15589c30a2a25fc28c88730a1a0c4a1c9c96f0c4e26d2189c209133e1a3c0618313071612f2189c061138218bc68e406b8556270c28a897f0a3221cc2868209133e19dc4dd83931d0a17e466b8451078e01ac21442e3809e24ac15589c3129e0bec17682e313250bb60308c6913810b8e03089c104a21c0c3dc896f0bbe348428489010dbe37c45ca89b484130aac4e180611382094438185110412140c45542098556270c288806113820944381820905c6253a104c04f12560aac4e182fb00c227042e986790d7e0b6c104859712010b8e171896f0f723e5c4c942e380c238244e042ab80c227042e982aa858307147168d8b19050aae03089c1058222ac189804f12561afc128870305da240410f82ab0b3a0ec41db896f12fe36a4171899311b2253c21f8db30f06203c3378ce90a1a140e2818fa085570b0445580611382094438182ab12fe182c4cf88070ce5182e03089c104a21c0c58185bf89d63e82155cd610556267c22182510e06400c26f42e380c227047398629205d0b0618980611382013c49581c30582253c1718901043e0aec2df860b0cc625fc30c87830549198e160894f00c2270412887030cc6267c693867390e6325c28b89930a06199436c466380c227041288703160613ac6ed4619809e24ac35f85fb1ac2267c221880f0cde40aa2dfc06113820ec41e6ce0912dd0b06027892b038601844e082b7079a164c1db897f0582385c43988d9190616fc1088785001e198c3ae89011b7a26d2305c0611382094438185410a8618844da89bb1be21a14275904e8b7f01844e082510e06358436c90030a050f3603089c104a21c0c8398873079a16fc26f87e9087e19944c945bf80c227041288703079a140a189c06113820b6e1048d2d120219644c9405980b20fea030c061129e0644673804f125601844a782f903220c4c4b782b90d7e094438183cd2076264c30584eb0d961b3c2df88ab038638443c282db12fe41643108fcf11b1182e15c8cbd197116fe027892b00c2253c0c8831312de1afc128870309d61b3c82b897f076e145c26f86210f7623620c8c6c91ded0186027892b00c2064448085bf10e6236418186728b7f01840c8890102d61bac17a908c80c322ac40c804f1256270c623806109e225bc365903f09d6270c2e6804f12560afc2df8ef1190224022dfc04f1256070c3c28d2b107a0b6c4bf83b70bd6186463342db8eba35ec2ea804f1256070c794860b136901864e1804f12560afc128870305b625fc2df8599076225bc6d8820f11b20c144008785197a1d942868e9b00c236d22dfc5cd057e070c26e84db0c2a18943728b4083af1884309861b0c4620ca0c8c1910f5625bc1d885cb09e20c4c4e182510e06013c49584dd0c42075a0c8c4d5009e24ac46c8dfd12de0ec41898191138626d468a882b0b7d1eae027892b05720afc15e894f115637f44804313809e24ac3d582b9057e253c18988aa8f5713c41d882510e061eac40d88728f5713c42e5804f1256209427882510e06194c328864f1202264c4da883f0f56267a41fc6c30d0e111c72748258daa208c65588250c4a110c4cf85310d0e1bb446c82f51bcd209627883b104a21c0c26b850d104a267c34383190dd9209612887030f572c0c70b897e83230f3c36481910a161eaa189c82510e613c41288703062625fc5818d27133d) (ReplayFast.packedGroup 6 0x169c1a1860c8493015c149890d1e9616e42a487e91ce214fa0fec6df00ae15f412481fd12ae0a4c34287ad155507f602b857d0b7207f431382930d0a2aac73887c283fb015c31385b90b4e0a4c10c86851e9607f2313c0570c4e0a542ce424980ae1ecc12486858b5e169c1a186088493015c3d982490c4f1a1431347b38f6603f43dd47c38f8635a23f4c5b90b4e08640fe47c3858e0afc47647bb8afa3d2c5328aab0dbe16e42d389f70402077444b88b7111639c46b347b38afa2aac36f80570b72169c149824b14ca3ce44fb820103ba225a3d6cf4b10fe24323b7c9e715220f6454c46df863a13142ce46278536015a262c58d0d0908166b689c480af131410286df0b7218fc2a485a70c5a191431382550ede25544ab88f1046a023c67a87ad14b2061444b805704011eb647885af0b6e169c73482c7122e331c44b476f8ede29041958a448edf0cc43b746738ede2912313c67305b2189a142c28513c5189e10286268ce7081436f863f0c5a3e7c17980ff04b113162a5854f0356191410286350c7e050c13c4205840a1314380453f8ce624d2262c6350c7e336c1a0827888170e9c30442058dbe15f420584c50f5a1eec2e686b90f660acc2d7853f0a92169c2a582cf06a20bd4187860d0c8a09c43e18931125222fc0c28dc1038217a45298a510fce1fbc3ce87fb040a1d7c41489f903c638cc03983d5086a24623e1c5491de21e146bd8dc113711eee3d6840b0f6613142be8549139637043f38cab059e24d46a18ef08f6718d431f833b19b609e23d6c40b05c22412262c40b098a0b94170888a8f570d8424244c588160b3c71386350c7e152c2a784c505ea3c0a262c40b05ca13123c0c5af0b4e1832262c6530d72102c159857d0b6e14fc2a485a70a9622c445988910b8a21f42f48e63038a1e140308d7b0ff213ac2ac866306c20f44453889b076e0fcc21a889e88171b7c2be86350c7a16e431f85490c5a095473883530c8a086466d827905ea102c45888b7111621f444885c5046a071415e870f00c22aac27583a3075211fa205c63f0c6a0d4c66d8279061e19142dc8e710c5a1b7c12a831d081608d43878fdf08b2122c26584c5058e0aec49a44c594b229fc54e81b50d361312205c62d0dbe18fc12a857d121a23b415f8aab14b2291453f8605036a2a64043840a8dbf18d42d785b70c7e15242d3854f0e0219140ca821919b609e436f80c3198e0c6a3b7c33714fd1c062d785a71ff61c023b1c58d0d5d1c1e2c68d7c8b2f0b7c1a9457d8c6a18b42ba85970d5e15f236fc54b0a9e06ac32286350c7e18b47a581ed04ae02e47ef46bb94a2155c535457d8a9215f44e485970aea1aea2bec5970aea152c2be89cd0d771cc4544457d8b2e1c1c35d85770b3a18d431f85490a96153c3168219032a336c36f827906160cec4998255057e36242be47318b5e169c1d286068e0f15d4380c5af0b4e18222cbc5750b5e169c2cb86088dd70b1c6c446df916a15dc459459785061aec2a4854b041e1b7c3758293043215f42cb89b90e0e15dc494870111651c1e45a89330e030b1c30f46eb8b3a1b7e2ba86858b5e169c34246bb8aea16bc2a485a70a96272c4e7857713a21a167a186068ce719cc45b82bb14b119ce4e58185116d199601181b51ac501662db85a700b1198e2a7854d1e5d191666d8eb0847b087c15e823c8c6704441f946278c6a18fc2a5854f035609e405c831a83db15242a781ed0329050e0a1816c8c3f087c32b81c3030a36fc3b7823c8c33025c52a460b8c8a012a2cecef712a5166e75d804a8b2f169c2dc85af1ce20d0c7fd86088afb242c4838577121115ce2d685b50c11140e0228c8a88a301144a2442987620edc49b4411808a012a207c6f513290b8e22382e287bf133435643cd98ea2dd42018c728773196c6ee43b58bea16ac208860687270e6c1d2841e871f160c81b42ed8b9a1ff2055c0ab00160622171c65f19410b6e37c804a85af0c1c7e98e9085570f7c1ea87f8854f1a0c40942518f0204ca120cc49172e117c62c41d79b661c1c7e3419da02632fa0c8c2f90a2e1edc1db81c520b2137c19690650fb1030633c8ca8817309e40a6827c815f112427d8f9c80d714442218ca91a720a9c41a859b0dcd018610f86531681013e33c851f0dcd012e03089ab009e24ac03588730556012c4e085011f4237c445589b50b9202bc05c896f0182087c32b8ef1030a1e143c18d7b0eda39142ae824113260d8405086651b29030603089ab00962704280890105de3e5205cc04b138201844d585011f4222ac6f889b50b9201ac43982ab009e24ac2ef8d991a420efc16d89011de206143c281031af63bb2057c2b305763e52025c0b9133e012c6b0819c809702e44cf804b00c226ac05784fb132613fc035887312fe06444e1896f0b9623642f5896f075a0aac027892b0d7e071406089b5071e26ec2a18c87102d064603089ab0172419c4cf40b980c226ac05784ff12de13ec4c984eb00d621cc155804f125602e44bf819103ae0af4128890083af172c328804f12561b540eb86bb104509462e582510f5a013c49582bf057222ac4a786331f3610ac701419192fe0eb421e85cb0ca2013c49586bf04a21f0c4e18c2b0bd620e441a87010daa0acc15e82bf120222ac11085d71dfe1cc44da40b980c226ac05784fb1326)) (q (ReplayFast.packedGroup 6 0x2f47ef8a35001611fc5608ac300d2169c2a5808910d221b443584ed092a218c20c8aba817b000c51180910ff902260018a23023e1fa45034081811e33d203dc5a71e6901a60018a2300d203f44f440698006288c3f48a070b6e18f400584e915862b142d3862d009a0fec07f80f515221b845248d53024e01a4059871d143a422c5b5403189860114263400b800604045114003800600c454280a1037206d4539881714b9000e018864500062af40188a8501a2008403d87250102186450380270e121c543a3808914ba08e4053808b0016061c79b89e91efa07740fe8281152102260018abd010200840188a8501a2186450380270e121c5403d8725014218fc2a7854d0c5a02241188257014e022c00e803d13d20cfc7be40898062028440b8a73004e2a1406880210a92153c129819914d60754109408180fa020c0438a0713d2292401d8edc80f7000c3a4807b0112336c535407b80622a1406880210c6a18b468c802d15760e6c1ce8ac115921acc34e804a800700c45428003149201ec11b80f9152101ee0018a49006202842db863d0c7e169c2a7854d0c5a01ec4f480bd14ba09640408a91143a077407d8f2f1586121c1fd8887110a13b444140bd8006292403d8031014216e42a485a70a9e205c05e819901f207fa05ec0310c7e028431682570103000c0ec407b817a000e0188a8501a20284001808500fe01e453989e9140e205c0818fa90c3208d45628a35108e048c6f7400380622a1419b8031150a03440b48031150a034405080210e7a1cfc390807b14ba205c53981b91e9608c405380030e1901ee39f87d1008703440da8239051500c6087804314e601ec52480cf006204ec39f8081074e2b2209dc31d1ae500c60218a7300f6292404280cf021e10ac0188715014200842dc85490b4e0ce40d084eb020a041c09d89e903fe05fc44a805500a23b0432b83b30b8e1fb20d0c63d0b4e153c2a6862d1586121c36c894512a23cbc2778948827729cc0dd8085104a041408389e9152205fc19682168103010c53981bb00f6292404280cf104a0084386407b808629cc08780310e2a02842db863d0b4e18b407c80f701f62a444f483fb1586121c37081db0102014401b8a071f5213a46a9404380621c842a4854f008627a401e888102062974548823b01ee1b92021c57f00621c540218a07006e01440ea853f14ba07740d08a90808701ec0188721008604ec372ca49019e029c0458cf48aff01fc03b8a49140e04ee1a3813b02d901ee1188f4b14ba08ec548807b00fe076607c8a4880f7043c01887150c6a16bc0ec8051006e281c7d48ac50dd2015c372807a83b308c47a58a5d04762a441a1810f0c0a061456481b7104a008414d869101f22924067857e83430d0c10d410f821e1e020bfc5490a9e07540ec819514b9043e018874719b629ac0448715021e281c0bf89e9006e1bc4524805103aa14fc0d08a5c8de3043c503817f13d200dc018874719b629ac044802b0e2a0084067880114ba06b4386873f02c20494556884104ca28d20bfc17f06863b2a0bfc54f0a92220452e8cdb14d600c43a38a911d32075401e817e834b0d1c10d417f8b6e169c0b8c17f00bd043e018874719b629ac0448721034a29740878a49019e05c401d8cf5011607cc54886338476029a0f9c5b70b4e07cc08c83f31d5105c666d8a6b00621d1c04481a514ba043c524871513d205c4548834304360754726833f83fa0a060838ac2834b00c42a4854f1e960654440823103aa27a476080c70c3228d2087c0310e8e336c5358a5d021e27a40d0c0f9152205c60ee8e98821f043c31981711521022655e85490a9e022403e8083010e29cc50389e91492043c4408633152229740b8c1d51d3100c666d8030817b03dc524407b82a22ab2018ca6b0c6a16bc05e8265155a1bc41328aad0e9e00c406780d314922b041cd81451eb62aec008807b07522b2203dc1a500da281a018c265155a1d3c01085490a9e00c419f8ac9107e06840b88a5d0c32281c03d8077050106860d081a3140e15ac0ab807308362aea19fc265155a00ac3a7833f14ba05c40d08a0702ae01b401d89e910361c2219fc5490a9e0e9c55e870901060224140c9e9110229ca018c031035a06bc0d98a5d14e62b240f686050f6902f6535802b0e56008431a863f146a0a0406380bd108229cc0d7811d067e29240428708867f0cfc0b6484789261264560839b1575210619e884102a2281a420c11d023e05b4524483f805606cc3844825805600a4535826914691ed654887b50e7a3b545248abd073a2aec66d843107fe100c5038f5100e5206e04183a71579205e31f862d03da095c7a546338b6e169c3198ea8900314fc0ea805080d300dc7b28069157a101c1cc8aba8ffb037467a46f1958a1bc437280568fd701e404289fc8fd3153c2a680430f77024400e47b383862d023d6ccab19c11b7e55d855714bd1a167a48a148c4f1d7c0f1449d9b821274778405780ae183631685a70db2041c36d457d8b4e16bc303453f8a92153c0ca424994c227741ec8a5c83fb27a41ed8abc80af1b7c4a9805703fa18d42d785b90c7e169c14983a707463d2c1ce83a91e9e14fc3f48e7104921f0c52c8a99153a2a54016860d19b60d1c19e8a69050229140d68e0f07fe100c2008a01154a055c039453f8b5e) (ReplayFast.packedGroup 6 0x22b43aac5cf10361d544de89b70b02328a205c5d70432102a412cfe3115a173c40d89bd1d2a26dc7a087558a821d5240dc5430bca1d563aa81c111b5202628889ac900326b46b289708ffb133402547fb9eee0f6476944d98a3213623f7c5490cba190a3f6c6b31bf630ea3f5c22104a905160a28fde8fd30c1474746258cb6160c6a38f1a89371894150437d8cfe0dac2c1837d0d5a12fc24d47c7852e05ac187834c878f17941e34359872e0d641d084b28f6f14343448d108f6b02cc36f47b38d7a33ba3d7c59309ad1eb62c38e348a3717941bf851b0f8d07ce32981f28e4b14a467840058e4a00123ccc6390d611e5e3278d128e170eec38542098d7a08220f1c6b903c5109e10f842680c30af403042ed8d720bb2035c67900d50b0618182c08f030c0c3db41358ca204d23afc6bd20191d263288cde8b7b16f437440bf838602fa30fc2bb0c3d08f6329823c80d3173403441438682050a085c6e302151cbe2f58e188e57195481c421585760852394c5c71ffd001606380048e3f003c705471d801e3c1238bc00f1dd10956007825484b7003c12d4257801e095a386c62b0c5a18bc314847b048d1c2e2fa8ad084170c0c10543278c9a0c9a0b2c6bd02c9109633b84248de3194481946e98b5a3faa333c6bd0ccd1b9635c8d228d27195c6c944878612305210ac6570429029e35e902080a717443494009804a3232002c08d014d00061ec80050e2e014c0008009090d157e007855e85a70b4c00780b301ce32940c58d0080b70de42268d01077a016c1fd44518dee114236fc447099a166a36cc5a50b56108a36bc5d507e51aee092812116611ace3dc8ef518f1192e4cd8435077617d4001839d06c2108c5108e3c8c8b36c421a85d50bea0eec1f98361000633cc10d4259801e0962319c34702d9189e6a5803082c3035c0b0461984421a3c73a45df803e020c385459d804a021c06a87088adb1a3c25984b9018614ea204c56d0f5e10222cdc65f09050f7e340865f07bd15fe2cd859c8aef17840fd856b83fe05d40cb44c38ba2161c7d644bd8ca213bc6f28fe8878310e41e04487804a0f646f944278ca60af45ea44159de206143d643d59b3e160c3418da504c61aba1e9c21f0b8a3e9c72c43d18cae392a1d9c65b0db50e06172877e83c70b1c2e58541030a078c64483b31c6620ac3ae83810ff10ece1e883dd0c4e168a0f1c2c70b961f9c3f7879d0ff61d7c41481e307aa38ca1c0c3d303c50dae2f8838e86ab0b3c738433f860a398a196c4ef0ca2172c6f287b885031e143ae8dbe842f177c6bf42138cfe160c35641fd85f63bc20f9c5110c21076e0148dde83b3070c15b829e83773cf464441a18a82353a0c3c5cb1bd105c679984d882bb03545c740db8b9a1eca05fcdc10576192a045c68f001e08847104081a06240cc4118e5280b33df42018d4880771c3c237847b0c8500be03f807902ba00bc4f689d50c0a336c4fb89df073227ac2b5803b13b2000c1cc89eb06aa1fa47d489d713e6048c24c8427101100ee03f802f00f218644ea402f82ba021c001836100b2061c0f9803b19b62a64537802f0a9e15244408a6100060d842db85a71e72289c74c81d502e100be04380590006153c0ae8549110229840c3803b19ea022c1b081f3005e1d143a48725010202fc51b4081953202043198a26817f00bc76c40598a9e152c0d5807900b20e9450783991412000c0ae86051422153c2a4888113f2155c31a854b0c5a27ec2b580bf0d5a271a05fc6050d2e284202cc3990b4e0574081862d020a1b8400183611e7218f424385b71f5213a4005803b19ea022c66d86050a9e15244408079005e18d42a584bd017e0ffc06d80590342284c5158a17143228942ab856b0932269202cca3915ba048c02c41a1805e000c2a4846101521c7c392879f0f3206844c6899909e20daa0d0c00306c21b7c7b086ba81b728ec53281bb145a2aac5668123093208ec6f740bf807633d406d806e80b302dc017800307fe105c20a8059159602fc1aa872f0f2e0e020aec085034205740828a7882bb02140d0800302ba118479c8a1a82bb06843f584eb007633d400183610c7a18b40ae80b1090d057604281a10fd6021c53b81d903fa05740ed41fd823a048c759841714f5076e0ec803b19ea022c0ed8a7b082e01c20edc1630e761ca45458499073229d20aec7eb03420574434803b01b633d20ecc00b145d06ee5088fa915c10686042807f13c10666016802b14d902260448aca830f021c505417f932215dc4c7413b808a23da001c003021f0e7c1d1857c82170ffc84440f981b61ff2044cad3092a28e2034c2bf0da9016656e8acb093228e2005c0971e6d000e0018a230202000c511800b011e022431e862d158611fc3318058801701a404486350b6e18f42d3862d0972002c3318ac308fe03e43708cc91aa501662d38cf5016a016436b8d52811302242d3800b0c5a03e43708663158616dc6a983a507e503e600180ff144502f675389bc8113132c034c0031446002c5618cdb14d601a41cd8abb07522b242b58663017a02c404440698cc601a205ec5b70b4e18b41d283f30db2354a044c00b19ea016456185a70a9618b436c89a912da13c44de40698006288c0058ac30b6e18f42d3862d08fe01a4524810902160fec3708d5280d318b431e80031446))))) (q (q (q (ReplayFast.packedGroup 6 0x33fa2c5c5f5086a162a513c00306c2017449f4a258df221d2365c6cb123101264728015012e0122281c503132d288e5118121023e2d92511cbbf024a2cba4ddc3a1137528762088994943714947e24a198dea24b250bcc91078d285674088dc9427179433b8cce94231bd44a44a0f8dea21d2506c3071229020632884ef05f2020220fc5f52002107a505c2f71bcd28263cb85c50ebe20aa503c75f11b9280e0838eb6940317143a449fd99221fa24fdc5c5115110562e48414884b173c1d8843f084927e62f585cf03863bc47328d2b0c3637224fbc4f312e527ce0838c9493bb3fcc4ee8bc7023e2dd24f6c04b008a257a4f5cccd05d6094a4f4c98110ea271424388da93cf198c6a94001810600024f0cbb31fe90576067815c93bf1af464f458f8ba6163a3c0c5170f0122c606788b08cdb17d433643d3857a0f4a204c5e708110166041805893bb048c0938b2e875f0ebc60349d990ea21b4277886893af25cc279899693ab012c228860a8eef35544a8433391a2235427788da83730ccc0dc877693a32bbc7be8b2290ff21fc45749cf8cd23b824e4c9c918ea2c641ec8c6e939b267475189b892cf25cc4b3851112c5272e58083db07ba30b24e4c9c916220f5c58949c987b60f74636497f81be03ac29c46cb924a13c44964407880e31c2150c6cb0da60a842ac432f865e25fa0fac1f5168d0a863f38cab0541271e21f817093870ec425e497f92fe2f6a203c40716dd27066c58e9a93770e941fa49b591b6235427888cc935713947f249a990d221d42798862934b0b9408d499f92a224f44a48749128926662f181fe9327196c73c498d91260b1c477497f86620cac5ec46dd8cb61b72105c443041525be0908125165525b65d2812b168522fe2248f9c83eb22fc0fa8b3292ab0534244411182220ff24a7c4e10a1525062d385b707e524fe2d385b707f5032e1de8625019524de49c895109e625122dcc18b003907d60918b7683cf07d40f342018b4e16e410049339bc23b14129827c83ef07a40fb85c0920f241c03f8b14915716ac71440199156006240ac1c31e990f0e40a908b12a107e61e1842283d707e40f549318cae15645b987e6919300840678d1a81970074680835e804f00b40158027169d00664648b7901962e0a00ac015003124ae431886d09e221d2485c44d08922162484cf271ba6094a478c02911e1241e0438f7a9203021c6b148ab819e22aa461c8c312a10126024801c91e300ac0138b2691b323645f581b7179523660da81bd17a5234e5ab8121165120c641884b882bb03640ae48c981a2033c0638b9c918f231c464808300fa2b92464caf900ee2cfa463c07f010e01e457348418d062102455c0d501922dea453c8ab114e2c6a461c93909e22522197c32f17b522ce06788b291830a542bf48bf824e047c5e44227844e00740b9825a916f049c08f8b80916b047c57948b381a6031c5d148b18192035c5bf48ab823e04945be48a782422c7a44dc6910afd225e2ea8e6a8cab195448248958d861b1429c48918056009c59a488b97d206c45eb466581aa1992418c14f09651e363c682c88ff710444c5851910d11a4e114904689fb087c15d80bf09fa1a4a006c3b111cd001e609845f000e00343fd462586de00722ccc7d31956386c641440d801e152c3468ec684cf0dfc77e82670819163e33f8624885314642778651111610a43ec87030eca20b441d86d5078e16542e1858f129a1b24371857f1b3a2312214c519111610fc27786f30ca2357426b85a10b26166436a882b10461d9441883c7009e22542148941127e17546ce8890912b1b244a3894d0dc632642bf4891919223044618c99118d222e18488c4910f13bc81d8cd91bc516ee0ba819281b3034c06b80d9170516c62d885bb084502ae0688239015513a622483c509f613a2442c0170022074a43fc87f1149220e469851111a917662ec88771346144c4d7410b8dc60ffc085853b18c922066ec850d0fd9105610f82bb08290f7e2ba83de82ab055429c487f8a22228a32ac8fd0a2223ea2edc6550cb2241a2ecc5db0bb221b22edc519201106ee15d81ba852306f406a85db052107760ee8557115121f63408f0a8c3f26e430f88ae90e70094011801f15fd06ee10f849d1de215d43c287830d6a35ec3b68283037521266ad8d58908f2f845e682391709192e3258b709083003c14a86ae907f071418282a2853f087c15a829e821f190c087847e88170c546d2425984420a5412c42d185a23c4c205482583960b4434f8219020a329a205c8250816388c2838996904b1164711860a90371af47f6440b9c460b447af860a85a7141c20589c509d6141c238846d08160b4c40d892f057220944118cab1a62241474182da9037102c27d89af10360b4c205843b0a0a13ac4b9892f12a6172c1d88c81120a194c15e8f0f0da9206e205850713890b4e40d840b08e2141428384fb09d627144b989af1c0a0d5406f895310ee402c381882d104a0b0c162890505a622ba412c9c50f2e26e43f88ef69037102c22389a28817102c025846d100318dc317858d0d591d5610f81a0881713ec28389b108e2111c320843b0c5e141427586710de626844048ebb135a25c440083b10e0620ec20589810bd632bc17a8755115a397c49687e911b5102e1d88ebb0c5e17d44128f410816) (q (ReplayFast.packedGroup 6 0xb5e43a89a1125a240c4e288db0cf20b5a037c05706520724797806f0ad51ade3418f86888303f435b84410a7214d40a989fb06da354a4fdc9fb090228e61ba8dc6945f240c379890493f727ec02b4a27935a01ac4d04a1d9206286647e84f111e527ee2fa8fe288831adc220866a921727ec48582c71ad527ee48188e9057e2222485c8ad057624b23e7c7cf08b611745c9466b81c214f427386c500ae19ac2fa890b13f528562088a1d12420afc45049fb93ae27de02585038822140a4ebc29706a5267e42e8875057a216a220c0fd01c2120429e84e70d8a1adc2fa89d70882267c1f649d78652267e1cb85bc8d6f1adc21b8534926f265449082bd11ed242e0fb8dc4829b053404b830b10b123e65a68bad023e2f421b6c3bb0bea0db444b4833823a3f7c4ee482180fe01e45754755823602443aa477f860a33ea312c5e31156341c1fd81cd039218922b5c2190bae15ac3bf48039006242c241481f8bae39fc240880381fa02440ff81cd01e51f6e1cf83fa8b3711242cd47d5801e3b1a3aac11b0ed207ea396c6510c9e194c47c46f7852e1ad216bc21f05ad19ae7d285d5199216f22e0c5cd13f500fe2e0803f0cd5181630283528d6f038421b853c8883046c2408ea906db0e5c211406f8cd20dcc6fc405786da01bc316863d0c7e18ec31a810f0b4e1b842208f9f00de18b431e863f0c7618d408785a70dc2015c0018a41153a2a8422d840e890f289c6a9444180060d842a4894912a2355c4a2837d09de225c29a8adc86fb252c4a2836312710db6331806f80de3d7c1b686dd00961bdc305436d928a1b7420843578d7e1d5218fc0b31b8d0bee11082951ca21a0c35b4165816a371a037c16501d601ba131c65f1bf101be3ed837d143201bc1be826306364214620426380de0df418d831e80df1f6c1be8a1906fa01bc112ca0f10ed01be17d826306fa059403786f5115e0be470887850eca089450a8982844b1b14274899716e227da037c37d04c601bc4d089c5115a147c11242fb86fa2864131806f06fa0bec446837d05f201bc18d8bed1bda3d741ab8b5a85f71434456822583860892131c06f06fa05941318fd900260724194831b00ea0bec497891d10ba121c45d42fb86da21dc17d8f3f18850db617c882084c701bc1be81650d8a143429e83c5145606fc0e4822520ae3cbc16d82630dea275a131c65f06da37e2112c9a1125a271443a88db0cf227f4830406f82ca03841be8ea5146e0594517844100de3f640d0818b03921f94396406f9d4a3f640098225031605ec0e48255065201bc13189e8888314f428686c509ca003c82b81a10e5a110450e472d8572248427989188883268449689c511b619e416b821d0d06190a1bec16506fa1104070895312262184183831b188111064a88913146e0afc44981a1128a28ec208437d82ca1f541be80e112a6251c4898861060e147c18d8c4286fb0594286837d0e5a224c48989530afe0c1c2208ef10d9911064a386791a5620f474888c486fb05943ea895312261f6c430831b0a7a0df418383ff17da30fc61e80d7010e11040b447f98de6012a1bec1650faa254c48986c510c20c6c29e830706fa105c2bf8bed16b624dc08f84e50b363f7c5da47db81c205923eac951122628dc15f8893034239bc49b47c59772047c5ae431f86620c7c5fb46d3839200721bec4351f4a217c2da81e91fc10ca63628d0e82cb0ca40b2837d12fe317c322c0df0bb10df6194816506fa19142bf86d3066225fc60346d392a2224c16386cd9d0623ba322cd5710fe0b146a8437d86fa0ca40b289b10afe16e4424853515b6301c19889471292254c4a88939127a35c422186790d9a1f5c657880f05ea087470645b98bae36b21bec32902ca26c432288490a6a301c56d8c5f066224f44a3894912a6254458183b70bd619e422186d10d9a1f643eb8caf0ff2203c17a81bf1c550ca6194837d040a1bd4461437d86521b4c0b2837d0d9e19142dc845909de28e44cf45b982ca0df436986450a6a316c5f9857f0d220f3c40f843918ad0df63228848865316e46a981650da626844d6857f0cbe25c41d8897f0afe2714288844312a22fcc194837c8b7327144d089ad0a2219e422189510da60594322853513022fcc1db83290b711b4e36989a1135a25444e2844310121f546a98971076215fc18f865f06fb137c33c87d70e061f1441d837d078e26f23eac9a1138a19e440489ad088625440b2831f0c8a26043d7c3b70b731f5463344978d06370a0d0ce1d01661904226844b0236096c01e85b882cb0594741857e82cb29040d08a9f02ca28645208a9f02ca31645f883370652308c62082651776125c4d089ad0fb6271224bc6f51472268c4828443092e087c329883282cb26c44a389491226254c4a888ef1aae19e4221821f0ca6200c0b287030f5e1b520d0ca410afe06845248a19943224ba524ca491342240c4d689c5043e0bec0354a498dea28e44d18905040a13bc22189971dde34ec84181bb115e415c4c188dd076e071442488e6834326c44a389491226254c4a888ef118613bc2218679043e25147778d3b03421e0c19f88c4948315fc51dce83146d28e637a89ae8ef71dec4974a37946e28d448982bd11dd28de4968903056a254251ac2b9058623a2517c86110ba0ae443a4a2d968a04ac5d34a2b8bae) (ReplayFast.packedGroup 6 0x18dc357426391ba254c17b892e842b0ed46e54197916222cc5c341758c5a18f43d5800282cf2f9c5c48239179d027e04f89aa821f18b431f863d021d05360ba8194821737b405d40f98d061f5205ec22104ad01be45b8b2280af01bc02b8f9f01f218fc316863d0c7618d408785a70dc2000c2ec8539154a2b7456b84870eaa1a9422d82bf132901be33180578d3e02f402b80eb0c89015e05e805701d601bc18e80df0216317c6038c7701ae065c10a83cf029a03f47ef8b19178e01fc0b4873d0e2a3df402a8b7503aa059c090815118d5053662f80df023601740b38a210299065e06f81971fbe02cc35b89f6832f088c60380df0236326c0cb89f6842b037c10a80fd18be05940b38ded106505364ee814d075d08567c88dc6832f2e6c63b80d7063a11645108b7500f205a439e872109123b245e3410b80ae042c0cb80b304c5078e57d88b515d9065e02b806f017a03ac06f810b01fa3f7c0cb81e3042a3b5c738421580de02f407580df02163f7c0cb843903c708144958a1d03c608541638bf3177a27840908151188508564d08971135a19e422183b109be1c0c41d8e911369078e45688a509e222620d0cb671782047c5fc4197821603f405e805702cb072c7bc410b817a037c02b806f063a046c0b2810b18b62fcc5cc845d1f22065c62b84391b89065e06b808702d21cf43908ec909122ef20b2c11b017a015c07582231936012c0b28503042a0c7a0b2c05d0342354a085c11b017a037c075816502161a940f18995138a268433c89ad02ce0ccc748883519f2325c0cb898083c70b1c47e84ef11ed065e0378a211b6a354a085c0bd02ca046c07380e300ae01bc240810b06de00740e78e7082cf21d442a82c710b5042e06f8a2101ce12047bf80eb040a24ac50e89b506120e5c18580bb021627a4163889c82cb046c05e805701d601746a98481073e0864079c3a30c1d02f60b280bd03c603cc02b821502cd03ce0b281e3017a03cc02b831f02cf065c0b3841083c702f402b81e3042a098e0b389f6842b02cc1ba848083c702f4079816500de015c18f8d5318be28540b3c29902ab163435a40bd82ca01bc0f180bd1092225c1cb866c817b03cc485816500de015c18e8c5f17e602f408e81630e8620140b389f70d221bec0aa833282cf015c18e80f3121601bc5f980bd023a058c39f8d4d0e7a1f7c62d80d718be078c1e781651362116427b84f502ce13244858aa30c8e1bcc4d1892f130624142218675076e087c407842c82cf0ffc21a816718ad02f6079890b00de317c0b28057002a085413186a513ee27643aa81c3052202f41ca8c511e760c1c50b8d9085230a5c7c94263921630141318b6110ee260c03388dc84c7098c16b421581e6242c0378aa716e2078e079890b02ca01bc02b82150ef6195443f821f03860a94695882f03c638cc6a841e381e6059402b806f042a21fc4b38205110621242fa877b038619541a485ed03c61bcc4e6804b0ba2161c6d542159216317c10286cb143a087c10a8c5f0d96354c4958307144e098e3798e490095065e4c389970a22262a079c0f300ae0c3c83c40f382ca01bc02b801511ca065c0d080f300ba178c08d83c10f7503ce11885d9063a354c45e8c0713ee1a4414c8717187203cc42c8f53007a0f14410886d10c621a443782910d65065e0b285d900de065c27c8d5318be31dc4cf893704c60f1442c8b9b012e117c5e38c6f092a0e5c639419782ca065c02b44f991ca01742f1811b01220ef43ed8fe6878b02447a98832832f239410c85d7100619a440f819704890596070816484831f3c12042639342248c15e88fa82cb098c0b28e8313ed059602b806f04c60f144fb80e502ca200478e43c593ee08644eb426380de015c3358ee504c619a41bb8df884c7375c1e2851d09f2098c3b8804a8a3b3cfc4d188770a3a260a131c5b30b56098c1cf8f448ee3242c3e3892f138a22bc48289b90c06070c10f81850ee11f1e37982d68cd7375c2d985ab043222ac07e8e7f090101be34f806e885b1f5c26f40a3944625b482f406f814614e402b842d0a6a01bc18780df07fe047418e834d052610dc4858c5917e2059c62a442d80ae028c2208538831f237437988da8147038429e842d0146217c21a866a814710b4070853d09ca028c07586c500de063c4858bf118b20ffc02b831d086e31546e38ded02ce3f7c5af442d81c214f41ff80a300ae03ac037831d1dca242c62c8bf101ae1f1c1e7843518aa021c6bc842c8f8f028c02b80eb1dca0384037850d1c92012c48582d7145e191c379892f12e622bc43b88dd043e172c0e183031681028e02b80e1014614f2301c5c520a51106187908c86a70a4c30187ea80df1104037853506a6217c6a94755924a24b4277892086a725fc220806f00ae046c05985350a72217c10ac205136a05561a486f30f8e012a037c6c509ca01bc0aa818f8faa1a0c4fb415580de1104194406f80de11044bf8ee50236038429e84e7014214342fa82d71bda10dc211839704c637e40258669145e1bcc42188af042a26e2037c44100de068402b82190eaa0d4a037c441023602444bf805700de05540c780b4869324b448189c5043e0c14513418f843207ec312834902fa08143658a1d136a0a0c10f8305031e289a037c44100de0ca6761811a80df1104070806f0a79))) (q (q (ReplayFast.packedGroup 6 0x284a2ccc4430b3117e614982768bbb03947c485dc8533003c34082990ec517760e686d2863f0ea418f45b782a20d32017cb61161a315c6258037005d16be7da8eac8b4318c413c45898ba2162430344999cd2245c16188ec8927194410f82bd0daa12f441185a11cf5124624984990921102633d84088b2f08642cb45a7867a0d0c158400380061dea008c0030021162e00185fc8afb000c3b8454f800617e2136c00304d903e600180f88a9b000c2c541f7800607da2a5c0031455152600187d4807f000c01f4049800601220f3c00303cd09ce00182728a7f000c30c43ed80060fb20f8c00303e113160018ebe8077000c01d408b8006022a153c003054d0b8e00182e28127000c04944b980063be224fc0031c85121e0018cf288e7000c6614433800611ca214c0031f491066001871e813b000c04e437d800631f2123c003048d0ab600182ac86cb000c73b409b8006026a1adc0030d41011e0018046859b000c40942af80063302142c003093d099e0018cca84ab000c32142498aea0a0c7c642358dea10a2113c5d51e3508562d084bc840316b42da860683db000c6fa827283d704945d840ef845e03ba0f2c2af06ca31720dcc301141905ee113817a80df01bc58e4199852602f20cac6310f3105fe10a80ba82eb0d6c6644165859a05920a6c1e50299043e2f382668157133c2ee40898d0624ca03dc0d70c4d002e04281b8801306d40554003811205d403d800b02ea198c31d810f0012000c1b088051aa5002e005808987521cc2005c00902ea000c1b0880502ea18ec08784c50a92152c005817502fe27c4262800302ea18ec087808913d905fe07b800881130f641d38ace805f0f64041871b1eed002600483a510060022005c17f15bd00260ba84c50a9618ec087854902fe002c31d8175021e000c01285490b4e152c56f8a4f15b200bc22d80d7131e2114331898b0c1a26546a9848709e21a940448f7b04ba0024289848b159a106457040898a92153c0c0819514c9002e0ba800306c2002c21c894080170e9c31d8175021e002c30689e68017131431d8175021e27b4567839d02ea000c31d810f098a012c02283d913e218d431e8089130e002c25c408982ea000c1ec89f1001602220bac1010b4e18b408386db03320e940ba84390a99066607d85a70c5a07b436d870103da3e7c12482010afa0c742d7863f07523f8c66d839d046a14fc0cc811504aa242c0f54201849207b47cf87010afa131431f83a9082208d408a82011e96390437d42018c7e09541008a370ce61baa11ac4c50c7e205c12b823502ea04ea124c70103da3e7c2be86350b5e0ea41ce819904920c747f1833d19b6361429f8285022a07ac233890a83d7291401781ea850b13140ba89f684931314208800306c218f414d8e310df507b6262800306c216dc2d381190cc207b428382e905de0a6c262800306c2152402587eb13da0a141be41ed8e0210cc08b81ed023215f426283a902ea104412486fa88671c041a1843305d6086a219c4c5053507ae00183610ede1f6c0f54249863a1f3c001839d19b606641248a4b13b61a143ef80008493000c1b0802f03d6092433289e283d71ef43ef81690e821e8c21981ea8f7b000c01280351ac61ef42198a4a81b70afc06d480581ee24fa401c3a90af91fae001854911ee365c47946eb8a9223bc4a8894b0dd6224a2a6c54f0a9a1faa400c3a51e89066666d81988fd73cbc28543178a6e0c5c29a47df947a06b451f47db948a035c54e47cf94522932342c00306c21a120f5ca6f035a298201fc1eb007d05fe025804502fd09de25282770d1a06aa1a9c29306a61fac7c582770d1a38ea3e3c01f15e91eee14987ea88470e6c1d284228bfb17f48034771912a1dc23d5c5b50b5a1624303839f1945120e68084828eff0b7c2bf477b8d8a33123b8c5391a1a14f23aac2771e4a06aa008c013002207346c3474390c2289402546fb80963ee44ca40618b9601821b2c2af0d36309a157c6990d2e3082150c2af17bd07fe2e282a083f714dc7d1853a813307ec1b281fe802f031400b80991e0503be077801c898f34fc263418f831e012a2bbccb50aed1b8626786b08d671d7c3c2469f8d023e6425c461d8b5a3632203c69915f9101622384b8819b22c406644018c5218bc25b4197880e10042028b6c82bb030c1878158819b22cc0cb80cd16f103660ae80d917ca034406a8b8686e30dc41fe44fd80960114468413b8276012a248cc5b092a2ef2246c48d0921127627e849c8933123c24c8bb88843150c2f487b2842307041db86bd042218743108c8718cd08461db86bd1a8232bc3ec861b0841077e10881c103bd19ae2e684208bf3197c6808e7689fb0bd427e45858b0e21021c7c67908590e362fc838d071d0dbe2c2836e8cab1afc10f86591d410ebe18283ae892731446268493176d016e2f1805a8c93150450446458822251224dc49b202916ae2e48185133636c42ba820f1b1e3702281c653030d13e62e3893088130dfc204406b843e01aa087c635021d1036362844908190dbe1c6864884c70dbc13143f385ae0fca27ac79713710dbe1b79085212910b618289fd10150ebe1d78c2a878b1fa4648877e878317141dac2f7084d0ebe648883e872b0cd45ee436f922635d44a943498bea0c7e1c982d78b5616cc30342918c5e) (ReplayFast.packedGroup 6 0xb2c4ec42ed8bde219a174c11f025a2f5a173c0b309a50b7648589e08417144c10542cb89d63e3a157c04b0503011402642178d7219aa108c00f0d260b2c738420d85ee270450541fd809a011415740ab809a076c022804b0cb63cac33e885d10c207f417782f110b621541088415041a21bc2868df1015633c4280886b10ce143c436421185ee215a106c1c3008a012c10b88631e56218432d829f082a1e1c43787031be21ee4280886c83fb0114025821710c6196c33e86dd076632d428085a510de220443641db808a012c32d867d01be0b740758217076632d443688630b4a2204437404d814e265c0268921062a029c4cb804d124220dc0b8c0a7132e0134490840b0df6013449080a7132e0b3c7e140a7814e21a402680df1241029e0b88945081e013449080eb13161464053883519f2076c45081fd12be0ec42df84da83fb0134681892083b7029c41c875d009a2484075898b02e2251446885ed0b2207040ed898f0a821ecc7e3895f1a4223da053c04d124203ac4c58519014d076e026820d124105c64688309023a17b4026892102e203ac795804b0ff619c4373883903b622840fe8dd1131d07f646881c1009a2484075898b0b2215043d98e0912bd076e0b8804d104a24820b8c995009a24840b884eb03b603ac28541db809a24844688309023a17b437186c70b222ad407585d51142262c28c86f30422012c4bb83bb086a266c325854d1e3615d429c84af094612c42558cb1132105c64ca817111ee1bcc09b804a82e3013449080eb131614644ca88d1061204742f686e302e2354c55a88a113ee076c02783c7130e264414b84cf1f25076e46881c10baa013449086c70b2220e441a87651b3a26442a189df05da25dc1d58897072e15320b8c51911a20c240268921196e208c7198f911141043e21a85d5077e15341cb8704814f23441848e91078e19c44c8858f00950136053810f0d92013447b860d0df5043e0878819132d043e0538d6f009a23dc0878137801e1c1a087c6e3014e1b244fb40a7932a013423288f6809b029c0878997009a21a40b58137132a0ba44688cb5061e0c144c7908d1d56228209bc10f0d9227dc15e804d10d2029c0b5810f132e0c3c7d98d8311a242344c7820f060a0714731828111410136087899702e2261c28f8679009a265415e8450809b043c4cb8171130e147c183813713221a3402681db114104de0538137150e262a026c0a7101a13ac1738219021e265c11885910be23f844688577150e382421585ed038a01344c583e312bd076e0538f2b009608c40ea85710af2263a0b8c1710ade26420b8c10f132e19dc10f8137131623440b889770a420f120b8c10f132e0c1c0538591192a2a1c2758427132904de08789970cee087c28c83c511a1043e40c80a7928a1afc2c880a7026e174c4cb810f114207f40e18d2b02e23a4c2c789910a86179410b85010b46257c1d8898a82e3029c09b89d4821f029c09b81da814f251415a821f0b22265437a86fb132e3f147e88da50be614344c782f50a8205c483988d10eb221a42098a0b038a3f1c4bb87851142029c03385ef0eca1ec43f985d713163a6c6ce8525041e2644087898682e3087c15a8cab1416234209bc94520e604dc025886905f205c44bb83b91316145c1db8e890f0e1c0c26d84eb1be2263c7e48fa111410ee64a29073026e21a423e87850eca012c0b8897711a23a041dc447d85f23bc41dccabf114105c6326821f1ac2261c33a8d61130e1a247c18ce911a2262c286820a826f21a417c82b5043e19f432d81370f0e1c0c23e897719e235847c1850d130e262c22184df02e20ec427583b912bd11f6434865b026e1e1435f8591042e257c1d6858f1322407c0e288d0826f0be477881371141114621688d08827251423e894510d20be415c8f230cfa3f446b08f83131e261c4c5864f0b32208c2c886d509d641bc6af42af9f8a012a142c13b009614bc29385310a1a26bc2098953050a0abc32d84fd132e111c3fe850708a113f6482821712e61ee43ee8d2b1a610abe2988413050a241428685270a5e04ec4d7804b138a0abc27584ef132e111c3fe865f08a337dc1cb856c855f27140258953056a26bc4c1829d04c623746d984270c921e1c2e589b90e0625cc6d18eef132d0a1629885270a5e04ec20980c312a6260c4d7804b11ba0a144e282b9055e19242c289b8855f13ac27787b5132d0a161108295001e1b0415782850d3d104e2938531135e14bc4c1813b0096143479589c50826265c2778da30e0620b479589c50ca201a44578441861e0a5c0b582e50699104e09d82c19b76012a09dc2c10a1a14c42978c69008a1a444cb897708a22d4c187813b02d63824846895f114213f415d830513f10b0622082c10a6214342b28691082615fa2b2c6710d220a7448586f3120610b40c74441858214bc2938531130627144d78905043e0af444d84410ade26fa220c16b138a159422088ae8acb179c2a183b70b9a2052222c5811b023c9c7c042c18d2214c45a9857e841b0b7465a41db8bc20bc41d989d4835f0b74789413785e239e2042c517076e17bc0338565038a0c0c16087810f0a1e1c47380850eca1cdc222820d026e06bc06481da8c1b3a0c1d488408c131a0432f844704a912ee2f88d81097618222b8c5f10b0215c22fec3070a32)) (q (ReplayFast.packedGroup 6 0x25cc63c87e7045b1f4c6044175887e13b41b1872b01a6118a053c0a71e561042053cf97014e0b42065c65f07aa05d4115822d01950bbe3148eb4842331fc1788993055d07b63478548839f003c3638355061608440e781ed0bf105c630e83a70ae50116022817085db399c35b82971eda0ba6267815485970aec21642c986e6007215ac123167908de0b58076844f280c78941c183821082112ced11d161202101c44f0d8a1a043f74197832e0f320fac66d072e141444b41e38cb241020edc5f308e5013e2f6804e838f126449a82b512ad06be24c890c82ef157c12a416f86fa1ac20b2c39b073a1ab20adc43f032104de3608509112e10a421a83970dd1043e25a8401072e37da066c2031fbd02ae13084b6815309cc17d40898b5214e4087853c80ef01dc42e808901523c4c75b858f05de0bc428385090a0221c442d8855009a02ac431886d043e19640e1842510ed02a6044809b98d20aba044c07710ba022442b809b015221c4066813710c2056c42d860d055d056e43a82b9055e013410f8e630f06410c4358fc51fa2286c4bc82cb10de1924436413781360c4404d80891b4a0aba066c089055e026c17a8da48153026c04482af0bee396c42b808910ea01dc42e80cd10c626a42e584270152216a066c089055e01dc42e8857038a21d4054885b1cc61e143b285d51b3a089c21a82ec8153026c04482af001e0f5204dc07710ba215c43a8089009a0abc43b83050136216c15e833f0f0634ac417883d0772218c0548871067e1e143b283050bda07142ea8d9c815301dc42e821f10ea022402686510d7e150c33b83c7101e0824286843b1e3a21b204dc089055e08940664089811221dc43a86f510c23dcc32f8706811321d404d8505011221bc2e2881910c21a242f986c310ae02a442d82ad0a7e1124837896a815314142a0807710ba36cc0eb878510aa415c433875f10da02962ee8472813721d4044886f0b8a01dc42e881910c20ae435f886310ae0bdc0e2809b10b636cc213878509d624ac3a188bf0cbe0f54433904b10e1026e32786c3055a14fc224886b10da1edc30840899032022203bc0e700ee026c16783550b5a073c69a854f10323dca04dc861013606bc2058224813701dc73687428113218436487430dea3f4443b4077809a02a40ed8875055e02947e8886f0b8a3f1428685f30112218432880770cfa03ac04d886d0e0620b436a82c3058a216c42a800f1cc21fb443140a9855e06bc43a80eb10da21dc02686c70d9202940548861026e050c4318ab510aa221c286864b2111050e2e589c2826f1b2405288770152218409b885b058e3e4442a4137855e1b2405288770152033609b886081530abc7898a0e814b21d41678861111a102c157409b81d6391c4364089855e0c346718fc080ef03ac4ec406585ae11aa02ccfdf011e1c3c66984a10a9101562378254805f0f6c21787230151009e0478fdf04d6098438684a104a900462eb8010800f10e4003850500ba0dd41fa400785b2037c013848701d603341b8801303960b6406f80e30bc6009c133805d01d6121c02c822f1a1201540a1811b07d60fa428483ab1bda1f940b9818d02de001c828802f156a078a017cd090286017446382d90236142427580b705ea037c1e79089009a01dc21f8739005e26044c186f502ca24f2017c2d900ca019c0448331005d022646e84db0e0620ec0e582d903aa0a7463385eb0c3602241aa8950811310fc01786d11036071c38887410f161c6476a82c9014a274203bc05d05b223f44d6802f05862ad44a440079a12050c02e88c705b2046c28480df04ca121c07583cf03aa2244003807721120c346ec874280ef222c5f48b8b15f6034463d400780ba0b6468481430236142406f84870bc61b1c55a90510afe181c348809b21262ffc6018bfd1716001c57d405585b203ac6848371045e037c2f18013004e121c0ad805d0396038c133805903ea05dc28480fb00ee033402e82d901be37b446383cf03aa0a7457889e1163a022402a8b590e3208dc195878c83eb342402e82d903e9056e16c8371004e004c0e580df01c6178c1338059045e342402e815b03eb0fa40bb415b85b20dc406f8059045e342402e815b02ef046c1a0816c82b701dc2f182d906e2037c0098ded03961f940b988f101d6009c24380e304ce0164117818d00ba0f3c0ea850901f6231c0ad801902ee0c3429d908915f6222c63d41778756078a0adc5e305b20dc406f80131a12072c071802704ce142407583ab0fca06340bb85a703c501de16c8371004e004c0e580df01c6178c133805900ba056c08d850907d2022403b41e3809a218443a885b10da21bc2e282c309790336828853a811334240e582d90fca0dc40bb85a7004e178c8288f450afd01de16c8371039601643f2818d01120aba02cc0e30169009e2d982d906e2037c68486c71bda08bc0e587e502e605dc075805d079e0efc70083fd0a12141408080fb07460e5c1d085f30852009c46381cb05b2075429d83e3055e422434886b504ca033403b805903c6218483f887483c707d40f18c7b03660ba45a843e38b4e1ad415743bf8bfe34221b8c05d05b2072c7908e5d19da342407180e7003a17fc1b843b989e63a321d9c5cb0e5a1b5203bcc5b09222c3462b8b6100ee131a02ccb3115e62f0c02c8bc48597) (ReplayFast.packedGroup 6 0x6d40008a43073a0e9c5498a97005a1672000c033021227940008042801300d41348a7d04ea09bc0138a9b017a00f43fa8009151e033603e80c987462aa203ec5430a821a740de857a8013009c134826f04ea00d405e803d0f42287c22c8a7d1536274c2a285430a820d841b4879b0f1e1d2c393800914ae094c484866904aa36e4224839d15260e141c1848f07fe2a8c0a78536807b287c22c8a7d13a615142a087210e8e1e540048a5702e6094c33482551a0200f41b48a8e807b111c2388f6d007a046a01ac271151a09a453e826f004e2a6c01985430a8200d4554869d037a15ec3fa87e30fee1e543be828f051a0c841188a710e1e287c11c8a5719a207bc4f28059151e0e5c1cf8a93152e00b42ef40598a8a150422f836880870e9c54b40358086030c1d38a9700b212b4549803500fa020c06740598086122c02c826914fa09d413789d30a8e15142a1854103da0954387855f143e295c11c81890e8a1e7c1c280cc808701641388a8d04d229f413a826f13a6151c2a080c904aa15242af870f14ae287c11c81890e8e1dd41928042819318bc0648035019b0e7454940c984ea274c1d38a97010e01f452189ff028209ca01ac05904d229f401a809787462a3a01ac027153600b401985450a8615040128f55006a1de43d3878f070a0da4260845f051a287c118870e80b30abc1348a7d019a18bc13a80270d6100ee0f883cb08ad009e013803b14ce09a404b403b804e06cc02c4027804e287c01080330a8e150c01d8a670056068c3a68139148603244ff80790dfd03267b585470a8600ec53381a30ea61e9c2a280c88273151c2a1803b14ce068c3a987a70a8a03247b640c780e627fa01dc0c714863db40638a43004e287c2a28543091612a454983a1151e0e143d0879500761184069c0fb153d031e1348a7d04e22a341918027143e00840698139018e00b40afc39b152504e608e8488818f031c0198d1a81a7009c50f80210066129c06184a915462a4c094802d1a3601fc03c80cf93ca28844ff40cd93a606c40de81b514ce2aa452b826f04ea05da064c48b09520e14549403b8a8a15041b44027804e00ec07a8a42804f009c04bca7d037a01661d48aa88077274c2a385450a86150402c870f08b211e4547803b14ce068c3a7879506d100ee1378275007501660138a7d0066274c2a385430462025c3a681a314ce09c4546832301660a2c02c87d1023a1cfc0af80c7810e034204bc027001e08c453e803313a61dcc39d828b06462a341d2826d152e128404380cc804f274c013826504c209a413580c300763ab4173403393a6151c2a18033012e290c06780d701aa032450f8a9b14fa28c4130826904d600ec5338ebd0a8e15040634097812e2a6c0698182818f08c41258138812f025c0638a30838f04244f240c7818e060e07a8a1e8273062452b40978272025a068c3a5152d025e04b803313a6151c2a28543018a3b6c669848b09422a4c2a483850f4a1d440d18a6704d209bc53e803b01a2287a0bac8a7170904de17e88dc81df0c0c1db851707ce1884309861b0c461d82076c0ed01dd00e601c8175030604dc01c81750306071c4cb8905138a24bc2e28050838f0eec2ea86c707ca15320c1c0df030506be10d8db0830700e40ba81c7035e24144e2892f0eb61f0c0c188ae835f00e44cb81af038e24144e2892f12a617141da88dc8307070c2d541758072071c01c8997035e060c0ea85510bb627142e286d505660844457800700ba15ac0ba42119c6624120eac9c5087e208c4828cab10521db44158d7b0a8217140ea8211113e001c02e891f06ae085c0be88cf1b660e044a14217800e247c2ad823d0d2a26144678db30882250a108c82b115e001c503892e83ab20ac2a08983076e085c46e4183932e06bc0c141c78a123adc30541af89d613bc3058eb71389060e4cb80390306089c3054183920a13548448e470e0620b42a885db138a171436a8e33057a24bc00388ae82eb071c0d7405189de124a01cc99705ee00e410889c4807300e4482843f09da30241b186570aa21f643eb87031af61f044168e3f08d208ec1d9403980720bdc16889051236060c02885530306195c108897503aa1c0c416817483ab08444ba818303961b1c0ea893b0586037c432902d097a25741d5854a83ab060c0e586c70aea037c432902d12ba0864345854a830713bc19540518072246c21f82f7120a195c02887bf0f821f4c4148183042205d44ba41838b261372028c657042225d42e280510aba1e7441481758daa0b0c7c8893a80a308444ba85c5087e195c234846303961b1c2a0823b04661b5441482090cde01441d583b70a962572028c21112ea171436a88230fa620a416c843f0aa2150435e84d509ae1434246896506b2142c624403985ee0b44482865709aa0bec2aa822d104600e44b0821112ea25a415e86d4807308b441187bf0f520b4417d8557120a060c2aa8023043e0bdc0ea86570aa20ec4198899709da3a1c395817507c2020c11d830d0e121c5402880391f750c361088852845b265c116897285f70bec17b89050fce0c3471f8996866313c415e83b2861b2584186832b842225d2186c21f057a369a17dc90505ee0bec3e98c09132d0bee26a8961042225d42e2896909250bde4b9804d115e24140c2872885e3144c78f42d1932e)))) (q (q (q (ReplayFast.packedGroup 6 0x7aa08ac2eb05c2086a086c00f04860952013c0ff004d03466fb805681230244123404581a60abc40880d1022a034c022860f001e0e8c08680b3001e0b4c2424115808a03441d4860e81a70114068858d0c1d0116022858d108201160698f19009602cc022410d80ae37dc15740d38446003c12b825b01a6169c3d5814c81a7204411182571e322302068c10d1e320344069410d81be073a068c6890d8e003c111825501a2381471240d181a20aba069c57f01a30a541d28154819f14d418b8da4819b01dc322804b019a41cc4a940cd98d23aea065c0e90cfa0b3429288bf0baa032a064c0c90d361a5c58440c9960a1a6458b40ab8c8202aa05ac0f70191015605a847b00a903260e5902280df2c7445b8b1b024601ba063c5d507420ea41f94035806a11dc06340378baa0fda01ac03501c2005c1578037074a0e6c1d4817f0742086426580310166066c40c88490a6a065c608897c806f0e941d083a905ae1b5c1cd817f0ffe00d410c8d53136a132c40c8d530166212429a82051b8a037c4e486cb1216258c1d78958806b0ea41d2839b018e132c0bf8035103214f201ac101018e132c7ef87ff043200a401a833b061602cc01b403587520e9416b8101018e375c4f7839b02fe08042658fdf0ffe086400b80ff1e020d4c03b8035031d031e00b82ae8153005c1a840a78c0e175c0d240979fa2012a047c21f03c502363ce876d1b821a641e840898dda14cc84b407d875a102203dc0170b1a3dc437b407988aa0d7a00bc01706223692019c05d0065011e20e8046806319a40184059805205b2021c34b00520d3201ec43906d900ce2828624805f038429a402d8a3a0682015c9e100ed009e0808056802f0a5c174802904320bb414b86831bd6005c19d830f004e00b4015858d1afa18c413e8f2b0b6e00bc1948033129e00de16e8076806713fc47281ab07363e12017c02b052e1a0c2c68d7d0c6209f4148802d0432005c18782ed1b8a022478e88e507360dac0d5402d852e0552015c955002d009e7d986830b52003c14c80a8802f0a5c014834d05c2163479582970d0637ac7d98d7d0d6a0a441778027099e0e941cd82d706d60e8400b802b09d6038436b8d5280570e9416b839b043200a41a6819b1ece0e8423590751eae212408181071392065c4dd8c1112b500a61a08347005a00a401586831c6e163435a84cf02d6005a016c02f068a00dc019835d03a20d040168ded0be61bbc7d1822f01d6038c29b801d086e0e1c0fc4037814e00ba019c02f068a0d1c1a08037006608a408e8f6d1bea09e42b78ff8805f0d140178d05055d00be11b802f1032063a01bc16b1ee500be40c8341068a00bc10c83470096242c4218303183a1a6434d8c45075230fa01ac11d03f61bbc844804b1216210c1818c42805f00bc1a2834104320d4a017c347068a1c5c0b5834119a603143dd802f08cd00ce117875480630ddc0cf402f8ade3ed2016c13f1c3d00ae7c9839b06d500a60ca86310c720ea435740278c521682012c4cd0d8618246d2825f0329008634086e08013111c1124001804a2a3c1cf8025151e00041d08a9a8003000451880271486002404681828013009c5218021000228c401485470a8a00ac01789ff00121f2401686fc805f2a5c0138a4301ea287c01980f70b3e27941ff80d30106117401740218042007c0e38a1e805b00dc07b89e4804f009c54b808700f600ae0128a8f000228c424a8397152500960158a9b0a821514012836908b62a7c02c8101143d00ae06885450a8200941b383d913ca00ac50f836908c2041454f402b8a8a1504012836701a20f641eb89e5022a2a7a012c0011462009454d87930f3e15142a183a5152e00ac4ff839b15263da41c18aa307fe1582015c02515361e4c3cf815f0a8a150c2018382804f0004518811f024227fc0a88a8c804b0094521878f0e4e00045188027143e023422f8f6e804f009452187910fc21e543e5873d0066009c08080fd153e27941ee807f02d213dc37c84c8804f116c0808a9e804b00940138a9b08be060a013c3a5152e1e4c3cf8001146215142a1839b15263da41c18aa307fe100c09f80c6804b1e3c3938001146203d47648a1e801300cc01840018002299c0048a8f004a06cc06440258a8e150c0008a67034615043a987e300122a3c0138a9b07462aa434b857a801300941328a8d0002299c0138a9b0a8e15142a185410056287c0478009035a06cc52b8aa90ed211641b4879b0f261d443cf81a7040e27fc1ce8a93070a123c2458aa302ae0312015c027153600941328a8d0002299c2a3854300b21e6c3a881a7040e3ec44ff40258002299c0138a9b0a8e150c53e81b103461d3c3ca8025143e00ac02c8a8e805729f40008a670362151c2a181a3004e2a6c3a987e3019900960138a9b14fa151c2a1800114ce06c40d187530fc601f455480970013151c2a1800114ce068c3a787950e9a00ac0138a9b006615142a080250dfe0da422d8a9f021a0454521807f13c900060138a9b13a615142a1854104d209bc13a8a7d006a11640048433151e0da43cd87930f2a1fdc3cf873d00fa2aa4000855f04aa111c139839d023a2a4c1c2848f154605140ab8a4313fe01e40b04001804e2a6c1348a7d006a11642a0854504de09d44e9800908662a3c1b4879b0fee01f4554879514ae) (ReplayFast.packedGroup 6 0x11e0238072805f0454017814f802e2064004850d0566012c33882e1047a10b40c74115859e005c40c8022805f086400b88190012089c167892f00320a1401741038096045411e405f87da017a004c9ef0012053c0818488822b045434c861e829f002419d802904320b3c0b5801700960abc0148077031e081c6f6830303421764274851c8013005c15780ff020e132c004414b86860cec01480a88207040c1a182b305ca0b3c170810701c203fc0a5814e82d70064848414f93de005c0a782af009600642408849074630da0a7c3a1075226ec1d28349109227240c0414b8296053c014815c82cf148402586f3032d056e33887890de60702085c10b0a39029e07585d880b30e941d480a700b2183a053c0a7099e029c0b58232814f41cc0538169022300a47b840a782d60ea430781110b4a029a088c3a109a204448398dad048e03840ad4163844a22ec0c582ff033d056e4248535021203dc4e441118baa3d141d081111fdd055e69d81d0829b011418e8229034d04f61ca8be70672305a013c0f5004d046667588390fd1045e11e804a822b22bc4dc849d125d044e0d381c102b6065205fc6f5016a41cc45740b5817e02d40894097812e011402682af111e3f4417c86f10b820852089c097008a0c74344804d055e34447e8850d0b820cb43a48899035e2272061c0b5017f1bd445740b580ee011418e8097016a02fc37c88a30096144c7e28fd10a6e22a43278611012a226204bc8a5012e02d607582db0e4a21e416d888f038a01dc022831d113a019c2f785f30c1a22240c48db3043e00043c2820d0dca083c44c858d1c5d025e07088a4808b044c0618097058a0acc37a8045115e04f405a411381860b0c06440d5886e3c32064c6f5120902d602c80b48187025c1598fc2817f009416d4097946a183416d40838166112c226817b1a0101fe12b8647012d007e0758108803300642ba8e17002e012c0438115047a0abc070834306760acc21b85f5041e01fc0c7801f115e02fc2c489b8803f005c02586710de610b40f7850d003e069203fc0170047081c025401f8186132c74e87668033385c00b804b037a021c08a823d055e0d0c15984370bea0c741ff811d0c0e266c2e8819b0032058c3a087a30206008c08b801f09960e841a488730a1a06040a680d5050e1a644838d62803f032400f807f0862020c6b180d501ae30c2041c287181606dc61a4023810e041c00b8437010e0cec1a182af0046020c0a980d9873605fa041c2af0692008e2408ed11a160e5c13d817f02ae019200cc087022a17d421b86070ba2066c4cd8e17002e012c11e80e106860cec01480190232044c0b38847041607c418281f8803300a421b80870bea181c2e88343002e012c06c81150336236470b81bd07fe006404180231a7906f60de86f310a1008e01187c68107020c2038af68033021c21b82d7068603fc00c40d998021a645f140198bea00a406c8019063e055c2114181919a258c4b988f3071e2462043c30f0086385c00b8437061e0abc2fa8029063a083c08e8589010e09d41d4839b063e054c0bf40878506012c0b7819b06de08f4103818f04ee187c18286f3187a2fb460681bd013a07440438181119109de10f864d047e1dac6558de7060a26e44578327137d09d670b812307460e5c0bf815300c9099613289dc84e30c3c16f82931c7109be00a871c84db2f345d5811f169109a6334844484c301647b8425f888640120f6c1ed131a071a12dc21b0c39095e329864f11d5094e366804a849f0ef41fd40d385aa034a09ec13d1c0d027e04f81a6849721244e44247927225cc37a8198848b03ac1084243848a40d41d38b4a825b04b415a40fd81fa3dfc240423d920a1bcc0d94233900e05a2116c10307e1043636280eb0122139408642298572027a04dc09b0eed06e604d81b8831f026c0c7422781363dca112c09b1195085e04d83c28423026c51b420b81361b2a103c09b1085081604d88c283f7026c19941f9813626d20f8c09b040907be04d880883db026c84541eb8136093a0f1c09b1aa5075604d8d2483a3026c4db41cf813623820e3c09b12a1070604d89ac837b026c42641b58136212a0d9c09b120506c604d89bc835b026c4e241a7813624b20d2c09b1341068e04d88e2833f026c48a4199813625c20cbc09b1301065604d88da8317026c49a418981360bca084c09b0a1502f604d887a813b026c456403b8136237a00ac60d002a00ec04e809b033215fa04ec18b013a00542da803b04963f7c13b80bd008a165c18d40bd82120164811409d9642005404d860d0afd00fe34680bd1fbe0c6c252403b81360054306877e802b1a2415690290d8617cc2eb800f002a112424f40158d86003c15685f320520bac344818b007e02742eb803b1dce115400a403f8be61b0c2eb8cf7007d027e04d88ad056e2542048c11b013e02420c1c6830b1a36ba0bbc09b138a05ce04d851f134105be04d890a82d3026c2bf41658d66282a0b0c5cf0381057e3448d851a22193c2e286310456097c35781651e5e139c2ba8f0900f1026e113809a82a3030c43e412b86f60a9a090c121173a2ce40958be0829b272c5838c2e828b1a0c0b7406b860e01aa0a0c6750886404417841398cea04e209fccad054904e6326821f0415048e0598e3105a61202090c8d3023e)) (q (ReplayFast.packedGroup 6 0x15603a80c88037034412280f501fe03847ef80d701d201dc05880af0d86036406e801b00aa0e7414d83a903520cbc1508947129a24f4025837f0d36313202ac60f074a012c14d81e48037006c14d837b00aa09f40bc804b0b16079206ec01b0255036607080af1809035e2738d1081a3112415640c3800a05a2031c0c300c62cb40938ba0805b00b40d0408181023e440b4408183960b647124033832a019c0cb4029823a147429e8029005b1aec5164029823a14f401640018a0a01741728029134a03440588da5000200ca014c2e500ba00a44cc81c9039a0202068c2e50cbe1414268837501a102a607280a88057141402e85e30056324c1bc80b1031a093a055c0ab0365035645787f9013903261f8896f1e222e7a063ce2f16963712061c063025204c459240bd80f625342c184bb118902ee03d89468157032447740998bc60174282809911560fea054c2e5000a00ca053c15f054d028e2418d0101620b2423f40878d8e192a041c5cb0acd020632f80fb01ea044424140798dea2372038c09d0186224a037c5150f5d00f61dd803c80d319a468f4065943206ca031c12f0259016e175808280a30e94063404f8612013a024c3c900f1011e65e82a30b2a067201fc001063500f62ea854c807701140404035852a00fa015cc93031a016c4e7401d8d7e110c09f4017802e01445b081251885005e5f68b3b02622fca002c017000a0aba00cc611065a2622002c0050056132c00e8019006a148c297803b096217d421b86d90b6216f473880488077007401584cb07161a3c20240358056132c00e80d50033000410c8ded1f623eac1c880ed00310076847800100563e8c01d8219002e00a401a804b003a12c4023803d02de038403b818f040e0c0c1f8401d8052000400b8219007600ac2658fa3006a01bc1cc801d021e05741358077073a02ac10082d7056234cc8448062803b13ec01e815d00ee4224031822f01c6039c1c4801c80c7012c0c782070606018a028c129103900f6025853b008e04ec0114035800200ac7d1802b099600ec10c8017000200f401a404781d6037c29d403d8142111c0218283006215bc2b680eb009605bc11e818f04ee081a01ac0350056132c223803d106214ec27082190056132c2408029147100f6347802a806b00ac2658447000212d4259826b008500ae01d8219000200a40158819007a0ea41d280510062066c0708f6b006a01940238dc680cb3d9c1cd8f6b017621241d0846d08ea041403484c50085014601583a5075200f4028839b01ba054c032807080df0004021405180560e941d4802b0002206401e802902b2038406c8534807b00ec0158819043200a402884891bda00d403785390a7a13ec01e8dc680df01dc0b789e080572064015406382de310a015c219007600c40cd806309f6028c053802b0a6a14e406f80868057005c014804b015217646f68077005601bc47c823b047902a610c80010052037c0b540a7807600c403184fb09123d7406f800100860a0c10c8017041e1224025816f003208f4424818f040e310c182861e81470404031406995c62b1c5318aa703ba27d2031c0291032015a028c3a9074a080473840478a0a031a01dc0010526010a000c017055e3204187803b0432005c18887f9115e2414163833b0002005c188818f008e08640318077067a0bd4014820f00961044427885100a201a40538c250d36316a023c03b00c6005c1888047120a012c10c8311067600a41408411109e214445782c700a2015c27d853880a30cec19e81e50c0200a4302831d091601445408bdf1842307c25c80d70f9a3d8c12e405186760cf40f280290c0a0c7434d8289050e2fbc4808c52808f00ec00b87f8807706cc00b8311008e063c2f68077002e08640288047061605bc0258281034e00ec0ad84e902cd014618881ad0a1a005c185804b007700a417a833d0676005c0318219007619c404e82cb034d00ee0d188bb00a202f40f285791de2181401d8d2b1d2a20f41e381ce80db1f145f74063802e012c00b8311031e086403b833b05ea00a4107823d00c6000414084cb061601a6140864d040e1afc40581c50f0a34ac3ae8765105e20f4716806d0de6040c45789830cd217340348f2903c21ccc4b989bf0bd20aaa036c1ad009e0692031c219061605ba028c8bb057602f2023c3110359004e0098042808325ec48e805111e900be089819680430084017830100ed00be017813700ed00be6d2831d20c605a2010c0df20e60c741314013800a0d42004c0c903650016014833b068602a400982cf022a00bc40c800906860cec014820f02f60864170814f031e0c0c0e2820f0566241440587850eca38b44c18021023a00142dd857d0a460102002c18f06060acc0238be1179a2cf4031806d174203fc13f8175108e0012036c1c50606143405b82510545011e08e80410a4615f444280c5024209b407f88a704722412020c5f50566010411681070146217c0f84041823a0122010c11d0d8a22545028a470a76047c51984b1020e1c2c0f88ab8802700bc08e881900120d0c19d802905ca0b840a580470d8a008429d817b07fe105c20d818f00da0c0c0098a4715622a0c55781930082296a0a5c2e105ca0b3c08a88190052083c0a5817b029f174408140218c56008444a4115829e04520bdc2cf0045) (ReplayFast.packedGroup 6 0xe6c1d0805109a616a400f87f11f5e00b401481e3109214d46088156805b0b5c100854b1d5205fa014c3a909a60e9416b8059040201442d48005003e009c6e280e10a9601dc2448073007e00a2013c00501d6020200fc0111b4900663c38d2b0e0620bc6b286150886020c0d2401180061b0c18a8319001a00447e2860d0a6e00f404480191292071c10880a280333f14286860d0006067c488890f00fe18442dc821680230c6400683150006012c03b82f512260abc4a481c7118a251c04f81c5027223bc008805b1d72097c275820520de24f2004c02d00121224013400980be00b40408fc50012021c60240098bb2013403b80890212078c02b82b305aa007c0048659055231ac18089af003206b2016c40b0a71009e7e28077010200b4154802713c2001c6f081ec80bf020432f80c7019e3f14064805f1f8a0b4c06240c98192197c1b240c9818e033c7e2865f00ee1b1c31b8c0504e600a2063c0810816031c06482d3004e1202064c65f004e1212063c007086e102c29c83970746086c20f40c58552015a040c00704363dc2032c5870ba2086c6d0401f92a6071c4a388ef03e62522003c1cb0102038c2eb86c700ca037c20580070972060c0f1801f018e05540b684cf00ee15f406289dc818f175c04082d901be060c36384b900ca001c2058fbf1b5a01dc0f1801f02da14ec13240bb89d2065a05bc1b3053e069a058c17300ed02be01d892e814f21042ba8fdd1ca1029607788c4814723bc27886530a06020c28688230fa632ac24d82f50499027e2898946812f0b8c0dc40958a4613a2048c123074640f2044c089063a091c044907300190226048808912e5024640c8938811f17d476f408983321b8c123807d80f61fe2038c00504e209ba032c0d30101010e06f804280c717541fc4043808601da02fc3650635016e0a68893038e0afc489404386aa0b3c185811d00860014031834e803707540d6401588ba2d8a008c221002a0bac64e400d80be01542fd8e7d034e006c02a8065063a1a247c18d610bf639f404482f519d214343618077009607040d28195088604e40d982ad032a0714008809f001a02540cc40118022016a032c01b055d015600d804b0df20194001805500ee07040cb82ad087606440ca4065800601dc02a86bf053a006c18e804b0422017c0e081b3032e06d4835821f0c9a1e0c3c38703028202140ca405580aa017e00d82da80ab20440d3401b8036000c7e285371b4a0bd42868fd100ee1834205802500be01540cb8113009901563968045000617cc0268055007607ec367897b11fa269c2f78067043e36cc0eb820d0f06025c10783350eda2d2c11f857508c224c202fcfc50a1a3f4400181a7008a249c492804d1402247200dc6c3063a000c7e2860d0816143400d81a700fe00f448c8045030e249201ec4351b6210a401e83bb035e07a41cb80368037102c30685b90035015602f8065043e271c46a83c10381006e18e82111b4a0bd47e2850d1fa2000c33e8077031206bc02a81e30036017c0328261037602fc04e405580ee197c038805500be1054032c8b903663ae447e405f91ae074475c89a680ab019420a81ea8037000c18e810903c6006c19c821b1831006e001810903c62fc2001c819000601f4295816c800703ac03e84e709ca149402a801b0be61b0c02f82b301fe028c6d2867d05ea395c0c485d703ce2d2c0018d9b037e07240d581450c621a9c13e80b70122244c15187830d7e1a4402682530176023c4a6409180fa138402a801b01220cdc0268339171902462f9807d0bae000c0df85290ac214ac6d282f500ee14340998b370e6a323c15188bb00ce247202fc01b055e006c02a807d0a4a14ac27080eb01d2139c2f986c30cfa395c108804d0b1a1ad476180910482031c1cf80b104b6017a051c01b055d018e3198170805b018c016407d803607f202ac01b0be633f426983a507421b0c1cd804900aa183c189835b00eb08ac79740558be6206410d85d70752181a00dc68900361b0c224866904aa344427d8669089208ac07484e71e5e36dc051401b8be6034400d8d110a56015427d80eb01ca03a403a81db0196029440c818902360a6c0e9822b02f209f47ad80fd04b501d6057807500fa0e7c701407d8be60344688801b00aa03ac05783610d8613ec273806d00ea091403e85f31b0a2d2c17a85750096029c0d981d10332069c27c8194814f180c37c891311de2314498894a80fb03442f98d1100360154273852b00ea175c07280e904ce06fc29486c309f603ac0368525015e0e5c1b0850d0b360b341b58fe116961aac10e842b0aea369417a824509f601f41518785014e032203ec919123a248c03e8928814f35ec3f980d7014e195c812819881af26cc4ce8efd12f9032647488ff11de06cc0ff813c80eb006c02a84fb1b8e03440758074815f34442f9801b00aa139c07584fb01a21b0c057806d800a01b4058c1e703ee046a057c01b09f63dc4240407590320622036c1891b8d0156688852b003613ec130848102da0e7c00280f30901006e07a80d1015e13ec070807701d203fc40c824500363f642928f5d00aa13ec00d8fd909ce14947ae8f2f01a203d405780ff103209140708077089236dc60288190d8601b403a82a10536197c0a2407585061a6c7ea804a803717cc40c8cfd0035))) (q (q (ReplayFast.packedGroup 6 0x1d9441e8d9d036219dc1e380e100ee0c6c058872f001a065c74d905b13e60ce45f6400d8066049c82d89f317d9002e0ca80070012069c001809d02d2002c110822b0156064c0eb84c303a1002e00181ad0d8a0a9c006804d03a2075c0d980f901162104741843b034a002c2ba8583097e065c28d81b0801b1a0c2c3865d092e080c01386ae801303ac003c00302d2000c3488009000e1a04006829d04c600440e3894912a623142f6860d042223bc10f880b0ca61e143c18d2b0eca20bc41e80830112175405e85430cee007c1e340118006003414e8263000e1a4400480110382065400c8003035a06c433b8543032a0a741318003038a06b414e860d042202dc0558783043e10b400fc2090a1a05440264019800606b42f681c503820a7434085831932065c2b1884103a202dc2a087850ebe1d942e18d9c8023000c37a89af00061a04008828502a100360018019003e0034497401f8d22037c00440198d22007c00440078d22002400c86910012001c010802b0dea06940f781950cf210b4014402b853a1834108402180060a7413181c7128e252446286790a2217b43738835191e0cfc01240198032007e06f89128033001c37a80df034d001e0038003135e116434180118c1a00e42b189b8800f000c0088007125e01340d68953008a268c4d7860d120a194c10f85b91ab6260c30880891dde26e42a085c502ca2372008c003009a26bc008850d1ab6000c4d781f5011206b44a980bf003e26fc00c8d9e803f000c46e81ad12a601140b087851056020c06f8617125e098c6f34019800623740fa81f1011206b44a980bf008a26bc1c689bf1f6a0584261882b09e9004600181ad12a602fc02680df125e004477780030d0626e446e81d7120a02cc11082951bc209644f580b88023000c4d789a3035a011404481f10c22006430b81d905ea0082004c04b0022007c0b68008805318340d940258c1a23ba00fc01f0306013200fc00300ee007c0d689af015e254a00fc01f0c1a00aa00fc0030bb201dc0e081a5034e06e4016806b036206cc06080350566209a008c00300ee012c008804d003e00940e081c7003600a401681b1193200ba016c1a7038e0c0421f85e50bfa19dc1e380890f1201bc41a805b032e33e482b84eb09b100a600180250036070403b800701a602740e38681036600a40d88c990ac6065c0e88541006d00a604e81c706020f1c41c875d0eca06547408fc7032e01940e8402580ee0094015800703da00a2015c077042200a611a8a10804b01dc0698a11046a13bc28c86f50566016c48987ad060e252c65b87e7014d007e001804d0d0201dc0d689af12a600ec022892f0d8e001c05a85cd026a260c00f800f0446114c21481430111007e00181ad009a01142778de310561d742e680391372130c0be81df11b9004600180770096197c22387fd05c6007c1088011125e06b44d7890512a6087c83586530f0a1e0c6958d7b0eda20bc04180890a0a01a47678df7137202841b085c50ab2092411f401f80060242008c00300ee0b8c32f8211003e004404b81c1034e006c4138d2b107a084c1e381b0803f000c05540118cbe1a0400884eb1bee0d846e1807705c61bd4489894b060e087c1ef81fe802301dc1718a110a321bd44898307008d003637a81a6800700a4001804b1032007a001c81920e60034245800300224272006c0251ac200943438691001a3ff4119400d80560094014800d03661a1c2238419001e000c0e081a700ee065c2f986c3032a03bc2e1849e8057206434880250d0e1be401680770052111c006800311de252420c89131ac224f401e88930056029201ec6870052111c20c8913000625242e680a4805b04747fe80cc804b00b40d2400d804a0034016c6f91032251a006c025103200b4006402b8052172c2e280890056252a016c2bd0d0e1a4400182330df200b46c280771292145c17a80470d9e0292006c81910220032016c6f90ead00364898807001900960d28d61007a20640e3401f804a007a014c02d055e206400f8029038e00f64038054806f17243338194805b000c1578fc51b4a206400f850d05ea201c01680070c1a003410889490136011c489402d855e206400f880700ee00a46d28fd1009a000c2e0860d062a00341088041026a2522014cfc50a5a007a005c00b00f6134a005c02901c200dc2698029005a078c08480890102047400f8691004e058c04783a103a20d8c6178c1b18c2002c5fd814702923c5201bc4d3043617d42eb8800805b0eec2fa839307360eec21a81531b9500a6269801f005202240168539073619b2016c4ff0742225a014c4d300520e843f8402989a60e840e8802d003e01dc0e88177079e0e841b180eb005100b62698261004e069c0e38363003e01dc17c8037066e00b201bc07705f2007c18d8c28805b0c6c5fa40298212078c29c8c6e804f134c1d48027074a183c16b83a1005204242d4839b00921aa4351802d00ea0952016c3a9004e0e9430782d7074200a427181088053001401b805d0435009e7b884d3074a0ea416b802900c6022410080050d4616a41d0801f005a0e6c01380e1007a042c4e4403d800a03841d2806300b204342be80930b4a01b2016c3a10b520e941d482d700520804002801f074a018c044802d0a96086a016c535049500a61d483a5000a) (ReplayFast.packedGroup 5 0xc00289af0886001c00080118cea01ec02540018006001c17282bd04620034002835710521e5c0f8800100ba030c7bc80990ae5002603e8006800b000c0028011053a0034003807b055e012c640816f0012087c06a808d0f06384a004c003000e01ec1578c81022d00160028007001201c2002c007000a00547b88016802b005400340178006002427d800705ca00342a8805701ee15aa004c0e1000e002400ac07b055d00260048dbb000d0026001809500ee0044006804b0116002400a8905115e427c2bc401580961fe403b8307001a06cc2bc809c8013012c008800d0a82001c05480890b8e00543388017032e00241d681190329005e3fc8015800600342e3807700221afc2a081ad130624141d682bd11ba071438985ef19b900460078003000e010c011400f80f6001a006c00700f6000c157800d006226e2006c7f903a2001c03d8031055d002e001801b07890026001850d00ee006c29080ba800f000c0b4800b004a000c00588c512a6004403b8009128e013c41a8c8f0612071c0038e6307dd0026003808b0006002c4a988c5002201dc18485ed038e001c47780091226071419f87851a561d9441e86f300961a0400685d7001e24f47db8c95011213ac030400f8a420f1c05e400d8006002c0e388c512a623bc0048913043e0844008831b0ca601dc18480071126062406d84eb192a02b449e400b800e0384001800d0016003c37a89be801f003c00185d702d23c6c1cc836a801f1a3400a8017001e014a00ac003002a19fc0b440158006001c00580150dea03ac49780b51372075c482800f063600641578d9f0b061ab466684cf1dc500662068006802f1114134865d055d0056001807900150036001800b00f2001c070800701d60064001831b000e002c022807705fa007c602800d00ce2d6c00180770016001c02282fd003e0c6c602800d00ce005c01380ff00420abc02684cf002a2c7a006c0030019009e00182fd16ca019c0064021800603fc003800b008a01dc18d801f180a005c36f8168802f041c27080fb002d007e001807701d6416c29189f3063637b400b40198006001c00c826305fa03c403b4019800e038400380eb000600642a1856900160114003831b0dea268c497867b003e0abc026843d0caa24142d78ee2803f000c3628449003e241407c82da803f000c00f89b90df2075c02585b9115d007e00181690d06158a00cc00b0dea000c008807705fa14f428e8569000e268c4c1806706fe0064075831a8033318c7ac8b6680230384003400d8dea260a005c00701d6000c00585d702d206b40ca82ff0bda001c0d381c50c1a084405b87851a56)) (q (ReplayFast.packedGroup 3 0x10c00340018006003c0258207000e000403d84108003000c003804d000206b464081b3032a0c140028077046e0c3c006800700260a5c0258579211a0272002c003032a001c64081b3043e00140e081ad023a01ac00581a50ce20b02000c04d00020024001800719022412000c0090006000400389a3002222bc03d8003057a001c00289af109e00342e2801505ea0c3c03b818f010a109c4c184eb20ae07c200ac003000e0b94061804b001a0d3c0c78243046e05f41e94011857a087c00685c5009a001c0c28dbb00963e9c709400180060af410f800d0c9e01340028541001226bc00088af0386007400880068003) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27172 : (runProg 6 (evenMask 217) (s27172,get4 s27172 0) p27172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h100 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27172 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,Z6062,Z1127,Z1127⟩,⟨Z1982,Z7477,Z1982,Z1982⟩,(R u120 Z2898 120)⟩,⟨⟨(R u4 Z346 4),Z5075,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1393 91),Z6496,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2184,(R u121 Z3028 121)⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R (R Z5400 u48 48) u112 112),(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨Z1563,Z6831,Z1563,Z1563⟩,(R u78 Z2384 78),Z3331⟩,⟨⟨Z877,(R (R Z5736 u48 48) u112 112),Z877,Z877⟩,⟨(R Z1787 u36 36),Z7050,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u120 Z2693 120),Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6130,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2025,Z7692,Z2025,Z2025⟩,(R u57 Z2926 57)⟩,⟨⟨Z440,(R (R Z5150 u48 48) u112 112),Z440,Z440⟩,⟨(R Z1470 u13 13),Z6554,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2219,Z3086⟩,⟨⟨Z711,(R (R Z5544 u48 48) u112 112),Z711,Z711⟩,⟨Z1611,Z6896,Z1611,Z1611⟩,Z2421,Z3413⟩,⟨⟨(R Z938 u27 27),(R (R Z5800 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z7193,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u53 Z2735 53),Z3644⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4441 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1313,Z6306,Z1313,Z1313⟩,⟨(R u57 Z2093 57),Z7737,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z517 u27 27),(R Z5236 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1511,Z6610,Z1511,Z1511⟩,Z2245,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z736,Z5605,Z736,Z736⟩,⟨Z1640,Z6941,Z1640,Z1640⟩,(R u57 (R u53 Z2512 53) 57),Z3472⟩,⟨⟨(R u53 Z1027 53),(R (R Z5850 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z7262,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2752 117),Z3710⟩⟩,⟨⟨⟨Z281,(R (R Z4984 u48 48) u112 112),Z281,Z281⟩,⟨(R u91 Z1370 91),Z6378,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2154,Z7772,Z2154,Z2154⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z5305 u87 87),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u78 Z1538 78),Z6702,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u77 Z2325 77),Z3209⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5671,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1712,Z6998,Z1712,Z1712⟩,Z2602,Z3538⟩,⟨⟨Z1100,Z5982,Z1100,Z1100⟩,⟨Z1945,Z7435,Z1945,Z1945⟩,(R u117 Z2788 117),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,Z6074,Z1151,Z1151⟩,⟨Z1998,Z7486,Z1998,Z1998⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u4 Z353 4),(R (R Z5081 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1410,Z6514,Z1410,Z1410⟩,Z2188,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z689 78),Z5411,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1573,Z6837,Z1573,Z1573⟩,(R u78 Z2394 78),Z3351⟩,⟨⟨Z888,Z5760,Z888,Z888⟩,⟨(R u100 Z1793 100),Z7078,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u120 (R u100 Z2704 100) 120),Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6150,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2029,Z7697,Z2029,Z2029⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z5172 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u77 Z1476 77),Z6561,(R u77 Z1476 77),(R u77 Z1476 77)⟩,Z2224,Z3094⟩,⟨⟨Z715,(R (R Z5567 u48 48) u112 112),Z715,Z715⟩,⟨(R u64 Z1616 64),Z6906,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2441,Z3422⟩,⟨⟨(R u91 Z958 91),(R (R Z5818 u48 48) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z7200,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u117 Z2739 117),Z3671⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4663 u48 48) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1326,Z6318,Z1326,Z1326⟩,⟨(R u121 Z2115 121),Z7744,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z551 4),(R Z5244 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1521 u14 14),Z6622,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R (R Z2268 u36 36) u48 48),Z3158⟩,⟨⟨Z741,(R (R Z5625 u48 48) u112 112),Z741,Z741⟩,⟨Z1653,Z6950,Z1653,Z1653⟩,(R u121 (R u117 Z2538 117) 121),Z3493⟩,⟨⟨(R u117 Z1056 117),Z5861,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z7290,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2760 53),Z3725⟩⟩,⟨⟨⟨Z303,(R (R Z5014 u48 48) u112 112),Z303,Z303⟩,⟨(R u91 Z1375 91),Z6410,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2161,Z7789,Z2161,Z2161⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R Z5333 u48 48) u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u78 Z1542 78),Z6726,(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2342,(R Z3258 u128 128)⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z5686,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1736 u36 36),Z7011,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2613,Z3550⟩,⟨⟨Z1105,Z5998,Z1105,Z1105⟩,⟨Z1952,Z7441,Z1952,Z1952⟩,(R u53 Z2819 53),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6094,Z1184,Z1184⟩,⟨Z2005,Z7561,Z2005,Z2005⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5114,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1420,Z6538,Z1420,Z1420⟩,Z2195,Z3052⟩,⟨⟨(R u78 Z693 78),Z5513,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1586 91),Z6860,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2413,Z3357⟩,⟨⟨Z908,(R (R Z5769 u48 48) u112 112),Z908,Z908⟩,⟨Z1802,Z7128,Z1802,Z1802⟩,(R u53 Z2722 53),Z3620⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1288,Z6193,Z1288,Z1288⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z7718,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z473 78),Z5182,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1495,Z6580,Z1495,Z1495⟩,Z2233,(R Z3101 u128 128)⟩,⟨⟨Z725,Z5576,Z725,Z725⟩,⟨(R u64 Z1622 64),Z6914,(R u64 Z1622 64),(R u64 Z1622 64)⟩,Z2446,Z3430⟩,⟨⟨(R u4 Z978 4),Z5837,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z7239,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2743 117),Z3684⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4671 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1331,Z6350,Z1331,Z1331⟩,⟨(R u121 Z2123 121),Z7751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5270 u48 48) u87 87) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1530,Z6673,Z1530,Z1530⟩,(R u100 Z2282 100),(R u64 Z3173 64)⟩,⟨⟨(R u77 Z745 77),(R (R Z5636 u48 48) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R Z1657 u128 128),Z6968,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2560,Z3505⟩,⟨⟨(R u117 Z1069 117),Z5872,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1929,Z7408,Z1929,Z1929⟩,(R u120 (R u117 Z2780 117) 120),Z3730⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),(R (R Z5037 u48 48) u112 112),(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨(R u91 Z1384 91),Z6453,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2167,Z7819,Z2167,Z2167⟩,(R u57 Z3000 57)⟩,⟨⟨(R u77 Z641 77),Z5351,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u78 Z1546 78),Z6749,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2356,Z3263⟩,⟨⟨(R u1 Z814 1),(R (R Z5691 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z7027,Z1744,Z1744⟩,Z2661,Z3570⟩,⟨⟨Z1115,Z6014,Z1115,Z1115⟩,⟨Z1969,Z7449,Z1969,Z1969⟩,(R u120 (R u117 Z2833 117) 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1223 120),Z6118,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2014,Z7648,Z2014,Z2014⟩,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5131 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1433,Z6546,Z1433,Z1433⟩,Z2207,(R u64 Z3070 64)⟩,⟨⟨(R u78 Z698 78),(R (R Z5525 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1598 91),Z6878,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2417,Z3378⟩,⟨⟨(R Z915 u66 66),Z5777,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z7134,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,(R u53 Z2728 53),Z3637⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3884,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,Z6218,Z1302,Z1302⟩,⟨(R u120 (R u100 Z2068 100) 120),Z7727,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u121 Z2938 121)⟩,⟨⟨Z500,(R (R (R Z5201 u48 48) u87 87) u112 112),Z500,Z500⟩,⟨Z1504,Z6588,Z1504,Z1504⟩,Z2239,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u77 Z732 77),(R (R Z5591 u48 48) u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u64 Z1626 64),Z6935,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R Z2450 u112 112),Z3467⟩,⟨⟨(R u4 Z987 4),(R (R Z5842 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1887 53),Z7252,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2748 117),Z3692⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z4935 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1338,Z6362,Z1338,Z1338⟩,⟨Z2136,Z7759,Z2136,Z2136⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1534 78),Z6682,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R Z2318 u13 13),(R Z3205 u128 128)⟩,⟨⟨Z756,(R (R Z5656 u48 48) u112 112),Z756,Z756⟩,⟨(R u65 Z1694 65),Z6989,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2581,Z3527⟩,⟨⟨Z1088,Z5962,Z1088,Z1088⟩,⟨Z1937,Z7423,Z1937,Z1937⟩,(R u117 Z2784 117),Z3738⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1389 91),Z6478,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2177,Z7846,Z2177,Z2177⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z5376,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1556,Z6787,Z1556,Z1556⟩,Z2379,(R u64 Z3277 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z5718 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z7038,Z1755,Z1755⟩,Z2681,Z3585⟩,⟨⟨Z1121,Z6046,Z1121,Z1121⟩,⟨Z1974,Z7458,Z1974,Z1974⟩,(R u117 Z2844 117),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,Z6065,Z1128,Z1128⟩,⟨Z1984,Z7480,Z1984,Z1984⟩,(R u120 Z2901 120)⟩,⟨⟨(R u4 Z347 4),Z5076,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,Z6500,Z1394,Z1394⟩,Z2185,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R Z5401 u48 48) u112 112),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1567,Z6833,Z1567,Z1567⟩,Z2391,Z3337⟩,⟨⟨Z879,(R (R Z5737 u48 48) u112 112),Z879,Z879⟩,⟨(R Z1788 u36 36),Z7071,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u120 Z2697 120),Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z7693,Z2026,Z2026⟩,(R u57 Z2927 57)⟩,⟨⟨Z444,(R (R Z5158 u48 48) u112 112),Z444,Z444⟩,⟨(R Z1471 u13 13),Z6557,(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2220,Z3088⟩,⟨⟨Z712,(R (R Z5552 u48 48) u112 112),Z712,Z712⟩,⟨Z1612,Z6898,Z1612,Z1612⟩,Z2438,Z3415⟩,⟨⟨(R Z941 u27 27),(R (R Z5801 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z7197,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u53 Z2736 53),Z3647⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4443 u48 48) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1315,Z6309,Z1315,Z1315⟩,⟨(R u57 Z2095 57),Z7738,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z538 91),(R Z5238 u87 87),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1513,Z6614,Z1513,Z1513⟩,(R (R Z2264 u36 36) u48 48),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z737,Z5607,Z737,Z737⟩,⟨Z1643,Z6942,Z1643,Z1643⟩,(R u57 (R u53 Z2518 53) 57),Z3473⟩,⟨⟨(R u53 Z1032 53),(R (R Z5851 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z7275,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2753,Z3713⟩⟩,⟨⟨⟨Z289,(R (R Z4995 u48 48) u112 112),Z289,Z289⟩,⟨(R u91 Z1372 91),Z6392,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2157,Z7779,Z2157,Z2157⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z5310 u87 87),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨Z1539,Z6704,Z1539,Z1539⟩,(R u77 Z2328 77),Z3211⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z5673 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1729,Z7004,Z1729,Z1729⟩,Z2607,Z3539⟩,⟨⟨Z1101,Z5986,Z1101,Z1101⟩,⟨Z1948,Z7438,Z1948,Z1948⟩,(R u117 Z2789 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1153,Z6078,Z1153,Z1153⟩,⟨Z2001,Z7516,Z2001,Z2001⟩,(R u120 Z2908 120)⟩,⟨⟨Z387,Z5087,Z387,Z387⟩,⟨(R Z1415 u27 27),Z6526,(R Z1415 u27 27),(R Z1415 u27 27)⟩,Z2189,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z690 78),Z5416,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1580 91),Z6839,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2395 u112 112),Z3352⟩,⟨⟨Z895,(R (R Z5761 u48 48) u112 112),Z895,Z895⟩,⟨(R u100 Z1796 100),Z7079,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u100 Z2706 100),Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6158,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2030,Z7700,Z2030,Z2030⟩,(R u121 Z2931 121)⟩,⟨⟨Z464,(R (R Z5175 u48 48) u112 112),Z464,Z464⟩,⟨(R u77 Z1481 77),Z6562,(R u77 Z1481 77),(R u77 Z1481 77)⟩,Z2226,Z3098⟩,⟨⟨Z722,(R (R Z5569 u48 48) u112 112),Z722,Z722⟩,⟨(R u64 Z1619 64),Z6907,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2443,Z3424⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5820 u48 48) u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1871,Z7206,Z1871,Z1871⟩,(R u117 Z2740 117),Z3675⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4665 u48 48) u112 112),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1328,Z6326,Z1328,Z1328⟩,⟨(R u121 Z2117 121),Z7745,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z554 4),(R Z5245 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1527,Z6638,Z1527,Z1527⟩,(R u100 Z2270 100),(R u64 Z3170 64)⟩,⟨⟨(R u77 Z742 77),(R (R Z5632 u48 48) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1654 u128 128),Z6954,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 (R u117 Z2544 117) 121),Z3495⟩,⟨⟨(R u117 Z1058 117),Z5862,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z7400,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2761 53),Z3726⟩⟩,⟨⟨⟨Z322,(R (R Z5022 u48 48) u112 112),Z322,Z322⟩,⟨(R u91 Z1377 91),Z6418,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2162,Z7791,Z2162,Z2162⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5334,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u78 Z1543 78),Z6727,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2348,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z787 78),(R (R Z5687 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1738 u36 36),Z7017,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2623,Z3563⟩,⟨⟨Z1108,Z6002,Z1108,Z1108⟩,⟨Z1955,Z7442,Z1955,Z1955⟩,(R u53 Z2820 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1205 u56 56),Z6102,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2008,Z7633,Z2008,Z2008⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5120 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1421 91),Z6541,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2196,(R u64 Z3057 64)⟩,⟨⟨(R u78 Z695 78),(R (R Z5514 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1589,Z6871,Z1589,Z1589⟩,Z2414,Z3359⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5771 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1808,Z7129,Z1808,Z1808⟩,(R u53 Z2724 53),Z3632⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1296,Z6200,Z1296,Z1296⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),Z7719,(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z485 78),Z5186,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1500,Z6581,Z1500,Z1500⟩,Z2236,Z3102⟩,⟨⟨(R Z728 u13 13),Z5585,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1623,Z6915,Z1623,Z1623⟩,Z2447,Z3460⟩,⟨⟨(R u4 Z980 4),(R (R Z5838 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1881 53),Z7245,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2744 117),Z3686⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4731,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1335,Z6354,Z1335,Z1335⟩,⟨(R u121 Z2125 121),Z7754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,Z6674,Z1531,Z1531⟩,(R (R Z2291 u76 76) u112 112),(R u64 Z3174 64)⟩,⟨⟨(R u77 Z746 77),(R (R Z5637 u48 48) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R Z1658 u128 128),Z6977,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2572,Z3506⟩,⟨⟨(R Z1070 u87 87),Z5914,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1931,Z7409,Z1931,Z1931⟩,(R u120 (R u117 Z2781 117) 120),Z3733⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),(R (R Z5039 u48 48) u112 112),(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨(R u91 Z1386 91),Z6462,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2171,Z7827,Z2171,Z2171⟩,(R u57 Z3001 57)⟩,⟨⟨(R u77 Z651 77),(R (R Z5356 u48 48) u112 112),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1548,Z6761,Z1548,Z1548⟩,Z2365,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5692 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z7028,Z1746,Z1746⟩,Z2665,Z3581⟩,⟨⟨Z1116,Z6018,Z1116,Z1116⟩,⟨Z1971,Z7450,Z1971,Z1971⟩,(R u120 (R u117 Z2834 117) 120),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6122,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2021,Z7663,Z2021,Z2021⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z428 65),Z5137,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6549,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2210,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z704 78),Z5531,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1603 u87 87),Z6884,(R Z1603 u87 87),(R Z1603 u87 87)⟩,Z2418,Z3380⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5789 u48 48) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z7167,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u53 Z2729 53),Z3639⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z6226,Z1305,Z1305⟩,⟨Z2083,Z7730,Z2083,Z2083⟩,(R u121 Z2939 121)⟩,⟨⟨Z506,(R (R (R Z5228 u48 48) u87 87) u112 112),Z506,Z506⟩,⟨Z1505,Z6602,Z1505,Z1505⟩,Z2240,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u77 Z733 77),Z5597,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1634,Z6936,Z1634,Z1634⟩,(R Z2451 u112 112),Z3469⟩,⟨⟨(R u4 Z989 4),(R (R Z5844 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z7253,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2749 117),Z3694⟩⟩,⟨⟨⟨Z264,(R (R Z4945 u48 48) u112 112),Z264,Z264⟩,⟨Z1339,Z6368,Z1339,Z1339⟩,⟨Z2147,Z7760,Z2147,Z2147⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1535,Z6689,Z1535,Z1535⟩,(R Z2319 u13 13),(R Z3206 u128 128)⟩,⟨⟨Z758,Z5657,Z758,Z758⟩,⟨(R u65 Z1698 65),Z6992,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2582,Z3530⟩,⟨⟨Z1090,Z5970,Z1090,Z1090⟩,⟨Z1939,Z7424,Z1939,Z1939⟩,(R u117 Z2785 117),Z3739⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z5071 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1390 91),Z6482,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2178,Z7849,Z2178,Z2178⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z5383 u48 48) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1557,Z6790,Z1557,Z1557⟩,(R u78 Z2381 78),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨Z859,(R (R Z5725 u48 48) u112 112),Z859,Z859⟩,⟨(R Z1763 u66 66),Z7042,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R Z2690 u36 36),Z3586⟩,⟨⟨Z1123,Z6050,Z1123,Z1123⟩,⟨Z1975,Z7464,Z1975,Z1975⟩,(R u117 Z2846 117),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z6068,Z1135,Z1135⟩,⟨Z1986,Z7481,Z1986,Z1986⟩,(R u120 Z2904 120)⟩,⟨⟨(R u4 Z351 4),Z5078,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1407,Z6502,Z1407,Z1407⟩,Z2186,(R u121 Z3036 121)⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R (R Z5402 u48 48) u112 112),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1568,Z6834,Z1568,Z1568⟩,(R u78 Z2392 78),Z3339⟩,⟨⟨Z882,Z5751,Z882,Z882⟩,⟨(R Z1789 u36 36),Z7073,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u120 (R u100 Z2698 100) 120),Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),Z6142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,Z7694,Z2027,Z2027⟩,(R u57 Z2928 57)⟩,⟨⟨Z456,(R (R Z5165 u48 48) u112 112),Z456,Z456⟩,⟨(R Z1472 u13 13),Z6558,(R Z1472 u13 13),(R Z1472 u13 13)⟩,Z2221,Z3092⟩,⟨⟨Z713,(R (R Z5559 u48 48) u112 112),Z713,Z713⟩,⟨(R u64 Z1613 64),Z6902,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2439,Z3417⟩,⟨⟨(R Z942 u27 27),Z5802,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z7198,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,(R u117 Z2737 117),Z3649⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4563 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1316,Z6310,Z1316,Z1316⟩,⟨(R u57 Z2102 57),Z7739,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2946⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z5240 u48 48) u87 87) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1515,Z6618,Z1515,Z1515⟩,(R Z2266 u36 36),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z738,(R (R Z5610 u48 48) u112 112),Z738,Z738⟩,⟨Z1646,Z6943,Z1646,Z1646⟩,(R u57 (R u53 Z2524 53) 57),Z3488⟩,⟨⟨(R u53 Z1038 53),(R (R Z5852 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),Z7280,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2758 53),Z3719⟩⟩,⟨⟨⟨Z296,Z5001,Z296,Z296⟩,⟨(R u91 Z1373 91),Z6394,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2159,Z7784,Z2159,Z2159⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z5312 u87 87),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u78 Z1540 78),Z6716,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u77 Z2334 77),(R u64 Z3221 64)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5679,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1734 u36 36),Z7005,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2608,Z3540⟩,⟨⟨Z1103,Z5989,Z1103,Z1103⟩,⟨Z1949,Z7439,Z1949,Z1949⟩,(R u53 Z2817 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,Z6081,Z1155,Z1155⟩,⟨Z2002,Z7522,Z2002,Z2002⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z389 1),Z5102,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),Z6533,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2190,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z691 78),Z5417,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1583,Z6845,Z1583,Z1583⟩,Z2401,Z3353⟩,⟨⟨Z897,Z5762,Z897,Z897⟩,⟨(R u100 Z1797 100),Z7107,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u120 (R u100 Z2709 100) 120),Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6162,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2051 u36 36) u48 48) u56 56),Z7706,(R (R (R Z2051 u36 36) u48 48) u56 56),(R (R (R Z2051 u36 36) u48 48) u56 56)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z466 u14 14),(R (R Z5176 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u77 Z1485 77),Z6570,(R u77 Z1485 77),(R u77 Z1485 77)⟩,Z2230,(R Z3099 u128 128)⟩,⟨⟨Z723,(R (R Z5570 u48 48) u112 112),Z723,Z723⟩,⟨Z1620,Z6908,Z1620,Z1620⟩,Z2444,Z3425⟩,⟨⟨(R u4 Z973 4),(R (R Z5821 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z7212,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2741 117),Z3677⟩⟩,⟨⟨⟨Z228,(R (R Z4667 u48 48) u112 112),Z228,Z228⟩,⟨Z1329,Z6330,Z1329,Z1329⟩,⟨(R u121 Z2119 121),Z7749,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1528,Z6646,Z1528,Z1528⟩,Z2271,(R u64 Z3171 64)⟩,⟨⟨(R u77 Z743 77),(R (R Z5633 u48 48) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1655 u128 128),Z6956,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 (R u117 Z2550 117) 121),Z3498⟩,⟨⟨(R u117 Z1059 117),Z5867,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,Z7402,Z1919,Z1919⟩,(R u53 Z2762 53),Z3727⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),(R (R Z5029 u48 48) u112 112),(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨(R u91 Z1379 91),Z6422,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2163,Z7805,Z2163,Z2163⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 Z637 77),Z5339,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1544,Z6728,Z1544,Z1544⟩,Z2353,(R Z3260 u128 128)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z5688 u48 48) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u100 Z1740 100),Z7018,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2634,Z3566⟩,⟨⟨Z1113,Z6006,Z1113,Z1113⟩,⟨Z1957,Z7444,Z1957,Z1957⟩,(R u53 Z2821 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u56 56),Z6110,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2010,Z7638,Z2010,Z2010⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z422 65),Z5121,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1424 91),Z6542,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2198,Z3061⟩,⟨⟨(R u78 Z696 78),Z5519,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1592 91),Z6872,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2415,Z3373⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5772 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1817 u67 67),Z7132,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u53 Z2725 53),Z3633⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3882,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1299,Z6202,Z1299,Z1299⟩,⟨(R u120 Z2059 120),Z7721,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5191,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1501,Z6582,Z1501,Z1501⟩,Z2237,(R Z3103 u128 128)⟩,⟨⟨(R Z729 u13 13),Z5586,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R u64 Z1624 64),Z6933,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R Z2448 u112 112),Z3462⟩,⟨⟨(R u4 Z984 4),(R (R Z5840 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1883 53),Z7248,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2745 117),Z3690⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4914 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1336,Z6358,Z1336,Z1336⟩,⟨(R u121 Z2126 121),Z7755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1532 78),Z6677,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2295,Z3183⟩,⟨⟨(R u77 Z747 77),Z5642,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u1 Z1663 1),Z6982,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2573,Z3522⟩,⟨⟨Z1076,Z5954,Z1076,Z1076⟩,⟨Z1933,Z7418,Z1933,Z1933⟩,(R u120 (R u117 Z2782 117) 120),Z3735⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u87 87),(R (R Z5040 u48 48) u112 112),(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨(R u91 Z1387 91),Z6466,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2174,Z7837,Z2174,Z2174⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R (R Z5366 u48 48) u112 112),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨Z1553,Z6779,Z1553,Z1553⟩,(R (R Z2370 u14 14) u48 48),(R u64 Z3268 64)⟩,⟨⟨(R u65 Z843 65),Z5707,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1749 100),Z7031,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2666,Z3582⟩,⟨⟨Z1117,Z6020,Z1117,Z1117⟩,⟨Z1972,Z7453,Z1972,Z1972⟩,(R u120 (R u117 Z2835 117) 120),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3861,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1235,Z6126,Z1235,Z1235⟩,⟨Z2023,Z7688,Z2023,Z2023⟩,(R u57 Z2921 57)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5141 u48 48) u112 112),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1447,Z6550,Z1447,Z1447⟩,Z2212,Z3072⟩,⟨⟨Z705,(R (R Z5535 u48 48) u112 112),Z705,Z705⟩,⟨Z1606,Z6886,Z1606,Z1606⟩,Z2419,Z3382⟩,⟨⟨Z917,(R (R Z5796 u48 48) u112 112),Z917,Z917⟩,⟨(R u100 (R u68 Z1854 68) 100),Z7191,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u53 Z2731 53),Z3641⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3886,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1310,Z6294,Z1310,Z1310⟩,⟨(R u57 Z2086 57),Z7735,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z514 u27 27),(R Z5233 u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1507,Z6606,Z1507,Z1507⟩,Z2241,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u77 Z734 77),(R (R Z5601 u48 48) u112 112),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1637,Z6937,Z1637,Z1637⟩,(R Z2452 u112 112),Z3470⟩,⟨⟨(R u4 Z990 4),(R (R Z5845 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z7254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2750 117),Z3696⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z4972 u48 48) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1340,Z6370,Z1340,Z1340⟩,⟨Z2149,Z7761,Z2149,Z2149⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u78 Z1536 78),Z6690,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2320 u13 13),(R Z3207 u128 128)⟩,⟨⟨Z766,Z5662,Z766,Z766⟩,⟨(R u65 Z1703 65),Z6996,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2585,Z3531⟩,⟨⟨Z1093,Z5974,Z1093,Z1093⟩,⟨Z1942,Z7430,Z1942,Z1942⟩,(R u117 Z2786 117),Z3741⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z5072 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1391 91),Z6493,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2182,(R u121 Z3026 121)⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R (R Z5390 u48 48) u112 112),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1561,Z6791,Z1561,Z1561⟩,Z2382,Z3317⟩,⟨⟨Z864,(R (R Z5732 u48 48) u112 112),Z864,Z864⟩,⟨Z1765,Z7044,Z1765,Z1765⟩,(R (R Z2691 u36 36) u56 56),Z3587⟩,⟨⟨Z1124,Z6054,Z1124,Z1124⟩,⟨Z1976,Z7465,Z1976,Z1976⟩,(R u120 Z2892 120),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1146,Z6070,Z1146,Z1146⟩,⟨Z1995,Z7483,Z1995,Z1995⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u4 Z352 4),Z5080,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1409,Z6510,Z1409,Z1409⟩,Z2187,(R u121 Z3037 121)⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z5407,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1569,Z6835,Z1569,Z1569⟩,(R u78 Z2393 78),Z3341⟩,⟨⟨Z885,(R (R Z5754 u48 48) u112 112),Z885,Z885⟩,⟨(R u100 Z1792 100),Z7077,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u120 Z2703 120),Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),Z6146,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,Z7695,Z2028,Z2028⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z461 u14 14),Z5171,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1473 u13 13),Z6560,(R Z1473 u13 13),(R Z1473 u13 13)⟩,Z2222,Z3093⟩,⟨⟨Z714,(R (R Z5566 u48 48) u112 112),Z714,Z714⟩,⟨(R u64 Z1615 64),Z6904,(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2440,Z3420⟩,⟨⟨(R Z943 u27 27),(R (R Z5817 u48 48) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z7199,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,(R u117 Z2738 117),Z3651⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4661 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1317,Z6316,Z1317,Z1317⟩,⟨(R u121 Z2112 121),Z7743,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z548 4),(R Z5242 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,Z6620,Z1518,Z1518⟩,(R (R Z2267 u36 36) u48 48),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z739,(R (R Z5618 u48 48) u112 112),Z739,Z739⟩,⟨Z1649,Z6944,Z1649,Z1649⟩,(R u57 (R u53 Z2525 53) 57),Z3489⟩,⟨⟨Z1044,Z5854,Z1044,Z1044⟩,⟨(R u117 Z1913 117),Z7287,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2759 53),Z3721⟩⟩,⟨⟨⟨Z301,(R (R Z5005 u48 48) u112 112),Z301,Z301⟩,⟨(R u91 Z1374 91),Z6409,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2160,Z7788,Z2160,Z2160⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z5327,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1541,Z6725,Z1541,Z1541⟩,(R u77 Z2336 77),Z3237⟩,⟨⟨(R Z783 u48 48),(R (R Z5680 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1735 u36 36),Z7006,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2611,Z3543⟩,⟨⟨Z1104,Z5990,Z1104,Z1104⟩,⟨Z1950,Z7440,Z1950,Z1950⟩,(R u53 Z2818 53),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,Z6082,Z1182,Z1182⟩,⟨Z2003,Z7535,Z2003,Z2003⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5108 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u27 27),Z6537,(R Z1419 u27 27),(R Z1419 u27 27)⟩,Z2194,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z692 78),Z5512,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1585 91),Z6852,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2412,Z3355⟩,⟨⟨Z899,(R (R Z5768 u48 48) u112 112),Z899,Z899⟩,⟨(R u100 Z1799 100),Z7123,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u53 Z2721 53),Z3613⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),Z6186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2052 u36 36) u48 48),Z7708,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5177 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u77 Z1487 77),Z6576,(R u77 Z1487 77),(R u77 Z1487 77)⟩,Z2232,(R Z3100 u128 128)⟩,⟨⟨Z724,(R (R Z5571 u48 48) u112 112),Z724,Z724⟩,⟨(R u64 Z1621 64),Z6913,(R u64 Z1621 64),(R u64 Z1621 64)⟩,Z2445,Z3427⟩,⟨⟨(R u4 Z976 4),(R (R Z5822 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),Z7238,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2742 117),Z3683⟩⟩,⟨⟨⟨Z244,(R (R Z4669 u48 48) u112 112),Z244,Z244⟩,⟨Z1330,Z6342,Z1330,Z1330⟩,⟨(R u121 Z2121 121),Z7750,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z557 4),(R Z5267 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1529 78),Z6658,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R u100 Z2276 100),(R u64 Z3172 64)⟩,⟨⟨(R u77 Z744 77),(R (R Z5635 u48 48) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z1656 u128 128),Z6964,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 (R u117 Z2551 117) 121),Z3500⟩,⟨⟨(R u117 Z1067 117),Z5868,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z7407,Z1924,Z1924⟩,(R u53 Z2763 53),Z3729⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),(R (R Z5036 u48 48) u112 112),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R u91 Z1381 91),Z6426,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2166,Z7812,Z2166,Z2166⟩,Z2999⟩,⟨⟨(R u77 Z639 77),(R (R Z5345 u48 48) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u78 Z1545 78),Z6745,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2354,(R Z3261 u128 128)⟩,⟨⟨Z811,(R (R Z5690 u48 48) u112 112),Z811,Z811⟩,⟨Z1743,Z7023,Z1743,Z1743⟩,Z2660,Z3568⟩,⟨⟨Z1114,Z6009,Z1114,Z1114⟩,⟨Z1963,Z7448,Z1963,Z1963⟩,(R u53 Z2822 53),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1208 u56 56),Z6114,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2012,Z7639,Z2012,Z2012⟩,(R u57 Z2918 57)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5126,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u91 Z1427 91),Z6545,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2199,(R u64 Z3069 64)⟩,⟨⟨(R u78 Z697 78),Z5520,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1595,Z6876,Z1595,Z1595⟩,Z2416,Z3375⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5773 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z7133,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,(R u53 Z2726 53),Z3635⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3883,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,Z6210,Z1300,Z1300⟩,⟨(R u120 (R u100 Z2062 100) 120),Z7724,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u121 Z2937 121)⟩,⟨⟨Z493,Z5192,Z493,Z493⟩,⟨Z1502,Z6585,Z1502,Z1502⟩,Z2238,(R Z3104 u128 128)⟩,⟨⟨(R Z731 u13 13),Z5587,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨(R u64 Z1625 64),Z6934,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R Z2449 u112 112),Z3465⟩,⟨⟨(R u4 Z986 4),(R (R Z5841 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z7250,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2747 117),Z3691⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1337,Z6361,Z1337,Z1337⟩,⟨Z2131,Z7756,Z2131,Z2131⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,Z6678,Z1533,Z1533⟩,Z2316,Z3203⟩,⟨⟨Z749,Z5652,Z749,Z749⟩,⟨(R u65 Z1692 65),Z6983,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2576,Z3524⟩,⟨⟨Z1082,Z5958,Z1082,Z1082⟩,⟨Z1935,Z7420,Z1935,Z1935⟩,(R u120 (R u117 Z2783 117) 120),Z3737⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5041 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1388 91),Z6470,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2175,Z7843,Z2175,Z2175⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z5375 u48 48) u112 112),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1555,Z6782,Z1555,Z1555⟩,(R (R Z2374 u14 14) u48 48),(R u64 Z3271 64)⟩,⟨⟨(R u65 Z845 65),(R (R Z5710 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1752 100),Z7034,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2668,Z3583⟩,⟨⟨Z1118,Z6022,Z1118,Z1118⟩,⟨Z1973,Z7457,Z1973,Z1973⟩,(R u117 Z2843 117),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1242 57),Z6129,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z7691,Z2024,Z2024⟩,(R u57 Z2922 57)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5147,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1469,Z6553,Z1469,Z1469⟩,Z2216,Z3076⟩,⟨⟨Z710,Z5541,Z710,Z710⟩,⟨(R u64 Z1610 64),Z6892,(R u64 Z1610 64),(R u64 Z1610 64)⟩,Z2420,Z3412⟩,⟨⟨Z930,(R (R Z5799 u48 48) u112 112),Z930,Z930⟩,⟨(R u100 (R u68 Z1857 68) 100),Z7192,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,(R u53 Z2732 53),Z3642⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3891,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1311,Z6298,Z1311,Z1311⟩,⟨(R u57 Z2089 57),Z7736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2943 121)⟩,⟨⟨Z515,(R Z5234 u87 87),Z515,Z515⟩,⟨Z1509,Z6609,Z1509,Z1509⟩,Z2242,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u77 Z735 77),Z5603,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1638,Z6940,Z1638,Z1638⟩,Z2507,Z3471⟩,⟨⟨Z1023,(R (R Z5846 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z7261,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2751 117),Z3707⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z4977,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R u91 Z1368 91),Z6374,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2151,Z7763,Z2151,Z2151⟩,(R u121 Z2975 121)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R Z5301 u87 87),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1537,Z6694,Z1537,Z1537⟩,(R Z2321 u13 13),(R Z3208 u128 128)⟩,⟨⟨(R Z779 u14 14),(R (R Z5665 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1706,Z6997,Z1706,Z1706⟩,Z2601,Z3534⟩,⟨⟨Z1098,Z5978,Z1098,Z1098⟩,⟨Z1944,Z7434,Z1944,Z1944⟩,(R u117 Z2787 117),Z3743⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5074,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1392 91),Z6494,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2183,(R u121 Z3027 121)⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R (R Z5397 u48 48) u112 112),(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨Z1562,Z6798,Z1562,Z1562⟩,(R u78 Z2383 78),Z3321⟩,⟨⟨Z871,(R (R Z5735 u48 48) u112 112),Z871,Z871⟩,⟨Z1782,Z7048,Z1782,Z1782⟩,(R (R Z2692 u36 36) u56 56),Z3589⟩,⟨⟨Z1126,Z6061,Z1126,Z1126⟩,⟨Z1977,Z7476,Z1977,Z1977⟩,(R u120 Z2895 120),Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27172 ok27172)
