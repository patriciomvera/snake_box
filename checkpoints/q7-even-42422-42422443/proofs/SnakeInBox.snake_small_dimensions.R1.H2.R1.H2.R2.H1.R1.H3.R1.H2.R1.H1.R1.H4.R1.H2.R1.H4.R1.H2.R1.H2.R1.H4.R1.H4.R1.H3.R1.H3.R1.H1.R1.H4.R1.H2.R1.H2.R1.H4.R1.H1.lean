import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s23170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 7010483411371519295630) (lf 1035941172449427534) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819308721) (lf 990906276760911886) (lf 12819308721) (lf 12819308721)) (lf 128108407095464)) (node (node (lf 1138699) (lf 1089620) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 127558583746580) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 6789122477532624715798) (lf 14564270279) (lf 14564270279)) (lf 2056437)) (node (node (lf 11879587985) (lf 688156) (lf 11879587985) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 936852083230507068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 7969840204539308245024) (lf 62127843418185) (lf 62127843418185)) (lf 3178773)) (node (node (lf 14564139161) (lf 11543642156) (lf 14564139161) (lf 14564139161)) (node (lf 12819161239) (lf 6936714439023520940044) (lf 12819161239) (lf 12819161239)) (lf 1126020317460381850) (lf 3227975))) (node (node (node (lf 1204363) (lf 119855827861532) (lf 1204363) (lf 1204363)) (node (lf 10805829777) (lf 126458467762266) (lf 10805829777) (lf 10805829777)) (node (lf 4765294659) (lf 6051252713483388846100) (lf 4765294659) (lf 4765294659)) (lf 1958115)) (node (node (lf 15944059559947) (lf 1035947769988956250) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550791339) (lf 1022420479841370138) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 7010483408616565243930) (lf 14698520779) (lf 14698520779)) (lf 958565)) (node (node (lf 14161240211) (lf 783713204097630238) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 124809335324742) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1044953871543894048) (lf 14698602707) (lf 14698602707)) (lf 3244321)) (node (node (lf 837756402512576650) (lf 126455514972206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 7969840193544191967244) (lf 1531963) (lf 1531963)) (lf 1810649) (lf 3473749))) (node (node (node (lf 188423) (lf 86870345105438) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 1022425976460066828) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 7010555462912068419604) (lf 125907840311491) (lf 125907840311491)) (lf 7315497005)) (node (node (lf 43433863667727) (lf 8926511216) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511141) (lf 1022425977802244128) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 990895282449776666) (lf 121510062301381) (lf 121510062301381)) (lf 2023639)) (node (node (lf 84023517438318590189256710) (lf 113260301500446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 6493920523659648335884) (lf 12550824099) (lf 12550824099)) (node (lf 5839151175) (lf 1044953873154506808) (lf 5839151175) (lf 5839151175)) (lf 3457325)) (node (node (lf 10478020865789331144716) (lf 113262180548666) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150620029082) (lf 7674512145478718750734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892579) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 963882479369502796) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 1022435872199081998) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 7674701299961603538964) (lf 127007486173379) (lf 127007486173379)) (lf 16040911023)) (node (node (lf 2214731791) (lf 95665967710236) (lf 2214731791) (lf 2214731791)) (node (lf 26941189316623) (lf 124809335062566) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 6936723457217891975200) (lf 5436465167) (lf 5436465167)) (lf 3293443)) (node (node (lf 5972893719) (lf 10604232734) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 6789095450437302304780) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 990910678565584966) (lf 5973385289) (lf 5973385289)) (lf 3440955)) (node (node (lf 2080595983) (lf 963882478899740748) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705583) (lf 6125039686479826386958) (lf 69823216705583) (lf 69823216705583)) (lf 13208400242012121219142) (lf 3408241)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 855771900802154638) (lf 14630469716) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564833) (lf 7674521155976508391444) (lf 1564833) (lf 1564833)) (lf 909387)) (node (node (lf 2885902347) (lf 981902375437156438) (lf 2885902347) (lf 2885902347)) (node (lf 15637881001) (lf 846759199962005526) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 7674566193072293806102) (lf 15638012101) (lf 15638012101)) (lf 2056439)) (node (node (lf 1204243) (lf 117656200593436) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 124809335242812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 7674701306558673305632) (lf 114912858316945) (lf 114912858316945)) (lf 3326229)) (node (node (lf 50029859676187) (lf 8043618181331607306286) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107989974287270054) (lf 6936768482219049484300) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8523571287) (lf 3391821))) (node (node (node (lf 1597587) (lf 9060728860) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 15301738596) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 7010483405318030360596) (lf 14161584323) (lf 14161584323)) (lf 1859787)) (node (node (lf 80999653353768227677749252) (lf 14630838362) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 124809334964250) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 990879889286758426) (lf 13893197963) (lf 13893197963)) (lf 7852433461)) (node (node (lf 46732801187861) (lf 810734802801426462) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 127558584238160) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1044931881579446308) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 981886983751221386) (lf 102266661453876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115739) (lf 7674701295563557027852) (lf 34638576115739) (lf 34638576115739)) (lf 1810593) (lf 3178841))) (node (node (node (lf 1237127) (lf 95665028186117) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 127558583681036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 6936804515414115024916) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130307430383788)) (node (node (lf 113810124972175) (lf 1032199) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304007577741) (lf 138003474546720) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 990896381961420826) (lf 130306155323533) (lf 130306155323533)) (lf 1693418338862694456)) (node (node (lf 118207768879251) (lf 8043744273325080887326) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286629) (lf 7231790286609372577804) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 1044939579771568188) (lf 119311441748119) (lf 119311441748119)) (lf 3244337)) (node (node (lf 34636831121435) (lf 963872583295090746) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 6493929531958414721038) (lf 1548349) (lf 1548349)) (lf 13134604257418382426180) (lf 3457381))) (node (node (node (lf 1646727) (lf 112159246762060) (lf 1646727) (lf 1646727)) (node (lf 1384489) (lf 1022405086275698708) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 7674737328758622568468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657386792662171696)) (node (node (lf 3288473613) (lf 98964502642716) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 1022420481317765168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 7969786161343779700768) (lf 114912858267791) (lf 114912858267791)) (lf 3227913)) (node (node (lf 3825475609) (lf 837764097147093036) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 7969687071156861091852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564384921) (lf 3162431)) (node (node (lf 4228112407) (lf 13691125836) (lf 4228112407) (lf 4228112407)) (node (lf 1564859) (lf 7010483402019495477262) (lf 1564859) (lf 1564859)) (lf 135805324288199) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 1032276) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685025441) (lf 6493947549655459119124) (lf 12685025441) (lf 12685025441)) (lf 1007659)) (node (node (lf 11476770955) (lf 14362001413) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 1022435872735952918) (lf 3959791659) (lf 3959791659)) (node (lf 8560262142083443769540) (lf 7010609507207108591638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2056419)) (node (node (lf 10134659219) (lf 15435874332) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 1022431477373730878) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432081) (lf 990899680899006496) (lf 14027432081) (lf 14027432081)) (lf 3277079)) (node (node (lf 85232590957989897477251082) (lf 7896134300734210031662) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989973884518550) (lf 990888684440387596) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 8523571231) (lf 3211601))) (node (node (node (lf 172037) (lf 963857190736281630) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 1032304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1044923084412551188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1663147)) (node (node (lf 112711552835723) (lf 15301927012) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350157) (lf 1022408385615937568) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 990883187821690906) (lf 1679437) (lf 1679437)) (lf 1040503)) (node (node (lf 99516071190675) (lf 837756400565698590) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 5903597691702104670220) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 1044931881713664038) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162407)) (node (node (lf 15944730714125) (lf 117659824472116) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 990906276626694156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1712289) (lf 3391835))) (node (node (node (lf 204807) (lf 98964972666932) (lf 204807) (lf 204807)) (node (lf 10846892702916925472774) (lf 1130488178395004942) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 1044936278552281108) (lf 56630687948871) (lf 56630687948871)) (lf 7584211023)) (node (node (lf 113811198828687) (lf 837756396002066460) (lf 113811198828687) (lf 113811198828687)) (node (lf 6936768500368374268044) (lf 846766896543399972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 990910675612794906) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007675)) (node (node (lf 118208171532435) (lf 963857190132301854) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337364) (lf 1044916486805815308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1044949475510583358) (lf 135804116066455) (lf 135804116066455)) (lf 3424565)) (node (node (lf 2214846487) (lf 12483166266) (lf 2214846487) (lf 2214846487)) (node (lf 33538661785629) (lf 7305586271203111387150) (lf 33538661785629) (lf 33538661785629)) (lf 130307766132901) (lf 3408231))) (node (node (node (lf 1646725) (lf 981897977524863054) (lf 1646725) (lf 1646725)) (node (lf 3288670245) (lf 846758100450377748) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 127558113984532) (lf 4899528773) (lf 4899528773)) (lf 974965)) (node (node (lf 5436219409) (lf 963882476215304220) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155303) (lf 846777891659677752) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656582) (lf 7010591498306157215776) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3195149)) (node (node (lf 10805780631) (lf 94566456393772) (lf 10805780631) (lf 10805780631)) (node (lf 12416606359) (lf 6789122472035066576908) (lf 12416606359) (lf 12416606359)) (lf 12765696388194831515674) (lf 3547567)) (node (node (lf 105014166282395) (lf 8043744299713359953998) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564831) (lf 1044923084009897998) (lf 1564831) (lf 1564831)) (lf 9076843046387410583718) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 86870478536732) (lf 1335429) (lf 1335429)) (node (lf 1297054836638023696) (lf 126458199326806) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1515697) (lf 7674539170375017906196) (lf 1515697) (lf 1515697)) (lf 1941731)) (node (node (lf 13624270987) (lf 117656670683222) (lf 13624270987) (lf 13624270987)) (node (lf 11611234467) (lf 1130491477735243802) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 990910675344359446) (lf 6107521091) (lf 6107521091)) (lf 1859763)) (node (node (lf 10403111059) (lf 7895981169550786134046) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 1022425980218163268) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107603027) (lf 990900780410650656) (lf 6107603027) (lf 6107603027)) (lf 3490077)) (node (node (lf 120407194820747) (lf 117659421818926) (lf 120407194820747) (lf 120407194820747)) (node (lf 1405154423310975000) (lf 990893082486964236) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 8523472927) (lf 3342673))) (node (node (node (lf 1220741) (lf 10603446277) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 1022405085738827788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 6789149498030877360148) (lf 55531042086981) (lf 55531042086981)) (lf 7584194637)) (node (node (lf 7527046280383705464964) (lf 126452763705446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1022420480244023328) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 990893083426488346) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800663)) (node (node (lf 98966046916740) (lf 918821193858514974) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170899) (lf 7010402336126691033100) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1044936280431329328) (lf 48934106587207) (lf 48934106587207)) (lf 3309863)) (node (node (lf 33537319477269) (lf 12080513076) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 6124985643284297842702) (lf 105016045559963) (lf 105016045559963)) (lf 843875) (lf 3539291))) (node (node (node (lf 598033) (lf 12483354682) (lf 598033) (lf 598033)) (node (lf 11342766243) (lf 1022413881966198798) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 7969840197942238478356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735119)) (node (node (lf 7600842271574581174406) (lf 10603446300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709974640019669132) (lf 127558583877668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 6936714450018637217824) (lf 1695823) (lf 1695823)) (lf 8523735103)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 990874390789013516) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 1044949475913236548) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277113)) (node (node (lf 17044242358287) (lf 113263388508236) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 5903651735997144842254) (lf 12685058221) (lf 12685058221)) (lf 9003074085041039229092) (lf 3441003))) (node (node (node (lf 1384601) (lf 113258758389838) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 972858890016981012) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 990876590483390486) (lf 5973286981) (lf 5973286981)) (lf 811059)) (node (node (lf 14026940559) (lf 981897974504865820) (lf 14026940559) (lf 14026940559)) (node (lf 96218744414351) (lf 855787289937690684) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416623758) (lf 1044936279357587488) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3244303)) (node (node (lf 12416393365) (lf 119858310889516) (lf 12416393365) (lf 12416393365)) (node (lf 16577405095) (lf 7969714092754625363980) (lf 16577405095) (lf 16577405095)) (lf 1126020867820241098) (lf 3260741)) (node (node (lf 87421577519247) (lf 119860592590926) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911243935) (lf 7010555459613533536270) (lf 105015911243935) (lf 105015911243935)) (lf 128108541542568) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 720663361889681550) (lf 13825343566) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1564857) (lf 5903633724897170210836) (lf 1564857) (lf 1564857)) (lf 909421)) (node (node (lf 1006739467) (lf 1106004) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 1022401787874983958) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 6936696430122569564182) (lf 15638012103) (lf 15638012103)) (lf 2007267)) (node (node (lf 14027071633) (lf 981902372551442460) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 1022431477239513148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 990895282852429856) (lf 62127843418129) (lf 62127843418129)) (lf 3195157)) (node (node (lf 7969822190145161576596) (lf 11543756844) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454231) (lf 990882087370522636) (lf 16577454231) (lf 16577454231)) (lf 14832853197) (lf 3260743))) (node (node (node (lf 1335435) (lf 229381) (lf 1335435) (lf 1335435)) (node (lf 1319071) (lf 14630649946) (lf 1319071) (lf 1319071)) (node (lf 5570617411) (lf 6493974571253223391252) (lf 5570617411) (lf 5570617411)) (lf 2056431)) (node (node (lf 42333143932939) (lf 119855693824090) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745452171) (lf 1130506870898262042) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 7231844337501482516506) (lf 13758980235) (lf 13758980235)) (lf 958549)) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 127558584156230) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 127558114082848) (lf 14430134467) (lf 14430134467)) (lf 3277089)) (node (node (lf 981871590588432522) (lf 11677859886) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638710399027) (lf 990895281510252556) (lf 34638710399027) (lf 34638710399027)) (lf 14832836769) (lf 3490133))) (node (node (node (lf 319495) (lf 86870479323166) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 1022431474018287628) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 7674638249566820237332) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941)) (node (node (lf 81604190059559036492267526) (lf 9060728944) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 1022431475360464928) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1044938477978222618) (lf 130306155323589) (lf 130306155323589)) (lf 7986683961)) (node (node (lf 10256777027746147745798) (lf 927828393113272350) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 6789068428839538032652) (lf 12550824083) (lf 12550824083)) (node (lf 5839052823) (lf 7231979464182001549372) (lf 5839052823) (lf 5839052823)) (lf 3506477)) (node (node (lf 1302559) (lf 12482936890) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 990873291411587086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1859779) (lf 3375461))) (node (node (node (lf 1187975) (lf 981896877879017548) (lf 1187975) (lf 1187975)) (node (lf 15503515811) (lf 124809334865934) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 7969849205141493235732) (lf 127008023044291) (lf 127008023044291)) (lf 16040714415)) (node (node (lf 3288473615) (lf 927840484519739420) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 127558583894054) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 6936768493214165762080) (lf 5302181903) (lf 5302181903)) (lf 3514795)) (node (node (lf 2214797333) (lf 95669054717996) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 6936669403027247153164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 127558114394182) (lf 5973385241) (lf 5973385241)) (lf 3473723)) (node (node (lf 4228112411) (lf 119860458373196) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 6493974567954688507918) (lf 69823216705567) (lf 69823216705567)) (lf 13208400242012121219110) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 855771350710796430) (lf 15435874388) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685090993) (lf 990874391325884436) (lf 12685090993) (lf 12685090993)) (lf 909355)) (node (node (lf 5033385995) (lf 981902375571374166) (lf 5033385995) (lf 5033385995)) (node (lf 8560118009301034123428) (lf 1022420479572934678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 7969714098252183502870) (lf 14564335817) (lf 14564335817)) (lf 2023651)) (node (node (lf 1543675923) (lf 14630469660) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 138003474776124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 7969849211738563002400) (lf 14027448521) (lf 14027448521)) (lf 3162391)) (node (node (lf 50031738724379) (lf 837765195719196718) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287270038) (lf 7010555458514021908492) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 6107619359) (lf 3440973))) (node (node (node (lf 1597603) (lf 927828393717252126) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 15301853284) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 7674566191972782178324) (lf 13624729795) (lf 13624729795)) (lf 1859755)) (node (node (lf 81000833945388945089052676) (lf 119855693938778) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 138003474497562) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 1044923084815204378) (lf 14698504387) (lf 14698504387)) (lf 16443547829)) (node (node (lf 83417800140907063963435012) (lf 7896044219945569435678) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 124809335472216) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 990893084097576996) (lf 981902380672499858) (lf 981902380672499858)) (lf 3227941)) (node (node (lf 18143888236565) (lf 113261777895476) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 7969849200743446724620) (lf 34638576050203) (lf 34638576050203)) (lf 1777873) (lf 3211609))) (node (node (node (lf 1368199) (lf 11677319173) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1022398488803180558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 7674674278363839266836) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1957999)) (node (node (lf 113811198713999) (lf 1106046) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915460010125) (lf 127558583844896) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 990899680496353306) (lf 121509793800333) (lf 121509793800333)) (lf 206715971371064)) (node (node (lf 10671562903) (lf 8412679154799943008286) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286613) (lf 7674512144379207122956) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 7969876248729490063420) (lf 135804250415303) (lf 135804250415303)) (lf 3260721)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (node (lf 33539064504365) (lf 6789077437138304417806) (lf 33539064504365) (lf 33539064504365)) (lf 13134604257418382426148) (lf 3506533))) (node (node (node (lf 1187973) (lf 113258623828046) (lf 1187973) (lf 1187973)) (node (lf 2751782949) (lf 1022407285298987028) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 7969930269934786052116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13577312605488510795824)) (node (node (lf 5435957261) (lf 963872580610506780) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 1022431476434206768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 990888685782564896) (lf 131405666967695) (lf 131405666967695)) (lf 3260681)) (node (node (lf 5972959257) (lf 112161729380396) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 990876589812301836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 119311374549144) (lf 3244351)) (node (node (lf 4228112399) (lf 13691240524) (lf 4228112399) (lf 4228112399)) (node (lf 12819325103) (lf 7674566188674247294990) (lf 12819325103) (lf 12819325103)) (lf 128108608413863) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 119861129461846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1548465) (lf 6789095454835348815892) (lf 1548465) (lf 1548465)) (lf 614443)) (node (node (lf 13624254603) (lf 14362386518) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 124809334931478) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 990895282181341206) (lf 1663051) (lf 1663051)) (lf 2056403)) (node (node (lf 10403094675) (lf 917532) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688721) (lf 972881979761164350) (lf 62125695688721) (lf 62125695688721)) (node (lf 941365585509941392) (lf 1044942876427452448) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293463)) (node (node (lf 102815008776339) (lf 113261375242286) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 6936804511016068513804) (lf 1515577) (lf 1515577)) (lf 8523538511) (lf 3244369))) (node (node (node (lf 303109) (lf 981871589245796382) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 138001326563388) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 6493992585651732906004) (lf 1613893) (lf 1613893)) (lf 9224444023323630321834)) (node (node (lf 112711552868493) (lf 125353252077668) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 1022413883174158368) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 6936768489915630878746) (lf 44535388921925) (lf 44535388921925)) (lf 974951)) (node (node (lf 810731505810817156) (lf 7896125284738862252062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482931) (lf 6124958620587021942796) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623764) (lf 7674674288259443916838) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211559)) (node (node (lf 33537051025429) (lf 963869284760207412) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 990910674673270796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 120960776274080) (lf 3440987))) (node (node (node (lf 204805) (lf 12080685108) (lf 204805) (lf 204805)) (node (lf 88859811084653856798556166) (lf 1022405085873045518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 7010609506107596963860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584210991)) (node (node (lf 6420178585566483398790) (lf 927828389891653660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 1022420480512458788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 127558114033690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056411)) (node (node (lf 14429642899) (lf 119857371365406) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025196665124454420) (lf 5903633720499123699724) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068102) (lf 1044953873557159998) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178809)) (node (node (lf 34636831121423) (lf 102263038017594) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685107381) (lf 7969669057857863204878) (lf 12685107381) (lf 12685107381)) (lf 134705812644005) (lf 3424615))) (node (node (node (lf 1253521) (lf 1026933973664432206) (lf 1253521) (lf 1253521)) (node (lf 3825541157) (lf 1022420479438716948) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 5903651740395191353366) (lf 5436416071) (lf 5436416071)) (lf 958515)) (node (node (lf 9731956877) (lf 13690830876) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 1022420481854636088) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 7674674284960909033504) (lf 936862535504150670) (lf 936862535504150670)) (lf 3244301)) (node (node (lf 12416393367) (lf 8043744281021662281772) (lf 12416393367) (lf 12416393367)) (node (lf 12819308711) (lf 6936696424625011425292) (lf 12819308711) (lf 12819308711)) (lf 121510733439179) (lf 3178821)) (node (node (lf 88521357582479) (lf 963883577471844430) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 6936723447322287325198) (lf 12819226783) (lf 12819226783)) (lf 9076870067985174806694) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 98959536390151) (lf 1597573) (lf 1597573)) (node (lf 1297054836503805968) (lf 14362214486) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1515681) (lf 7969687075554907602964) (lf 1515681) (lf 1515681)) (lf 2056429)) (node (node (lf 11476885643) (lf 117656804900950) (lf 11476885643) (lf 11476885643)) (node (lf 12550774955) (lf 1022413882771505178) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 6493974574551758274586) (lf 6107521035) (lf 6107521035)) (lf 1728691)) (node (node (lf 12013723795) (lf 8043555122140730982430) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914660876304) (lf 127558584139844) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5704933443) (lf 7969930276531855818784) (lf 5704933443) (lf 5704933443)) (lf 3522845)) (node (node (lf 120409073901723) (lf 963865986225324078) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515701) (lf 7010609501709550452748) (lf 1515701) (lf 1515701)) (lf 1576329144852725838) (lf 3375445))) (node (node (node (lf 1351813) (lf 10604290078) (lf 1351813) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1022413881831981068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 6936723450620822208532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584194605)) (node (node (lf 918828891447050372) (lf 1089648) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 1130506871300915232) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 7010609509406131847194) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7986798679)) (node (node (lf 98966248267908) (lf 7896134291938117009438) (lf 98966248267908) (lf 98966248267908)) (node (lf 1532083) (lf 990869992742436876) (lf 1532083) (lf 1532083)) (node (lf 5973401671) (lf 990895283926171696) (lf 5973401671) (lf 5973401671)) (lf 3326247)) (node (node (lf 33537319477261) (lf 12080627764) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 6789068429939049660430) (lf 103916399648923) (lf 103916399648923)) (lf 811075) (lf 3277151))) (node (node (node (lf 335897) (lf 102263642112058) (lf 335897) (lf 335897)) (node (lf 11745435815) (lf 1022418280012775438) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 990895282047123476) (lf 118211393167559) (lf 118211393167559)) (lf 8523735087)) (node (node (lf 7600842271574514024582) (lf 86869874556956) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 846767996055027750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 7010501426313609642016) (lf 44535523139655) (lf 44535523139655)) (lf 14093884496544902529086)) (node (node (lf 1677910037) (lf 1035914784170360862) (lf 1677910037) (lf 1677910037)) (node (lf 134702859493557) (lf 1044917586317459468) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 1044953873959813188) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309881)) (node (node (lf 34636696870935) (lf 13690896460) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916332548268) (lf 6936669404126758780942) (lf 103916332548268) (lf 103916332548268)) (lf 8707908163813707907236) (lf 3457387))) (node (node (node (lf 1646745) (lf 117656670355540) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 1022435872601735188) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1044919786011836438) (lf 5973352521) (lf 5973352521)) (lf 679987)) (node (node (lf 10805715085) (lf 113257214492700) (lf 10805715085) (lf 10805715085)) (node (lf 105015105904783) (lf 1130507972691607612) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071970524325265550) (lf 7010609512704666730528) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3260687)) (node (node (lf 14563877013) (lf 981879285223211052) (lf 14563877013) (lf 14563877013)) (node (lf 16577405079) (lf 990879888347234316) (lf 16577405079) (lf 16577405079)) (lf 1126020867820241050) (lf 3293509)) (node (node (lf 105014032031895) (lf 981897976920883278) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819226783) (lf 7674638246268285353998) (lf 12819226783) (lf 12819226783)) (lf 1049465172316979368) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 855771900802187414) (lf 13825458254) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819243169) (lf 6936651393026784149524) (lf 12819243169) (lf 12819243169)) (lf 892971)) (node (node (lf 1812045835) (lf 8926511188) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 1022405086409916438) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 7010483406417541988374) (lf 14027399365) (lf 14027399365)) (lf 2007251)) (node (node (lf 14027202705) (lf 1026938369496236060) (lf 14027202705) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 972880880249536572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 1044938478380875808) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277077)) (node (node (lf 1269787) (lf 98967723868206) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 6936723446222775697420) (lf 16577257623) (lf 16577257623)) (lf 14832845004) (lf 3293511))) (node (node (node (lf 1597579) (lf 1089564) (lf 1597579) (lf 1597579)) (node (lf 1319057) (lf 14630764634) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 6789122476433113088020) (lf 13356277955) (lf 13356277955)) (lf 1958091)) (node (node (lf 24740957921293) (lf 119855828041818) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758563) (lf 1130507970409906202) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 7674566195271317061658) (lf 13893198019) (lf 13893198019)) (lf 958517)) (node (node (lf 1220629) (lf 783713205037154334) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 1022435876628267088) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 6936768495413189017636) (lf 14430134419) (lf 14430134419)) (lf 3326241)) (node (node (lf 981886983952621714) (lf 95665968250926) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399003) (lf 1044938477038698508) (lf 34638710399003) (lf 34638710399003)) (lf 1810641) (lf 3539285))) (node (node (node (lf 581639) (lf 94566926155820) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 124809334849548) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 7969786154746709934100) (lf 918844288368394372) (lf 918844288368394372)) (lf 15906676909)) (node (node (lf 81605370651179753903570950) (lf 1032197) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 1022435873407041568) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 7231979445490303877146) (lf 114912724033677) (lf 114912724033677)) (lf 206716105818200)) (node (node (lf 10256777031044749778950) (lf 10603888670) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1482805) (lf 6936642381429482881036) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 7674701321951836094524) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522861)) (node (node (lf 18144022454295) (lf 102263037788218) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 5682272792713718054926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859747) (lf 3391845))) (node (node (node (lf 1253511) (lf 13691297868) (lf 1253511) (lf 1253511)) (node (lf 15503581351) (lf 127558583697422) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 990896381558767636) (lf 127008023109831) (lf 127008023109831)) (lf 131407076245678)) (node (node (lf 5435957263) (lf 98961684070428) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 1022418282294476848) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 7010555469509138186272) (lf 114912858300615) (lf 114912858300615)) (lf 3178761)) (node (node (lf 3825410069) (lf 98967589650476) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 7010456379322219577356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 1044953874765119568) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3506491)) (node (node (lf 34636696838159) (lf 125358016593996) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 6789122473134578204686) (lf 69823216607263) (lf 69823216607263)) (lf 131407277777095) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 917588) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 1044917586854330388) (lf 12685090977) (lf 12685090977)) (lf 811083)) (node (node (lf 9597722763) (lf 1026938371710943318) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1022425977131155478) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 990879889018322966) (lf 15638077641) (lf 15638077641)) (lf 2023635)) (node (node (lf 1812111379) (lf 119855223881756) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 127555966099516) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 990896382364074016) (lf 14027448465) (lf 14027448465)) (lf 3211543)) (node (node (lf 50031738740763) (lf 102266258800686) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107986675349635222) (lf 7674638245168773726220) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 8523571279) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 86867055984647) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 15435956326) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 7969714097152671875092) (lf 14161600707) (lf 14161600707)) (lf 2056395)) (node (node (lf 81000834017446539126980612) (lf 119855828156506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350181) (lf 127558583795738) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 990882088310046746) (lf 14698504331) (lf 14698504331)) (lf 16443539636)) (node (node (lf 83418980732527781374738436) (lf 837756399626174494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 127558584303704) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 1044936279626022948) (lf 48933972369477) (lf 48933972369477)) (lf 3260709)) (node (node (lf 18143888236557) (lf 12080283700) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 990896381021896716) (lf 32439015923739) (lf 32439015923739)) (lf 14564335777) (lf 3277145))) (node (node (node (lf 1630343) (lf 11678031918) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 1022399588314824718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649892996) (lf 7969822183543728963604) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584211047)) (node (node (lf 113810124955787) (lf 783713199668314140) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812884133) (lf 1022413883442593828) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 990900780007997466) (lf 130306960629901) (lf 130306960629901)) (lf 1040507)) (node (node (lf 14429659287) (lf 963857189192777758) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 7969660049559096819724) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 127558114312252) (lf 119311441649815) (lf 119311441649815)) (lf 3309873)) (node (node (lf 18144022421519) (lf 125356808634426) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 6936651389728249266190) (lf 33539064504349) (lf 33539064504349)) (lf 134706081112293) (lf 3539301))) (node (node (node (lf 1253509) (lf 963883578881130574) (lf 1253509) (lf 1253509)) (node (lf 3288670247) (lf 1022413882368851988) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1044949472692011028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577312605488510795824)) (node (node (lf 3288604689) (lf 12482723868) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510375) (lf 124809335144496) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 1044931881311010848) (lf 113813078204559) (lf 113813078204559)) (lf 3293449)) (node (node (lf 5973155865) (lf 113261241024556) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 1044919785340747788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1794139) (lf 3326271)) (node (node (lf 88521357615255) (lf 963883575726997582) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 7969714093854136991758) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266394310) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1297054836638056472) (lf 981902374967394390) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1548449) (lf 6936669407425293664276) (lf 1548449) (lf 1548449)) (lf 109412288176133264657432618)) (node (node (lf 10403045515) (lf 14362001415) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 127558583762966) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 990896381692985366) (lf 5302231115) (lf 5302231115)) (lf 2056371)) (node (node (lf 12013707411) (lf 1032220) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 124809335259198) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 7674737335355692335136) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 120407194820755) (lf 11677630510) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639465) (lf 7674674273965792755724) (lf 3825639465) (lf 3825639465)) (lf 5839118367) (lf 3260753))) (node (node (node (lf 565253) (lf 1026907585519583262) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 15571116155) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 6936714443421567451156) (lf 55530505150531) (lf 55530505150531)) (lf 1941613)) (node (node (lf 774698310208405636) (lf 125353386295396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 1022418281220735008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 990888685379911706) (lf 44535388872717) (lf 44535388872717)) (lf 974935)) (node (node (lf 83572884127876) (lf 8486421095098641645598) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550840499) (lf 6789041407241773760524) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 1044936279760240678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227943)) (node (node (lf 33537051025421) (lf 119858847760436) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 5682263785514463297550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1859683) (lf 3473755))) (node (node (node (lf 204817) (lf 102263507550266) (lf 204817) (lf 204817)) (node (lf 10847144904496058220550) (lf 1130491476929937422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 7231970434992514236436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735143)) (node (node (lf 7600770206283894702214) (lf 963857187447488540) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 1022431475628900388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 6493992592248802672672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056379)) (node (node (lf 14429708439) (lf 981871588641816606) (lf 14429708439) (lf 14429708439)) (node (lf 103915996995733) (lf 6936651388628737638412) (lf 103915996995733) (lf 103915996995733)) (node (lf 972895731106496662) (lf 7674737355146901635140) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211577)) (node (node (lf 2214846479) (lf 12483280954) (lf 2214846479) (lf 2214846479)) (node (lf 12685107373) (lf 990874390923231246) (lf 12685107373) (lf 12685107373)) (lf 128108474179749) (lf 3457383))) (node (node (node (lf 1384593) (lf 13825515598) (lf 1384593) (lf 1384593)) (node (lf 3825606697) (lf 855765299705135124) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 6936669408524805292054) (lf 5973286983) (lf 5973286983)) (lf 974947)) (node (node (lf 10805715087) (lf 112158642372636) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221927) (lf 1022435875017654328) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 7969822190140798730272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3162383)) (node (node (lf 14563877015) (lf 117659287601196) (lf 14563877015) (lf 14563877015)) (node (lf 12819308695) (lf 7010483400919983849484) (lf 12819308695) (lf 12819308695)) (lf 121510733439131) (lf 3195205)) (node (node (lf 105014166282391) (lf 117661569302606) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325103) (lf 7305658328797149446158) (lf 12819325103) (lf 12819325103)) (lf 128108608659657) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 113258757996572) (lf 1138823) (lf 1138823)) (node (lf 10805829785) (lf 14362329174) (lf 10805829785) (lf 10805829785)) (node (lf 1450145) (lf 990876590349172756) (lf 1450145) (lf 1450145)) (lf 1941707)) (node (node (lf 13624369291) (lf 1026940570734198874) (lf 13624369291) (lf 13624369291)) (node (lf 11611234443) (lf 1022418280818081818) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 6789122479731647971354) (lf 13893214411) (lf 13893214411)) (lf 9224480056518695862450)) (node (node (lf 14161207443) (lf 94568603549726) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 1022431477910601798) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933395) (lf 990906277968871456) (lf 5704933395) (lf 5704933395)) (lf 3178785)) (node (node (lf 120409073868947) (lf 119858445107246) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515689) (lf 7231970430594467725324) (lf 1515689) (lf 1515689)) (lf 1576309353374924830) (lf 3391829))) (node (node (node (lf 1613957) (lf 10603446279) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 846753702403866636) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 7010510426915794632724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 917511) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 1130507970812559392) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 7674692296060883664922) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975)) (node (node (lf 1237015) (lf 8043708244528061857822) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 5682263784414951669772) (lf 1466531) (lf 1466531)) (node (lf 5973401623) (lf 1044953872617635888) (lf 5973401623) (lf 5973401623)) (lf 3391789)) (node (node (lf 33537050976269) (lf 112162668904506) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 6936642382528994508814) (lf 103916399583387) (lf 103916399583387)) (lf 811043) (lf 3318163))) (node (node (node (lf 598041) (lf 927853682350473292) (lf 598041) (lf 598041)) (node (lf 15503532199) (lf 846754801915494414) (lf 15503532199) (lf 15503532199)) (node (lf 127007486189767) (lf 1044938477575569428) (lf 127007486189767) (lf 127007486189767)) (lf 7449731119)) (node (node (lf 1187857) (lf 11543085084) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 1022420480646676518) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 990882088712699936) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 2214797335) (lf 10604118046) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 5903651734897633214476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7969930297422576746566) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 2080595991) (lf 112158642438220) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 7010456380421731205134) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3285391))) (node (node (node (lf 1646761) (lf 119855693643860) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 124809334915092) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 6125039690877872898070) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586)) (node (node (lf 11879456909) (lf 13825064988) (lf 11879456909) (lf 11879456909)) (node (lf 105015105872015) (lf 882808887701962812) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7231970441589584003104) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 12416458905) (lf 125355869110316) (lf 12416458905) (lf 12416458905)) (node (lf 12819259543) (lf 1044923083875680268) (lf 12819259543) (lf 12819259543)) (lf 1126020867820175514) (lf 3342661)) (node (node (lf 105014032031887) (lf 125358150811726) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341489) (lf 7010609502809062080526) (lf 12819341489) (lf 12819341489)) (lf 1049465172316979368) (lf 3408249))))) (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 855771900802187406) (lf 14362001492) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564849) (lf 7010438369321756573716) (lf 1564849) (lf 1564849)) (lf 909411)) (node (node (lf 1812062219) (lf 9060728916) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 1022408384944848918) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 7305631311597431685142) (lf 14564270277) (lf 14564270277)) (lf 2007219)) (node (node (lf 7674638256168252850316) (lf 14362001436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 120958896332860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 7231979448788838760480) (lf 14027448525) (lf 14027448525)) (lf 3293461)) (node (node (lf 32437673631771) (lf 7896044228741662457902) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096216887446) (lf 7010510422517748121612) (lf 855785096216887446) (lf 855785096216887446)) (lf 6107619407) (lf 3342663))) (node (node (node (lf 1335443) (lf 229383) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 6936696429023057936404) (lf 13624713411) (lf 13624713411)) (lf 1958059)) (node (node (lf 42334217805837) (lf 14630821978) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758539) (lf 1022431474957811738) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 7969714100451206758426) (lf 14698537163) (lf 14698537163)) (lf 7852564565)) (node (node (lf 46731190542357) (lf 98966650126366) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 124809335406672) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 7674638258362913259556) (lf 14698569923) (lf 14698569923)) (lf 3178789)) (node (node (lf 981886983952621706) (lf 11677974574) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576115755) (lf 7231979437793722482700) (lf 34638576115755) (lf 34638576115755)) (lf 14832771233) (lf 3359063))) (node (node (node (lf 1171591) (lf 11543814188) (lf 1171591) (lf 1171591)) (node (lf 125906229502117) (lf 138003474382860) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1044931880505704468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906480301)) (node (node (lf 81605370723245044590043142) (lf 1089662) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915728511117) (lf 124809335013408) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 7674701303260138422298) (lf 121510062301325) (lf 121510062301325)) (lf 206716105818168)) (node (node (lf 10256777031044682629126) (lf 86869874999326) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638579237) (lf 7010429357724455305228) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 990896384243122236) (lf 119311441748167) (lf 119311441748167)) (lf 3457327)) (node (node (lf 18144022454287) (lf 117660227125306) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 5903633721598635327502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 64328208785445) (lf 3424613))) (node (node (node (lf 1384583) (lf 112159112544332) (lf 1384583) (lf 1384583)) (node (lf 8486285992611741450374) (lf 1022401787740766228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1044939577087213588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1657386792662171728)) (node (node (lf 2214731789) (lf 12080021532) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 846773493613166640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 7674638256163890004000) (lf 114912858300559) (lf 114912858300559)) (lf 3211529)) (node (node (lf 5972893717) (lf 102266124582956) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 7674539165976971395084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564384969) (lf 3522875)) (node (node (lf 2080563215) (lf 126457528238156) (lf 2080563215) (lf 2080563215)) (node (lf 1432179320012783646) (lf 6936696425724523053070) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 131407277777063) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 18144022470681) (lf 8456634452) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548473) (lf 5903651739295679725588) (lf 1548473) (lf 1548473)) (lf 811051)) (node (node (lf 10403029131) (lf 117656670568534) (lf 10403029131) (lf 10403029131)) (node (lf 3154485291) (lf 1022431474689376278) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1044923084546768918) (lf 15638143177) (lf 15638143177)) (lf 2023603)) (node (node (lf 1812127763) (lf 15301640220) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 127558584074300) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 1044939577892519968) (lf 14027432137) (lf 14027432137)) (lf 3227927)) (node (node (lf 85232590957989897477251090) (lf 112161863598126) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1107989974287171734) (lf 7969786150348663422988) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6107553823) (lf 3178833))) (node (node (node (lf 106501) (lf 963857187447488519) (lf 106501) (lf 106501)) (node (lf 12013838499) (lf 15436071014) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 990879888884105236) (lf 14161633475) (lf 14161633475)) (lf 2056363)) (node (node (lf 81000834017453136398098436) (lf 15301910628) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1022407286104293408) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 6789149501329412243482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 102265185058846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 15571116252) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 990895283120865316) (lf 48933972254741) (lf 48933972254741)) (lf 3309861)) (node (node (lf 33537319477275) (lf 98964502904884) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 1044939576550342668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1777825) (lf 3359067))) (node (node (node (lf 139271) (lf 11677319175) (lf 139271) (lf 139271)) (node (lf 1368103) (lf 1022401787338113038) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 990893083023835156) (lf 1630279) (lf 1630279)) (lf 8523751535)) (node (node (lf 113811198697611) (lf 810734797835190300) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812884109) (lf 1022418281489170468) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 990906277566218266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007707)) (node (node (lf 10671546515) (lf 117658348077086) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 990873291277369356) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1044942878440718398) (lf 118211661586583) (lf 118211661586583)) (lf 3375413)) (node (node (lf 34636831121431) (lf 126456320278586) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 7010438366023221690382) (lf 33539064438813) (lf 33539064438813)) (lf 130307766132933) (lf 3359079))) (node (node (node (lf 1384581) (lf 963883579015348302) (lf 1384581) (lf 1384581)) (node (lf 3825541159) (lf 1022418280415428628) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1044953870738587668) (lf 1646665) (lf 1646665)) (lf 1657386792661942320)) (node (node (lf 5436088337) (lf 102263037575196) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155307) (lf 127558583975984) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 6936804522011184791584) (lf 131405532684431) (lf 131405532684431)) (lf 3326217)) (node (node (lf 10268893333) (lf 11543412780) (lf 10268893333) (lf 10268893333)) (node (lf 12416606375) (lf 6493974566855176880140) (lf 12416606375) (lf 12416606375)) (lf 6107586635) (lf 3350935)) (node (node (lf 88521357615247) (lf 13825114190) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564847) (lf 990879888481452046) (lf 1564847) (lf 1564847)) (lf 9076870068535266394278) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1297054836638056464) (lf 125358687682646) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12416589985) (lf 7010456383720266088468) (lf 12416589985) (lf 12416589985)) (lf 1958125)) (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 1022405086678351898) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 990900779739562006) (lf 6107537483) (lf 6107537483)) (lf 1859795)) (node (node (lf 14161191059) (lf 7600833264370896437278) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 127558584090686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 7969885240535582031904) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 102815008776331) (lf 95665968021550) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639449) (lf 7969822179145682452492) (lf 3825639449) (lf 3825639449)) (lf 8523538463) (lf 3293521))) (node (node (node (lf 1155205) (lf 86870479208478) (lf 1155205) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 1022398488668962828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 990882087907393556) (lf 55531042054213) (lf 55531042054213)) (lf 7584194661)) (node (node (lf 918813498284261508) (lf 15435874309) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238057828838834188) (lf 846764697520144416) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 7010591495007622332442) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523800679)) (node (node (lf 810731505810817156) (lf 112160789856286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 6936615359831718608908) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 7674674293757002055728) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 18143888187405) (lf 126455917625396) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 5903624714399380570126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 827491) (lf 3490139))) (node (node (node (lf 335889) (lf 12483338298) (lf 335889) (lf 335889)) (node (lf 10847144907794593103878) (lf 1022407284896333838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 7674692292762348781588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927727)) (node (node (lf 7600842263877932630150) (lf 981871586225405980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707709976289488486540) (lf 124809335046180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 6789140497428692369440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800639)) (node (node (lf 7895918115861830975622) (lf 125354929586206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 7010438364923710062604) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 1044943978355015748) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227961)) (node (node (lf 4228128799) (lf 7896134317226884448332) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 1044917586451677198) (lf 103916399665325) (lf 103916399665325)) (lf 9003074085041039229124) (lf 3391851))) (node (node (node (lf 1646737) (lf 113258624172110) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 1022431474555158548) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 7010456384819777716246) (lf 5436416069) (lf 5436416069)) (lf 974899)) (node (node (lf 11879456911) (lf 963883575726948380) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 127558584041528) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 990893083829141536) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3211535)) (node (node (lf 10805780629) (lf 963864886713696300) (lf 10805780629) (lf 10805780629)) (node (lf 12416508055) (lf 7674566187574735667212) (lf 12416508055) (lf 12416508055)) (lf 121510733373595) (lf 3227973)) (node (node (lf 105014166282383) (lf 963883578411368526) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 7969741115451901263886) (lf 12819325087) (lf 12819325087)) (lf 128108541542600) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 117656804573212) (lf 1204359) (lf 1204359)) (node (lf 10805829785) (lf 125358956118106) (lf 10805829785) (lf 10805829785)) (node (lf 855787295642878112) (lf 1044919785877618708) (lf 855787295642878112) (lf 855787295642878112)) (lf 1941675)) (node (node (lf 1155085) (lf 1026940570868416602) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 846761398985261082) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 6936696432321592819738) (lf 13758980291) (lf 13758980291)) (lf 2007157)) (node (node (lf 12013756563) (lf 774706005782396958) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1022435875957178438) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 990910676015448096) (lf 6107619411) (lf 6107619411)) (lf 3211553)) (node (node (lf 120409073868939) (lf 125356003328046) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515673) (lf 7674692288364302270476) (lf 1515673) (lf 1515673)) (lf 14832836817) (lf 3424597))) (node (node (node (lf 122887) (lf 10604306462) (lf 122887) (lf 122887)) (node (lf 125905692565667) (lf 1022420478901846028) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 6936768486617095995412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693613)) (node (node (lf 1171471) (lf 1106032) (lf 1171471) (lf 1171471)) (node (lf 103915460059277) (lf 1022424878290599968) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 7969840201240773361690) (lf 121509793849485) (lf 121509793849485)) (lf 2023655)) (node (node (lf 10256524826167014998022) (lf 927828392173748254) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 5903624713299868942348) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 990895284463042616) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 10477894764999764770828) (lf 7896134307331279798330) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150620029098) (lf 7010429358823966933006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876195) (lf 3342687))) (node (node (node (lf 598057) (lf 112155823800327) (lf 598057) (lf 598057)) (node (lf 11745419427) (lf 1022431474152505358) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 7231979442191768993812) (lf 118211393151171) (lf 118211393151171)) (lf 16040911055)) (node (node (lf 1140973581) (lf 11677319196) (lf 1140973581) (lf 1140973581)) (node (lf 34637904994343) (lf 1022431475763118118) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 6789149504627947126816) (lf 44535523106831) (lf 44535523106831)) (lf 3195139)) (node (node (lf 3825410071) (lf 86869875228702) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 6493947545257412608012) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 990906280519008326) (lf 5973401685) (lf 5973401685)) (lf 3391803)) (node (node (lf 34636696870927) (lf 117661435084876) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576082975) (lf 6051252710184853962766) (lf 34638576082975) (lf 34638576082975)) (lf 1892455) (lf 3375473))) (node (node (node (lf 7379454317793767374980) (lf 8926396500) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 138003474448404) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 6493974572352735019030) (lf 14027399367) (lf 14027399367)) (lf 2023669)) (node (node (lf 14026940557) (lf 113258154016796) (lf 14026940557) (lf 14026940557)) (node (lf 131404458745999) (lf 891816086956720188) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 7674692299359418548256) (lf 62127843434573) (lf 62127843434573)) (lf 3326223)) (node (node (lf 14563942553) (lf 126455380754476) (lf 14563942553) (lf 14563942553)) (node (lf 12013854871) (lf 6493992581253686394892) (lf 12013854871) (lf 12013854871)) (lf 9224362949183415074970) (lf 3162439)) (node (node (lf 105014031999119) (lf 126457662455886) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 990900779202691086) (lf 1564861) (lf 1564861)) (lf 128108541313192) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p23170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1342364469809a11a2233c04d08cd092e01d824a8afb1b4c2be457b8da615ea1e3c6d5078d160636985808af31b4c2bc40bb806e02ea05bc037016d08c62e282308863170c2184139807204e209ac0390269035e02380d681b7011c06d45f38b8217ca6ccc0391b31055e024815681b3011c06c40d3808e034a06ac04701a902e601b80b8817b00dc05e4137807204da09dc039027517662df85d88be317042f845ef8b8217ba2f6c5c10bd9092601d8248849b00ec1264447807a111a222c03d0889112e01e844a889300f4224444d807a11321dfc6d5077d0f0636a83c087871b541e143c58daa0f122edc5bf0bb517762df85dc9cdb011c73647b780961eda36ec6dd002539de06980971ceb0264319442d88d6170c216869c9ce718ac15382a50d3a39c62918525005912be21784af004214aa737c6550bc539b607c84e705dd1396272842b08d10bbe04c80d485db0bbc17683889cd70a841fa83069cd3011c02583049ccf399c2c98599129d399e4a08e658b2e27d2731c33b07ee37ea730c6cf0d9a289272fc04d0aa939762e2862b049a0b5272dc6b70d72286272cc65b0caa2682632cbad18ca06dc6864e578902121c2184e53835606dc5b547678ece1dc47294e55901a1f0a3a0c7e70e8135ce64d8c2303622dba657c2931ae530e66578c390356337a633cc67175e06dc6874d0798be341c0db8ba696e72d8c5b981b1193d2d8e0d581b716c5394e40b8df89ca306dc4124e4f97ca0d345db4d9b9b3619f2726c26b15c5392e1f483888f931f9c3e44e498caa17823cac2190f2a1f7439146e98ff21ba40304e478f32084c3b787249c63018471882369c6f05cc03f42f185e2099a3d4c7a90e17201c385417d82fa38da3f7c80b0fde19f271fc2130e1f38fc387470390121c0a722c721043536fe08581408de336fc3784e438092012c1c847f190021fc433e4e418e3a1bd640386f49c7f1fe43904e2f9c7e38bc5094e3f8b1238f62c989f89c7720243784e3982fe38de080807e9c6b0124025838c9c67040c03f479b8f3614ca718c00d0dcd1bae03086eb0f591cae3fc872a834f03e403f41a5834e00840d24e2f8b1a27d2716c521085a119a715c391071204640b981569c53041403f47d58ee21d9a36dc7e70fa919de36686db0cee0eba713c669061a0c0a712c0f701a9388e1508de69c4311442f04e1f98ca06e46864dcf8676373a70ec49d099d386e244807e8e2f201c38b4e198e46385e37580609c2b1c843abc7f90ead1d6e3de875a9c2717ac2fe47db8fb618526f7c6d50d360d041a18def0b013846293802c9c1f0cec6ec4e0d894618ca705c0d109ed1ebe40787ae9acf1b540cf84ad1ace1b54153819f0789382623285f89ae31b546b84e078232068a702c2a7032e380e1fb8de49b9b1b5419d8dcc9c030fb46b6c6d51ad937fe0aa82049bfb1b042ad4dd78daa375a6fdc6c102aa0e422acc1550aab15643468554895312a4252802c9bf31b3435b86550db537de2e0865f08ca1af42f94df584fa09dc2ec47b78b82171413347438f1a1f043a146e38dc61eda3d8c80b0f6137ce2568dee9be302740ce8def895600b26c1c6d50676360a251c4a3093e00b26f6c029034537ae3e988129bd3170c2e2802c9bcf0fa46f2c6d506760f1a6f1c63b09fe125405384b89bc320343ef4ddf8c9e377636686da9bb7034415083f9060d36b62df86451b59376636081550715375e0cd8d689bab1a6c2ad47d390021f4a173c29305cd374e147830f05cd1f5e3eb86149ba318543da87e70fb5373e31386231b0537361fb83be9b97148436081550ab537262d182089b8f06140f683b30792107a3a3c7e70e8d371606d80d9004201cc0ab46eb8fba1baa6e1c33f0d3a04741c5436d884a11a217ac04b0bce0bd41334363807609dc115824c858f0d8c343836c816b00dc16380b49b83058c086812b042a1c0c6dfc8090e3d0646290857a831f0644005818e822f039c1084115822e045434e4dbd866a0efa6ddc6c102ad36e6199838a8bf31afc2fc4d1b8d1e1a6c2a94d179b72345c2398d1a99db33b413a8cf89b7311d423d8d149b6f08ac12582490d560d9a6dac22b049536ce026842b093a119a6d8c27904ee0b4a6d7c47d08fe133a6d6c6d5053618ca6d5c04b04f601fa099c113026536a613a83989b4f044c0bc81329b4b0134241807e9b4700dc6d0c11306ba04ca394c63f016e191c169463f806e02d2006c8090e5100060068001046e18fc11d477f900e1dfa6cfc50f00fd3676246807e9b371fc440087609b33044409c4d7d8da635f26cbc66309f536560ca8199005935ae29086d31ad6160425584688ebb203c3ae4259867a0e7412c8388843b08740a582089b2705541054d678d3616026a2cd670b01350e6a18b9b096a35126bac6411ae936461ec841e9b1f05542ab4d8d866a0daa2ebc5bf0bad362e360869c8aff1b4c250857e9b131b341f18187079e0a441d94d87831a0eda6c2c33b0d39360e1f483be9b0311040164d7f8da614846bec4a70af135ee3698d6a9af31b5419d83be9aef20443afc80b0ebd35d605382b69ae70cb41d74d7186760a841df4d6f891217fa3c7c6f5100e1e3a6b6c33b078135ae2538d698a4216023ebc80b0fad2036407880c9acf149c294802c8bf3170433082650be517de2fb807d0bf1) (ReplayFast.packedGroup 6 0x3c0a7aec34d046d3d6e23584671b663bb27acc11902ae07ec35f833d04c60e2208dc11d02361a727abc08d01e618fc05b8f2501a63d5624e86631dad3d4e330830289af068417480d289a305d42a68156825f042c09744cd89ae187426844bf899a12fc3194e4781de391c2824f5186820a941e24f4f82ee04d27a6c70b0e6204fc12881c305ba034a2e7c02f01d61b82261c5cf0986111a2f4c5e90a9611aa7a5c10d035604b27a4c35d026d1c5635585dc89f31e1c38a44f389e613e27a3c6170c4a135276bc6471dad375636081551baa37ea264c6bf0cc209942f744bd8c3a18c4169438f897a13243194387871e1a3c1c34f4590d6163443e4f43823e023c1dd81a89e83047c34e4f3f8cbe1afc2f74f3d821604b279dc3330d3908be117824c9e73174c126400b8256002c0544f37822604d279ac37b06e21a72799c5d508913cc608681b102593cbe04780b69e5b026c0d14f2b84763ca612a87310e4d1c1e39787069e4f0cfc0164f25811a03cc06a4677901a1d7433b4f238d321a2c1c646798da219d43ed8763102a19da33ac6750cf23c866ee8d77075d3c7e25385809e3b09fc1264f1b8502092a70dc03d1c35004670b80610e221e1c0a1801108a53c662ea844c9e2f1efc3634f158dda1fea789c10f027d3c4607180e119cd3c3e04380c49e1b03bc0728be29e171afc2f94f0988f62ca2783c22704a93c1635186a5135d3c0e73885569e031adc6fc8deb05e13bfe34d85569ad711f46b54efd8f7e204a77dc227046d3be6161824a9def2a041a78ad89deb1b5419d8d8a9de705ec09d4ef185360f0a777c65f04c617ca776c65f0c653bae04781a29dd307645f44ee786760fa41e04ee584ca0e42771c11902ad030614780c09dc301cc09a4edf8466172a76ec65f0d7a11942f64eb387aa3aca76dc6b30fe11fde1ef82930fed3b6614b83069daf0a5c3194ed588360e2a769c3351ce636f23cbc74d0f2d3b4635e869c9d9f141c24e8ea78cbe3a9a766c6ab0bad3b2e046802c85d30fac17445318abe14c2764c413060d197615383c285d30a8475240c1818219741744e199c320842763c63105ad3b164dc83cd13a13b0e03b84469d8311840164ebf866a0d9a75ec2cd0c653aee1238eb98c8a177275bc29107653ad633186329d670a6c1df4eb1866a1a72757c09701b53ab614d8ea49d57024431f4ea98aa6167c2784dc189423702753c46509e13a961e98dbc9d4710a42224e7f87d639fa750c6a90fe11dc63b887929d3f1f242e44e9d8aba1b1274dc22f04913a6621284669d2f123c2f64e958be617b413e86009d2701ec2908d7b08b6159c2a985551d2304646dd4e8f889e13c23ffc7ff1d1b1b14745c7a70ff53a261c983649d0f02540694e858d421b1a741c2890bfd3a063a686e69cff0a841df4e7d812a036a73dc115026d0c66373874d063136de31e8db69cef09bc3fa46f78dbe1bda737c70b0dc1397604a80d49c9304640d04e2b8a0e12742784e2186460c8403f43b7865a0eda6e9c5c91b8f14c43d187ca9b8b03e406c4dc18b0615e2192c327064a01fa18dc6e70e9a0c6a6dfc5210af136de21c85c89b430a4c1db4d8f850e17fa6c3c0f701b113ce31284f29ad710942354d458abe1b12657c6d11b8d2d8e0238e76901f16fc72e480b9c8638aa404c1ab1b81201e3698d44900300ec6db4729806e1ca23ffc6bb1c411fe60268d6a8fef1b446c347f58b7239ba3f9c6c11b1d1fb60dc8b628fcf1b4465747e5808236fa178c5b91c910a1602582f082fb0a140be47dd8ca6374a3e7c0491b891f160bc8da0843b0fc410e43b38da20eca2e4c5b70b9104ae018812a8bc316e42f04239806608e211dc033047508de0198236887b00d421e443b806a10ea21fc035087d02b601780ac815300bc05440ab805e02aa057c02f015d050e0208142828301040a041478082051a0a2c041028904fe020813e825f00c409740c3807e030a062c03f0189031e01f80c684a7010c129425580860952128c04304a1095e0218256825b00c40964455808a115222bc04508ad114e022845288b3011422c473d90161cf23c4c80b0f111e76405879c8f83202c3e246ed901e1bb23d3c80f0f9d1e0e40787a68ef31f743bc47378fba1cda396c7dd0e591d2e3ee874a8df71f7437d47818fba1e0a3bbc7f90eed1cd63fc87348ee31fe43c047458ee21d1238dc7710e351e8e3e087a28f1b1f043c647198f821c623edc7e70fb51f1e3f387e48f7f20043ff475190021d423cfc8010f3d1ef640087c68edf1dbc3df477d8ede1df23ccc76f0f311e1e3b787868e9b1ef43a647398f7a1ce2397c7bd0e5d1b7e40486de8eeb20243ba46dd900e1b723b4c8070ed11cc640387308cfb1fdc33e47d98fea19f2377c7f30cf91bb63f6867c8c2b1f6430a40618dde0182373c6ed00c11b9637380608dc31b9403040138dc2004a36fc6df002539e632685e38b72178a1d7c6d1075d0ede36883b687631b441d843b58da20ed22b8c6cf0ae1172e2db85ca89cb013427242ef808e0bba72bc5c31cad38960238e249c5b01347164dbb809236ea17ac27905e902d607e80b49beb16fc6fa436d809a0db26edc6631bb535a63698d6883231b4c0c84dbd8daa36f26dac2771b69369e01c8da6826700e40994da382f2368a133c04b04cd11ae026846a88db)) (q (ReplayFast.packedGroup 6 0x18ca838c0ff20e1426e19b802c9ef3201c758c19d005938ce0b88e32942b1b5475849fb81ee2d8a25bc495096d27de1998f7892ab11fc2344309861225444a1858712a90c2618489f70b1e2852184c5950b1627ea180c3090c4e0c02844d089099d4266204838aa12f03d472e50958d1a0e2a759c33b1d65424e1cd8db8a1231a1c1c5508f879a0ec2846c33b082a39fa845c0fb0c7f023c31f47ff8d76157c3ff50898c8e18fc266508788ee108426e90449e7b056c79e4db389e635ac82c8db30cbe13da05cc4c501714216233903f08d53d060908f40a107020c06f80aaa103137482a507f8e22050a83ec22704a141ee01a84771c2d41e6240807ea06f021c81b5077808a391283ac47f09d2119a839c78700c141c626280b69ff303fc7fc506f8356071410942db869a406a168c2d10c3e0b6a27cc4f908ad41b626e84529ed7009c133833f1ed541ae0f78f568e1f1c3c10c444989121122834c48308d5419e29e85649f7309247dc824ca0cb121c2b55063899602da830c18120bf123c2b5505d81f602da82dc0fb0c7d4166212847d0889415e04280aaa0ab11cc2294e3f82ba071471f8140a0a71d6c389505183da3b8a827c11b02ad41361be83830d39412e38f821aa093023407980b6a08f07e446b50458a86114a821c2831b49210e2bc809d03412106421884100fd405e0899016a083005c00f807e802b005400e807e822b045409a400b9c76002a213c427088d40fe32f85ee9e97058c7a5503d8122024c319503b89c207540624f3389123cca81cc2e501853eae13b8faaa06f137c062503583b23c3a096c031025940ce0f98f56a06307f4743502f810612d405648d782ea3b8a469c8d311ae163446d478381e618fa273c4e709d618ca2a2c6b50a2e1a8c36487fb0f061512816c10d069a04aa815c2af015940a6015846104cd409e03c807b0bd617fa812c5d306c5408e02190218dce407e3ad8398a03b1ce412a501b84e60e6280cc02501ad405e0bd8134a02b099c01180d2a02709ac113823a800b1e0470b800508a53eb60768fac9b3b04146ce4b3d806a11e470b48d1810e030a1afc35f15691fb63f68b3d035e2d12466c8db11a20f8446650118a7e2a526d8c7c10fa12bce6d88285071529be04a8de894d729ac5678af3069e29ba807c0e114bd403653481671589402e0ad810b027d4026345869903ee07cc1c84e4d9c9a2b62007c00f046d401e1a78efa94f705ac0b18a7a825b385c382812ca00b03cc04680d29fc305a408781c51fc208427fdc5bf0b8a3fec1265003807600dc16c4fff8c561a642df85c50d060b5c1698fc51ffd2a7657981af15393c762df85c51e39400609a83669ffb3ff41b34fff86ce09327fec38b14e705bc088813494d73ff4539834914d53ff61a5834d15a53fee03c824302753fe626380b69c63089c7184a679ff206e40d78a669ff329cc0d58aa09fef039c0778a4280171c0c0054a3f8996112a51bca37147e06dc5394a37837228da7fac01d00c602da4f6c68b0d2e154c310862909e229a45618ac1158a2afc4f64ff386ba3f1a7f8cfdf02693fbe04680d6946f06ec51b4fed95de09b45714feb958606ac5534fe985c229927f3c6371ebd27b626e853b13d93f960bb813a8f5305043d485649fc7044c09c4fe18e3a1c2c09f4fc78b7e17147e34fdf804202da7eec15d02813f6e022804115193f6634586970aad3f5e06484f69fab0a0c16a4dd38c7a10e46e94abf957e14bc5624fd38b7e170c2244fd1898212142234e358d161a6471a4fc580723f127e7cad915020d3457b4ab582f204ea145c25b0515239655a88e49f5b1ba47d64fcd9d020c5a7e5c36306053f260cc81951bd13f1e140824c956b2ad4557834d14d13f16089808f1bd13f0e3278fc18d623772709c4831c251bae37585648ee31dc42824fbf8dce1d6c6d44fbd8c2e187c18347ad8f021eb27ddc3631f563ee632285d69c030f4c7004fb782ea15347dac4810ad5384e13e8e129f6710942244fb1894e13da7d7c54f0aa21a727d6c72104313eae11582489f530cec35f838a9f4f0d0415283be9f4b2a7c51e81b1035a29c455b8177026d3e8e2ee82830bad3e8632382d89f3f1a842e44f9d81ea3a1a7cdc049008e082a7ccc3ed1f2b066c6f78f949c2318c41528e110af13e5e25085830af93e560cd8f93078d37be34d8dee9f2718c415282a7100d3b4e35e8ed29f2305c40ab4f8f8bc21b14227855d0aa53e3622784fd09e11ffe32885b90ffd37be2c084ad1bdd3e2e29085529f13119435e85529f0f098c1c64e458dd239126ebcdd7033618c41e34f85811e0f0a7c1c2630059361636a8d849f03204c3df86c49eff12846b44f7d85360f546c14f7b8d56091c7bcc3d906c93dde13383889ecb3d9436243af9bba182c1d74f758d8e1efc3f143ad8c1e0eb43f74f739dfa37723dac7c90f693dc62e484b70f1a1f2a226c48908991fa63c687e89edf0a441d74f6d861a19a27b5c6bf0d393d7e32786b11ebe3772193c2d305b20c9c05b4e1d8a0e3872744c81510261f243df85cb0d8e08cc7444f619ec220527b4c3351b1a0d940bc81349ecf1f043f04f179e2e204a7b2c7c10ff93a7e74f88029dbf1f2476f47eb8e8a1faa7b1c2db05ae08f414e802c9ec31f1c3344ed38daa3b4a7afcde10ccd052601380210292) (q (ReplayFast.packedGroup 6 0x2042303c60f0c0d45ce1048205012a035a8b8c5570aaa148c23451358ebe44d28b7c49d09a545b60de8b5ca2d704f41c985449e2b1ad478a8d44a1d700f401d85dc8bb343ac2ec4dc78d4610e46e39130a2d303d45b15121895a02ea685c51722412eae5d58d0b036e318a8b3d0d704be37c28b2c1530a4a048a8b1c6bf07113b6e2dc8edaa2c31a2c19d83f71c06065c72181931bd139ce3608e72a07b40f405d515f8c521a72895c19b1f2d0ce62c1912a866f0cdc19c4e278cbe17b2130c2611c4d45760ab838aa2b706c45bd50f38cc613da1fcc50721e50f0e15083f9078545660b28532a2af1b142968f488f5f1d743d78519031644ca8aac04b009a17ca16ac63105a91cde12887370e21454e3268668a2a31aac50a514f8456099a8a6c64d0d66178a8a5c6450bb545267208212a28f1e4c3bb843ca28b1acc36347258ede1c9235dc5b90d75004e39c8012a287129c2be44b789fe12da8a0cf41034144fe2538e0aa1eb1a9c31c90f51b6d44f61fd8ee4a2771acc2f0513990020b1a89bc5210d3944d60c283b49a8b1a8c6a251338ae2184c1d950e58d464392298c5170a61448e3519122a2531944894513188723d22897c08f035144b6132838899fb41842d94c5599fa06dc62a4d458d6a351271fc7eb0cd91f360778e3e8e8b01ec03c86008c1718ec2e587cd0f7a1d143f182b30c1619a2895cf9706263652894c4ff0ccd3d9e3288637087213fc7a48f670ccd449e7f18a7304091aee35d87f0a24b093c1c98388a24716e435990d2a243157c299511f97e2079c647511d8c3a18c416c5103893a440a88dc03b006e0b4288cc187031a242a2ecc7152226176288bc025005206825fcc1d517f14456214911389121112888c6390c6e2792887c507093a1352320c0a70c820ad2886cc5b174606dc6814c8b8abe28725f6cc8b03ce2fb2885cbe703ce320a884c1bd1a05441e5f781e7191932060e881d517992f2e5e58c8103ce2f925e5c1d103aa2f2a882c1791e6d2f260ea8bc8a207141c27b4f939f2637bc1e24d818d563602880c51921f533de65c8cf7035a2e6287fc1b903762d4287ec6370b9543ee24b8570a1f340f405b50f7837206ec5a150f59ece19a2879c49d1c1543c607e80bca1df185c31284ce8f6b1a9c31b85190872125c2e487b50ae143b632986689b03190c2eb8d810bb143ae120802ca1d30fd46b84ded804a37b2873c0610f321412872c6b50abe1b22871c17b026d4386026846300593ed613d82669d2f15ac7da8e969ba337442b850df86060c043318e5ca1bb05d40ab4f5384ca3d4a772c6bf1dc9436e03b8468a1b30b5c82483008a5701240238208885f10bc29549b38abe26ca86bc3031c4a0c2a1a0c341214e0f1a7d1cfa30bfe175a6facdf504cd4356359864d0bc63a2c36350d38d9e14643f74d6f9bea17646b785dc8fff1a8c3ff50d19f2637bc1e350cf81a2081a6c0c2411b01400619d8e230a42067c293880b04be00b2705c6631c153c6e04780ba9dbf1a8431b8f611f860c3440a8edf05a5363619a90010226363478d8366a0030cd47b4824b00f20a0480050cd84ca42ec1c883890052432e0b981569c4f198471350c9854236f2863c0c909e537ce088815686731a6c19c8df30b0143162bd857d0a52367e256802c8a23098c11843138a4e12ac2bc43118a22367a175cf611f860c441898815218a1d1c021803f05d543167e188150f923d2440987bf1ec21ac478b86c502da2cf43ac8da89ea3429c7a84f179e2e3f0a861c2890c013d8632786371ec23f0a860c66104ca389a85fc5210fe542f614d8d78a17717e426490b98906119a854c5211b81429e011802703453dd67ba86689f0b008c14c8326812302ec0488f849dfb3bf47e14f6f865a0f2c7b74caf83f632ba001c475000541be139901e9c230a9c7084fff8c323ffa002c045000939ce36a8e72885b0134216501b88f6429a71fc10f1c7d3dae0ae901a8ceb1edc7b545458abe1512308c15d20dd05260368148875b18441d646078c0e19d2407c619101d20260188808900309dc400414382c2050a719c0491c6527de1cd89f6a05b0594816503781ca40da815c0e9205540ee072903aa05f0394817500784d6401a7aec2731eb93a163598e849f3f0a0c85444c3891a130a79cc2831e713bee1358efa9e9318dc7cf4f1182f23d222f4c48f0bd13bbe35f8eee9df309fc77c4f0d81ca3c4273bc0f11e191ade35b8e768feb1adc3fa47e582b61f92178c6b705e10a1613c82848f8b00e43e247ad81e61eb23c1c08d0f0542de0bb8f369f6711f47d94fef81e63fba85ac4871fa53aee3558eba9d3311f474c44e588fe13921b6c47d06d936d601d8db4a167198c068830aa1370ce484d4c49836e3122301c6030c0a3c827bdc33307363dea858c27f049141fe24682870c010d7e0bc835ea0db11ec07886e086bf0d7c08a41438a7e043c0a147ad811a3c9433180d28acb198c74340118a7600443d68564802314ec8364003808a14fc0088005000641fa766c2491d9a092a857c22704713e0e0258f82a15b13840f380c6a157187427b4f1989123c62854c5d50499429e2708504a14b05b437450a381fa18fa850c0f71d0d427e313863109f5427607f84c71e5d1d2e30b862705a51c8e3a58722817303fc05c4d9d850e367204ec09d0136) (ReplayFast.packedGroup 6 0x37d4514868712fa271a514c5891395276e342867f14e604d42b485569107196c8d3417d82fa220c4ca496fa41a3c02441c67f1452270c1f082930cb622c41a2869f05d628320bec6cd116216dc34f86870d0a19fc17489c307360fbc7b18db90712282c90186550fa21f4c3e087e302fa28246e08a7313b618f48e785c904660b1c1ec896f05221f5c2598667141905f644188810b1a16442c489ef02fa2512903d2071bf1483e7808df9241b113c40985530f7e3a720bec17d140d407e09f901f0e2547464fa889323a23c7a8e1d1c313b5482e6db8936a413117c2785207a24a204a902c6850cfe154a892c7bf0fa622c4343867f0fea44947424e159c2a0e62901c24f04ca1fd4505520187be0eca8fac0fd1e5d471623291c11d4e3bbc0a984a889db18c4276830a87af0a6c1eb8dcc8eb31a1433f855a8cdb1cb43ac44bb8a0612ec074866ca35b1a1c4be4e958cbe1aac342867f1f1211942b38e949d83197c13184f709e20334760518d8d3e1a148c651398d0a3702888c3f121253db689f85a51af93d8e1cd83ef1d1b1a1c33f912c995f3b947db85f894530fa489c4a2787a60f02049c0930b0115fe2c1857e943f093c8cc49cda38a154a4cfc6b31d1a1fd24bec39b233d22c635588b112ae37d44e68a2b0d0e1a1433f83f1073646648498dd9049e285c2c48a1f0b2627f42538d7d1e3e28a4327897d05260f847e1881510221d1c3af82e7061a32ba4bec9fd12ae47d44cf48b18d5628ac4588591143d22c63558df5139a0e6c901899f1456196c34292011b82129c2c0857907c6243c0e188b1115e1a1c33f8a291f8644448d6881512fa1b6c7b1838d049e453451391e30b2e285a7b1c3d9222e04640d08095011e3db47b186170b4a13da7b6cfc3102a1f1c7b652038d0a48046e084a70b02070c3558df50d061a0433f866307de424c08c81a10136025404e8307063e1922900c6ab13fa166451551ff92460c3c48e51fd81e21b8a724c0951c9147ee240846aa3f302540d051f7894e47828fac5a51c1547ce0948d0aa337052c1cf838a9bf703447058d970a1611aa2acc5a1217d05f60aa86c10cc603441fd8d930412466c6fd825f04b647cc78185590aae026c22d869b060e05f41c551f382fe01fc240848b09e537ee1fd8dd51bf642cc22f82a31e4d466e0688663020604048cd51f18a16116c27951ef8046009c0d44e3184d638c2061c083018547b634e8f410aea06a2468c2c11f5518460e680e10c2239044684e9f9d3e3a128f5c1770265004623a80109d6b0a8475a51e98c9a1782049c09301751d8e3e38762a2fb1a648be5109836e44221a0c2a50681406e072901aa15b0394856414980ca0522768c6d31da145462df9150a30b0fbc8c251618c564582288c33d0a213a263508e88a04700cc81151cb863e472a8f3c0750c011ee63d987b90fe21f5430783b4a3cb25747a48956a3c714842538d7f1f12167c75351e181a2365a8efcf671455470635e91c0a3bb032408351db8c9e199a8ecc63912d51ea60b087a8a11f062c84751d784563e7a8eac6d10cb60a4c3ed51d38d421b128e8c4611b29473e350863d0b95473625987daa3970a5c16943f381a20fcc18f8ed98cc63b628e4c5971425433e11190cea38f26d41ec8978a38b113c17851c389fe27ba87dc18b21f54706232855aa37f1af433085eea37b0ae41628632a377080c10283f31fdd030618780c0899f190c25184cf0059433e1f990cea373164c4e044cf8882133a8dbc3d1051e0c3c32045d98d561762768c5c11da13d2635184391e9146d687085f29a171a8c68551b380e60ca27b4c33506d6044c7b451b188be10c2100c049008e0802309c6131f853b462908ed0a2af455c7e151af804e06827b2c0a7042f04a45a34215842a015410b4261853e09827a4cf651e9137be7f1813906860f02589c5170abe2c4c3f84db78d4636da6ebc19b1bde375a78ac6a30a2e3c528d6c3e31b1246ae6bb8fc29c4f1afc713505d811e41726fac3e91be946a61f08fc2a34f0f946ee4f6f87c63dba3cdc6b50f3546963df8d449e430f8432d82931e41468e2908ef4a34302740d0479b8d46145c2af86ed0f35467e1f88dd8a2af16dc35886cd0d46205440987c90f7e455c3f8519d81a2198c8cdce0b0c620c1a8ccc33307360e226cdc1d517f9184e408875f1edd0d4628c81290d460cb40c583cd06a215c4309860d1b360ed28cbc0d10411465631382d6a327097c1c451918d363c9c25585809beb3ab419d913907a60e6c1748ea50cfe1afc7d383c11b1a187c1b38df514e60e1a8c7c4410861367e1898d9f0af1463674e8f88a3170c7c16b8f251db146261f0867ca2ef43a47d38266a2733df419d83d30736424c1c48a732271457603c839d22b93efe14983b48fb31aac8bb83688dc709d47df4351865a1a8c3d987b90dc61e7c3a887d50a660d441da86c30c1e1f628c3c2d10c8a09328c2c297063e3d4a8c1c55f1aa5460607a80d4a2ff09e4194517d8d0616fc6da83649e4f0cf4793517b8c6212ac25690030059176687585d8a2f306ac62c4e03807600e41b546798cb2125433c4df382de37ca153c0bb1e360a9c7014e559f8639548985177848a09041334d9387f6364a1d7c6cd075d19f632d8ddc8c0f09dc13343af8c0e19f43f887d510260eba8bacdf92246)))) (q (q (ReplayFast.packedGroup 6 0x13c407c869e8f9735ec1de83d5042f42a44f4891313023c6c0538ea5141a244c7f1821713711f264ae88bb117e3e623e0c3dd0f8222ec4ae88bf1bad1f061ee859903ae0cec3608e43117643440ce819f1bd2468c00289db1d6642a478d8a031302244c4f48a0d137235fc3dec0a7025216a459f47b3809201342ad47a78f4e165c2c9893e8f4f25342cc89f28def1e7c68540c58dee03123d2c6471c391e4e7be8f1a8f1b013483c4335866a289a3aec32d211d1cae1e78eb68e371a3434d86cb87e2466a0fdc38903f60e32355c1b717351a7e0698e870cb91a0624e90f28c8318e4329830f1c7e1902324cdf91bd61fd2304c47f08d517f6369915f0b010ebe28b86b9075d17ce1318f0a837f149c294861d037d176628c8ea08b970a4c90045c98b8216fc2fe442b8be617bc21590b88ac70cec002839b07a60d92299c6a902520d4a284c08f005912ee3699136886f0fbc1818e21029a0e7c1c342ab840a0254104428b8d7e197c8aa826507f6034489f913d0602052c6ce4237800a00ec01c8368845314247eb420f800a0cd47018ed2837f12b425085d8824f0ccc4be4017808638c2002c005002e284204ec6570bc10016145801712c2001418e8017013a157c50e85630ac215744588a310c6e2314464869f0d0a19fc5028f890aa628bc22786b30c9a17843e887d30db61f043f188032262172c33486671d0a09cc07890e6813b005c0028a250a3239841458961118a232451888b1068a1a7c48a81891b8e27ac18e8a05024e02744018d4523a628743598ecf145d027631b85b70f9217242e584370139049e28c86090c9a15c451787b31d9e1efc6a28a1c813b1f1c0c485190cd2199c13880f10a0a1e4c3c8872b0dd238ec114820f024e1f6c299849b0f4a40ac38d81be800b44e42b688b1002e28c431b869f13d636dc21c8f670f861f2c3de87c9140a1e9c3c687a30fc6200c6a28915143a02748f18a2f0d66193474f8e790bc2166c25d866704de11cc00287ba845309c41558229046d17b62b191590d9514d603a80d288b7163c502444d8d663e3a1adc3d913050c762c78a2485d73ecc278428b8516005c343897d14390a2e00b828b13d61a1400b8d451462200c36d867f1b82289446388cb22220fc40a79199049e161c8a68a05145e141c24e8ec0851722c434f855f0a2e374a0bec1ef212d02762b181270a69005e226859905d605f4458845b1bea027425380170516395417dc3e507c62632145c8b102fa11342cc845b1bea027417584a7002e165c4e885ed0eba268a04ec9c114060f8c72a40178d0a0bac2bc89e70cfe198c754866305d6279c8f18df508b611342cc859702fa22c4227804d002e3ec427e809d0bda273c1f18fe6813b36dc6d882f0802f0bac342844d1b821aac04e864913ce478c2fb81c31d2637d42c086830d0219fc7ab80950196068400b81190aae15a403f831d04860b441ad828a813b1a1417589e70cc611340e185791bea160434386830d0219fc319809d034204642ab859f1f620be417d83908ebb1a141758581030a11341f189e708b605f44588db7139a1f0c33d875d1b41279e6fa817d1162116c2268597138e0f8c72a8a1a92df31545ce445b85d61a142268dc10b32165c4ec89df23c6279c22d83e31bea26f230ac3e31bb917b650d8a0323c628b21d5c6b10755113630a91ad089a0bac342817d1b82164c45889df1ece286a226c44d05d605f435888b10d0a17b42af8dc113b23d2450145ed889a46b44fa444d8d0e25f434282eb02fa22c41a2869f0d0e19fc1f8839b2332390c8cd9111049e11344488895143618dc32785ed143244944cf90d50fc615842b1866723fa19a22f6cf1f03f2129c26c865f1eb2474427d444d8d0a0bac0be869f0abe267c6e082eb0d0a3c7c253817d0d6222c42f68f491176113451645ed8d0a3c7c253886513ce11362268f591b29113632f86ab0d0a19fc2308431089a17b2454c3e1124518564b788a90c2a05f445889371d2a3d9c4ae4e9585d6478c4a0496fa2720baa454c94f05d605f435586851b8224dc2af86b123c91856175817d11621a14454861512b237e440a88130f921efc6db8d451b8224ca454c61508b6256230ac2eb0d0a37040be88b10cfe0f744ac920b23321f0c12787a70fe9116e358869f0d0a19fc90742eb88b618542c485910b1a0bac358869f0d0a19fc4a08923129e3a546fa8959125e0f84907445b8c2a16441758f6312b219fc1f7919904b6093c84986871c8622c40be87f50fa21f046db85890b22163434f86850cfe267c2ae8941107624dc4a78663220605342a980cb08b601fa30ac61505d6254c4ce82e907de3d8c4e58a2107c6481a30ac61505d61ac44a985970b32220c50989f910261efc8c6461585d61ac434f86850cfe254c510859707ca220c4b78a1287573bf48e942eba34e22a42c491ad1c5e0bac50c83ab13320f841f89206875716241758a190caa05f436688b10b6e0fec1fc9207224a277c3d9863d092e44041d5861485d716241758f6313310bae2c491cf11620d1434f829307c20bac50d51cf8c9e286a454c17d0d0e469c4be8a1307e219fc1cd8389049e157c849814f1c5e22a445388b10d3e267c5108e8d04c6267425483e11d8213f47f38a22939b22c40be869f0d0a19fc6db8dd30f8615743d389cca34f) (q (ReplayFast.packedGroup 6 0x73c6eb900b14ca1c4430886fb155a030c74a8a4885d702ac1608b1b16122b3405f85bf0b8628fc7f981791f66393479b837714921bc417540ab81562cb2225c1ad20ad04b60d5812c81572c6c2df8fb3017e2c6c5848acd165203bc0b58b190b7e170c5918045137e292401786f10dca01843748e3b0f321c8410981c31fa6112c03b84b10156420c282808114ca136406a49bf963626fc58442c196362c242df85c305822bd451f8a48825b043409642c195ee09d41398aef15b20b04539828495eb02fc57a8b1b16122b3458c86f1017e039c0178b1b0b7e3ecc83b8b228de302fc58d81b7035a2a047218aac815f1bc40574e158512386a584cb09165d383e0248e149657086c391c723062d2c9e07680e714752a460b5815d15212c7e29f86ea95eb05ac0b48af4962b09a43db8e4c93cf03bc80747cd8c4218a42788fee85d72ab45948a9505d61f321d2c68b0d3217042e2826705fa0e2a175cb2d20222c8a05fcb1b074a02fc58a86210c5216fc58f85b105d618a430c8f2513cd2c7e0fb81f31c1d2c562d483a4817f2c2405f8a649613398c58d4ac188320a1253ecdd70d161a641c840bf817e2c6c7e984850b8213641b685c30b7e112437fcb2909be2c8a05fc0bf163616fc2e184490dfe2c8a05fcb1b017e398c73c8b288dfb1ce437e478f88ea429205fc0bf074b1e3c58d40bf8c52113c31080bf09fa13d41d28b1b0b5242d4227868b0d2e2cac2a9853b11ed279e26a8ac0874b2c6c1d2878e937f16fc2e18a3e8f1f16fc2e1844915950e961d289e68dff16fc7d943a5817e2c6c31086290b820e9437f84f706d91bfe4df8b1b074a2c542df85c314fa42d451f8aa90dfe12c471a46ff8d2e1a2c2a986ff163a2c7c72a878f20351bfe59381e1206e1bfc3cc901b165529f62d48aa914fa06cc20a8b089cab03947879035038637cc5494b15874a16fc2e18b15147e2c9a58ac5c109b20db426f8ac109962c82560c5bf0b86112a1d2c5bf0b8612141d249bf817e2c6c31086290b82395456089e7011e41c427b836d1c7e1a2c4f385090d2e170458d86210c5202fc047907109ee0db42ad8e95007a26fc2e08b1b06da42d45464a839642150c54949bf8c4218a405f84f710de29f45938a9303ce1f9449d871103e22a0c37d8b15137e42b41f082ac93cf2c6c2d489e71fa52a36742853b0a7a2a32742cb1f0a862a420b8c17120a12b0605f8b1b0d16188431486970b823a1427b8ac306da138456090b5158a154c29d89f49d2b16fc2e1808f09963b0c8314509809204642844e85959a2b1a73cc4851fa5398e2df85c30891395658d8e4382263f4c03d81349c7f13842718b1c9c6b170c58d85bf089538c60238eca9c2b04446f44e0f8d161a6476a4e0380423d3a6fec0791e6d34be0238d2e8c1317042e186089bd7385410c45098b8a170c01b85089baf09e417987b69b9b1ff436242db82ca0b6a6e3c2f7206129660868a589637276c58d4db783f23a1a160c6990d060b041b38f1c9b631d4c1cc4d8b85961e0a05ac08d016929660b1812a949b03840768a5883b307640e281c71499076654281d914a534be01c85c50b860254089802c98ab26ec5cec915079a275258ccf0916592b362df85c31fa12afe55f8a689507064c0cb8de8930327541e7891492d30a1c2e444c59506293c0e68a96888f09f413343fd84e609d456643a5898a111a142c68b0d3217042e2838b050a3c8a156c2ad13b60e941a2868b0d3216fc1fe838b07120d8c6cc8fce87fb0fa44ea83ff13b60e9458783cd12290e964ed83a51462188431585bf13760f644c183fd15de0c3c4d383ef06060c1c6da878315b20abc52443fd855a1a2c34c868307fa0b041c58a7306d10e96156868b0d3217042e2868313760d9c1b2896904860e9418f826716310e963158d8313aa231c58782ad1c6a1a2c34c86190b82171457782d71ffe2ab41d28b1707de099c4d3838d130204440468de892d31a0c156869906ca28c434585bf0b8a260c8be824b071209fc1f78aef061e269a156c39b1376103c15644018bfa1612156c5c10b7e17dc1cd8fc715b218ac6c18b0f1dee100420184191b4e2c5c5778aad055a0e944b44401961e18ac30c82d305b2232c4ea84011f8a2c5c1d28aac9633101c1c44a6f87b2092a500c64d0ca22802520c3ff071528b658e8b19096a2902160c5bf0b8a0b0413f824a944f36d479149e78c5216fc30c85c3090a135422549db8b7e17042fb49cd823229ba4c0cfe915c525f61a5834d1a5d1d664dd891502522842206c0e702c606dc108427b9c0a0cec1fb8e0f081a09ec0c9801922c2398c13186c106760fdc7218e711dea05548708758834f122c0d3427b9cc60fdc707827b081e45da4a6c617215500661fb801921d2103c707493f904a0f44429401987ee383c7318155127e006413d826700d6106c3ac846522e524fe1fb8e0f0836103c73183f71c1e09ec00c826700d601c40aa8dcd0c3e24fc87590c2927f3b748b9440d82aa0f042068204917f3c9c6c548b18cfe1a143d947f58a0e13ca3e8c5211bf91f2e1898d9521891f2601d90428f83274410bc2171462286c45d88bf0b2e3e644ae421794621f043e485991176280c1f482168d3f191411f8f84842f35ec0cf819d0f92070c25388bf0f963e9c016845f217a085c31382a1213e) (ReplayFast.packedGroup 6 0x219c32190eb0bb617fc34383fb0bf23a34772844f22d5112616083fb031a01fc00d8449097613b406884a723ee37ec22782652166187c87582231d1a08241c9813d0a8a224a276c8930036119c85d84b1007216d443b88b908a2144c46084ed09fe31a4297856b1ab916d62c9887489f313e42c4858710ed13e62e388988977224c4638589114d124e00d803b007a37ec30e85ff0bb5112616083fb031a01fc00d844908d612ec2da84f90cc603448f0909f060e124c18686090b122274450865521ea228a304c4f309fa223421c863d0d4e3dc227cc5b5031a01fc1608449097613e444485c78b1a21b22dac18d00fe0b04224801b08d647dc27c888d087221b4258803d0a2617ec44784ff1ab113e60c6807f0582112425d801b08d600f42c9851710e610e435385fb1aae14ec6e944bb803611ac44c88b9116610e425d88ab23ee21dc22884ed90ee12c401e8513118213fc6aa44bb8d4e18f421c84970b0e21dc06884f309fa3dc2224c3fb0036132433085f904ca42ec27680d11c1641fc18042c1831a01fc41d818d00fe0b04463859910e9102e3608005066612ea160c2c1031a01fc463859711250b0616084a70cc6410400a818d00fe102c01c8037215214846bd8d7f034243a41fa8865104a11240eb83d505d2211c3de8852889320943608039006e112421c88af22a236b44298f65108d11264128039006e00f40058c5f174e3bd409480a7000a0f544b2442183ae37e2205c18d110201fa160c18d00fe229c1608591118d0bae2d78cd08583063441d807e846f0ccc1cd8236831b0124023804d0bf20bac16088791b2e129c24e861d05ee22b443483f507f6216c420858b031a226c360855b11623a8c7d188c3110e1ed445a42c185d6012c02380490582102c42044178096012434d868d07210bde02580470c62189418542eb8096011c02482eb05ee0ea4205c3fb06020e1c20b820887530ea4418859310550ea62cb859910dd0bde026804b00921b042ad869b0a420e441fd82f70b22166443842f79056163441942eb809a17e402580470092198c6cb84a7093a427c734861d06160c341ee83fb05d61b042ad88b11d460bdc7d188371ec220d217bc8b10b223e8c4528f61113d0bae17585970b22222a175c8310b1220ca160c04d0092163c2ca88ad0fa2226a15dc0f722fd07fe07c81fe855b1c8c10c41ff88fe13a428941fd81f211fc274901908d1063e7ae8707205904ae170831681af3bcc0028114817f35fc0aa90bf01a2372205ac2bb1d5501660008059150a1a2c34c841b2131016605a80590d161a6484c40b58836016600080dd016a016456180e501e2294c5598dc714f9016602c80b50002427456340b580b2000405f80d70116294c07180b481af02fc000805900423fe456340bf80022a5c08780590d2e1a642df85c5158603940788a531566023404587831df2048c15480bf00022abc6eb8ab1044e015402b80dd068a3bec7a68726817f2ad4142408b806e17142e18e3080b3022c0008059017e16b42cf8ac6817f03ac00085af1585016634586970aae022c02c80e9000216c405acab308922b2a02cc0bf011603a406f80eb0002002c21986210c5218642698ac3151e297c5758b251bae4024278805901ba02d472e8aa6817f022c07585c10b8618248348b28816b14f400585bf021e07743d4894b087224ca045c08b148603c451d8001083a28e2045c0011472169c522400181ce02fc0008ff708922922044c4f90fc9000605f80ef01ba16fc2e280371df200044f380b515aa011c0468dd716062b7c04480d7154e022c70781ff14ee2c441a781c91011035e2e285bf1df22b547e28a77200e0aa4851408b81de000405f8b2913ce375c0238037011a37a406e868b0d2e1a640918391050e00dc34586970b82170c17b87cd20d236940bd8556811303bc00085c5017e16fc77c8ad513ce375c56f8227008e00dc0468de9021202d402a805701ba1c9c396870501123d345474089960600dc2848e0f14ce29dc1a7812a809f089c02b901c8003038400085a514c50006000909d008e142401b808d1bd204240278a9303a20b02027c68b0a1202fc34c808d1bae38940fe8390800302fc04680dd0002035c16e82eb008e00dc6f481091bae11242e285bf1df2015402b8a9515c62ab456c8e0f150206ac205812b0e021cc483e400185d6011c01b808d1bd2042405f8dd7089217142df8ef9009e015402c805701ba002c01a85b509b213a45918a9515c62ab456c8a350842383c0ff81cb044e2a0458b81ab055a1b5c36c840b02561c04382877f0e2e1b7439684530116022400090130a8216243ed85c7031e0ea4377440b950217142df8ef915b20d3c7e7840b161d07fe0ff82f701a51126246896885d702fc0468047006e37a42e285bf1df204247fc82ea86af108422942eb817e375c02a805701ba2b5c5708aa9044e071416080d705ba1cdc09f42c1827a015402c800b09b213a45418b2102821084388878108a502fe07680ef149a2c9c575808d1ff22bb2005cb1b216a2c6c2df85c30892002a055c5bf0b8a3fb477c8e4c80170bac055805b00ae09a41608b09017e16fc2e28a810c223f1c125834506ae0aa458781b9137e2924005904a8de303dc6e3461180ae02fc58d8e4d162a2b641b982dd04e20ddc58b8aef152a))) (q (ReplayFast.packedGroup 6 0x11d473742f78542388c1fa82f70b9522be199836481bf00c40b180ed0dc1031e27080c68187037c8a480c281a3197c785846101a20fec18582a3053e221c016814f22791cae0c5872a876319ec1d848ad9f661842455c16d2041088606482210411229e13b914e843b1b2c10e80cd110d223e155888680333b746fb827d04c6119435f865f22aa223c2a991c102a605d4254801909f5004e02180131011229618790ec914702ec05e80211dc1228604781a0913f121428941a783b6057c41a90531b51006600c81a6913b00644e6478d80321e3244cc019117d224e00c90d08f9700643e54437803210da145c0190515223e00c91c4911b0064760488b803246d2267c019099d222600c8f92910f0064793488580323652440c0191b3d21fe00c919090fb0064739433980320ce243dc0191f3121de00c90e090eb00646c0487380324002438c0191f290c4600c8310866f006419b486d803238ca435c0191f0521a600c909a90cf00647bc486580323842431c0191b39218600c8fc890bb0064781485b803239c242bc0191c41203e00c880e864b006419244a9803212a242ac0191be1128e00c84a290a700646f448078032201a428c0191b55213600c8da4805b0064016407f803201fa423c6d50da60692422c161163d20ee1f481a0906f09b413a8d3285370b5c14e829b0341122e00c848b1c5120d60af813e8e5b001439645d98d9e17623c7c0450f1d005e0198016854b026c15246938d26035a419c6d51d6910ae312842a8a631a8c2984229893a08a225dc0f909750d5e2388356904b06ac52c42bb85e60aea228c3f508a12026135907c8fcb148c8d840c381be030a19fc33f22c91f460028ebe8f9b001450a47bd800a27da1b2c00506c90dae002836a86cf00141b346ad800a1ab23dac1ef1f390c860028f3884b70fbc190825b06011ea60008fe08f030014744474f852e462a39bc29721b11cb61998ffc8e4f00146c646a184e2408a305c6a10c151c8e35f90cc8e2f00147b443518d9e0d42383c61d22f51c063588f168007058400144b78c7212da37dc019091e0a1c71c45b5a07639042da46ef86c2234236cc2751f591b5e33b86a78bd610b233bc005204919c616190a2856712d4159466f9b0a4502335c3910712047486545cb8032067c31284a722cd061e0c385ca825709b4740812a88ff37047cb84a121523a64716847f090236bc26685b30c8e422a308c5071c5613cc3d68f46854b00641528eb086d300141b446018032370c70645fb85021a742e986008b8f00bc07586e68b6b075410944bb89d20352225c07700ea17fa1a9c5930b322522163cf9720910ace073844a81af05ec06b42378c760a3c18782b280df009401481a880d705840a0403d85420c0a01dc019009238da00cc019118d00e60db81ab16bd00de6208b8b036e339200cc23710a60d4c163801900d600ec0378037108e0ca401c893f1a4900de1a988bb0b8e196c01b803b007a16d43358fc3115e205432287c70cd219bc31c84fd1efa219442b84d30bf6447201cc03700762dfc01c8c33082a394466a4353858e22ec2e3865b061a0c3c423911b07920f54412885707c20a4c19686090cee19c43a7861106a50b1e45d85c7003201ac01c803b00de12ec18683290826106416388530d621a9433588af0c8a400c14d885707c218241a48f168cd73d842dac3e11efa215a25dc8bb0b8e12ec187884722360f5433544bb9176171c35885b50fc21f7c39e880d1f86220c1f0883b046e215c25d88531efa16244128847114e46dc89588648b6b16d445d85c70cb619a22dac8bb0c7218ec4328847223616d4335c5fb10ad18f61a7834d1725184609488808c130cb479045fb8d620f242e38f21065a0f6442945c7803221322dac03700760a6c1ea8fa089f305541c344ed8c9e19a225dc89310ae09ec41d449385420fd47a94467814e04a45a744518542388c19d8e0904ca1afc859880a889330b45bc81b1194d0fe60ee8bc68583335c1a78cee831b32847748c84817f30bc8ad8ca880e32d1461381ad182901b60b48c4c8037329c2978c0e803301bc036806b00e2063403f8019110a0fe400c82c1031a01fc05f801b10fa162443d401b81a20fec00d913f23ee13f423586bf04ca42cc180828d052e0a84186919910aa2144422887f065a0f2c327863b0cd6433c89a87e0817f0b041fc80d107f6063403f80152082364c05f84ba87f300640c6807f07f23d140c6807f00360b04228815508ce1122228c3f90032063403f886b0b2621ea1fcc019031a221403f40198582063403f801520820fe422883fb02aa112400c8223040a124c0d444bb803206a2249c1550036119e01d803d1b9611a489e868708ce16846df4467899218742ee860088a3063403f82c107f200641fd8015208203446c980bf0351112636081550aae45c434d913c87f3063403f82c10892124c449801b07f2219c2c4859310c621748fb84bb08d50fe60c6807f0926224c00d83f92176119c27c85fb0b6a21dc45c88ab08a2160c6b143f987f20b0225dc6010991124e22482c1031a01fc01d803d0926218432185db0bfe006c1fc90ba8927063403f844905820fec00d84bb0b12164c249866104ca42ec85980d10c3e440c87588630d0a3db2249c03b007a17fc24985db0c86217225dc03b007a) (q (ReplayFast.packedGroup 6 0x127e24f918e8d271a3434947e5808e2272252c4a50fc9180646386008257010c09545ed8d4617b2439c3f510e5222e35e888a954b072c0eb8aa497932b240e58aaa94ff29fc5e48ac897ab07440ea8bd497d72fe46724be187fe37fa5c3c3f104112426314862109ed240e1708b8691f31a5434c80d68d9f242436788f90b26240a484c909121a161c47f4bdf9bbe378427647a5a0921e943c146178c2e187c1814bd7910e458a5e4c1ab15552c760838b1c97172f245c58c2f035e30725c5cbc903722e2a5e4cc5b1a0606ac6604b0b961606bc5554bc3a1462c6a1a4cc5b189e0d2461b433586860cd409b4bc19782072c0e88c78978332a40ee8c8c97732d740ee8b52976303e47434ba99fbe3d3a5a5cb4b1abd2e9e11f85dc96f32de488f4b678c7223ca4f3c4dd13cd2a4e54981d117912d8688381d1022d2d2e2718c0096872d840d681ab16852c465888c1916ce3292588cb1116ce06b45a54b11962230aa522ca4519cd2c767ea807e9553002c7228aa908e22c725a0c08f07760682262cb411a1100e601c8d7283b307642624ae1808e3d5c0468ae0948306c40d98ba28c8f191c16b41c7838e2902009c22700252e2627f88fc96bf3fd419290f096932d7c5a48d0296e706bc0d58c5c8fdb06b45d840bf8fda02fa5b7cfeb14ed2d065d481b718c106ee5b78b73168206ec61f4b6f99c62dbc0de8c2296f307540e88bd696e706dc0dc8b8896bf2d7c5d181ad19812d7e0d78b5e917322e48cc4b1996ee2c625b6cb7316da307a01ccb79007206b45a04b6d836e2db25b3c1ab036e2d9a584cb09178519767d383430cb92e960d38d3a972b0ccc1b34b8d9f563a6c1c44ae18d321a5c5704b8b836632a20c6d049031912f625e84f6908b01044224b7f80ee01cc2b54ad7989606dc5ca4a45971a06dc6214a3f95ae291469c47ed9ca630740d68b4e8dff1bfc53240718fda01c451f916d181d2de601c8c1096c32d840db8c1296ef43fc5d281b718b92dce0d581ad16a12d963228fa292670a1c4994b5f83762daa5a4cb7b036a32a208bcb59036e302a057c0af022d076e6468d0d03b632a259fc6e90e920c5c16f82e317c12cee30c862b05b12cae30c862b05ad2c9e62b81ab19792c8e6918d4d037231c2590c61d1d8d2c7e30b919496372c7c58d8c2e8fdf1a943f78dcc963f44340dd81b9169d2c6e8848b7a9633341461881bd16f92c5e6188b7d036232aa58ac2bd1d792c460d88b76961306dc59d4a018c9e280227ac4a909e90b5630e82d485830b046108c250692309a581cc431a6e0d346934aed8c76476245fc8bf03d6393c5ef4ad9808a010c01f8bf486df00c401a802f169108be7dc822f15b1077e1b7869d0c56077a563cac715d92116022884495eb12a42784ad7948a2b5a563c0ed158d2bb656380f101d22dda575cce503d231fa545c1cb03a231ea3dbc1d1151507965f88c8f03ca343a0efc3070f6d06360ef818c95632ac45f54ae384ea09b466f4ae18246214a56ac1d517892aa601a80ef15a9071e0768aa8831b06340e38bd903ca31ca520ca4115512b7e0768b2a948303c45204a4584e209d45228d2c95af291456b4ad98b8a1a72522c2691f76291256bc2731a512b5623b8e44959b003411d404b809609e403f42c185820d2c1a68cd880db27340364933808e24ca0efc1c703be074c0e78bc4958f2b1c07380ef17192b1e5b780eb19cd2ac60f38c88955f011c079807e95533c3473b8bfa8173121405c4a9397c6079c63f40b981fe02e2547cc2b181207345e04a838196041a53ec66122a90c161518e75060929060718bea88fb013423e807e8423058c1084845807e2f423bcc041108902e600a80b88e0b1c1461685b118d51c162d785ab185510ee16f82e31771069e08781a6825b103c520400982c63d2c096870500121de421d4a638d2a1a241c54a59873a1e32269c6190c52134a526c043007e2f82522c753148a09b469a4a459a721d4e13782751a61003e1398f6b0ea61d54385800d001e04fa32ec65d005921f619d887c8fdb01c40dd87ec94873e9c1f68f50947f06cc0da8b3e80e32dcc03841df98ee32840e68bdc838f071c0ef81c903b62f1a0e3c18d038e07145e74a3b83960fe651d81e107f128ee5ec81e718e50db62fb848306da3e8a51ac0050b821afc79d4a15852e27de2df86450c65279e2399044939b059c0b5816d184926fe010814f01a517562658f2e894711dc8a38504884f08ac17a804b091217546da91bd0946109a4b4c1192195046e08d8f90929701e48d948e9982e32840db8b6491c7331466384b516c9233e46788e90b32238a49fc1b1035a30a2499c0f700fd234615581a8918f0124025838684173e6c105820501ea01fa36cc04b04fa01fa286c1690db1142e286850b00fd230e46985910b3223e2367c5890b1a23da355c6ab16ea33ec0de8c288d571aac0dc86ce918301dc03e8328917f33c466d834d185122ee1e686088d571aac62948b99b6a0da229cc29307c20eca1e0c6b50fa61efc76d85e10a721b121a1c34303260f0245ac119070d1b3e61481bb168d1aa60de8b708c831b3c6e84451851e19021d7c6a9065a0eba185c66105420fd41328e2308a2435c04a830a91670a0c1448368916337ec1fd86310952097c85940d184ca03422e5c02f01d2385a0a1c0410286) (ReplayFast.packedGroup 6 0x1c6440b81c10eb2128672d867c8573129c56a865f094106060c0864115aa0c440c08b7f0b42450c6be83131e5e405c34d868d23f62c6c27981f9025906062538ad50cbe1afc74b8fb109e2052c0c080cd08c22fbc15c46418b46450c18981ef23f613ca163c207040a29cc16388e889733cbc7f186aa858b0f341e7896485732214403421d88ba291c10e42478eaa0a4c382822307e212e40c582471462287451789eb0ca618e428f85b90c81091e72c8e5b07c2062c14986f71bba0e6c40887b10ebe1cac62083b30cf60f2487d841f115e27a44b5824705720b1476f89e48973289451186b113c619441f08639068a0e6c5ef830d061e12e2382c7050eab269c3a0c9990b122672382c28d0ca21bdc0c58a1d13d626ec35a851f193a2e743dc46f78d6222ec33cc589136119465128a13136a1ae445d421f8296087c1024541a2a60b7c6ef452d8736107c4578b9504fe29cc8a78386896f197c1f8852b094e476c27e84a189e23ec422e821d0192291a068c6bf01a1105e36f875487f70a2c1f882230a56433c8cb806f023222c21d1c6b11175087606480cd0d7e0fc4230845d043a2f5c12e807e851b1afc1f882230a560ccc8cc91110d96098c12e850b029e12a444640d194fa0342145c3fb1eda1a6c2948527082e0a2c4584231865a1e6a0fdc28d143a0a340fd8e2f1cb6286444b8a1b13ea0e8c31a863b0c7218dc4ba89df142e370419c823f0d0a1a6c14c8d6f04610e8e50389c7112e0e8c188c3390046370434b868d0d0a3e5c2c1822307e21c6c12c83110b662dfc250856a87471a8c2dc86590d9a277c24a84ff23b61f8c3f087df0f7e1e243eb880d0d8a12dc6fc852d074e3b6a146c1fb051a28bc5028a310ffe2842146c28d0b26280a146d1b91c5e07ec500859313fe0a341f885b90d721b342a0853b0bc226ac1cd833313de1a8c6a28f15133e200c3fd824f0e8220341c391991bf229cc34683a3074e0d9c1b48dc107b208cc4ec8d7512d9178619687ee851b1ae42f086db100635144f741fb851a07ec2f8ce2f143911fe2c689f283f7287450d89c70d621afc44b89f504460fc40fd86bf13be18e427f847f133246148ed87e912e911fe1f08293117619e44d883c9161107ee6e08583067211fc7cb869b0e36096413181fb062233f42f8428d87e20a32173c9b511762672146c2230b820a3400282e7140a232c51886bf066646641cd86cb04c609944d38587144a1b4c51a81150f962dc42ba8983040e0c3c1638c5d00710b9e8dc86b90446164c17344b9a38e107a173ca030d7e46641cd864f049e09944c983e11bba20543a382e70fba0c346c8896c851b088c6618a0513aa1d644dd8a31173a284435a8351144a157c328832d0dee1d843c587e309723efc1da89a7051a181486044b9830a3e5c10289eb14e6125431c84ff097206b43824cc3a372164c35c86cd13de26ac09483cd065a330c85d918500520f6c09c8a711e291e6e094879a9987281479089928c83125c3204c978a7a14ec64b43b1876244ca653c3e1194d1fa63f48de287ef0fdc438c19b1f3621c23dcc32d0d4a1b443dc4c9d8a3e43ea29cc3e1235614e25b8c3d90e592d0e5a18b70983f307c0d781b31861307e60f81b919552dce6618b731a091fb668e87ed199d24fe5338ab891d323a449f8b7503562d1a430c6970d1621825b8cc2516e206c464e4ca78cfa35dc29c488f8a56223a170c1db036e0b82250c4870da6128484491ed0aea395c44348618d3221842fe4b9b9976314c0d88b9a992b0f1c1ed4c898da6187431284a121f1321e64f81dd1905320629e853b190d31ce62f8ca103d231ca63dcbe703c2327a5c0c8c717e908b61168320968b120c81386d889a7002c21984d28c7b2d1431e8b8098e3285414b8fca90a3214484243cb8796249a046c08d200a097c016456589e215942794c6989121b62630c4bb004a41d262fc1dd03c6321262ec2bb23310f2e48e83cb125d2e9e3228ba6989f0e6c11e88ae9897252c20f4bf78586107a171c2e305be2fda057c0e7015d31061f08da0987b23b447383cb11b930de33f9090986718ec46e4c2f879a2702610cf7d1141305e7628912982703fc7974c0b80ee479a4d2c265070d10ee21d89a49813001479d4bef910e3e1a599c30f132d2c261cd872c919b23341f288de9593008c7664a47873e0e7403f498b91be0f8447648a9915224bc1f2898c91530f8c4544921959206b45234117822e3232481cb0917dd10ee49083e313150b8617082df05c62cca170c9031671076e21d8c3d05c22efa0e4c1db0392073c0e28cc8839331e40e48c949803300467580e916f5300607680e717212fee4e889b90c12268a5eac6a50d4626b256ac047009a13ca496c2630059248649683e11241223e447838a957b008c8d7498b87ca262a4e9c9d107c2268a4d2c9d312be0f7c4d24a9997aa441a52ac1e117d1022623980888e4b0864392859c94771604256887e87f328ec1fc81d115a929465288a9903c22952528c1cb03aa2942552caa51532078c55e4bf982323baa45ac8b503412fd6443838a8b6b03bc2da466b8d3619aa145c28b09912fc6640910a80db058c0364a3b830a28ea063c0e5018d229631d88a488ff160c23f43538b1a0d4a5d4c26b1e0d04be0ad812e968303ec5d4411f823e2d0244ec26b215d))))) (q (q (q (ReplayFast.packedGroup 6 0x117425044bd96b606dc60644b9968a17ac22544b7896e2d340d68c1a896f06dc0d58b68866b09b461c42c18582326a146c28d066912ce282845188f61142229cb35177606dc5f242e185c20ab2036c06d139a114a230c555009a1af4232846123750ee63a584bc85570aac1dc44a1814a0554250431186223402250c3f10b4202942aa804d0b520aac10286c107710b8e1718c82874f1b041d3447f82aa0292235ccab186206cc68243fb8d820fea230c08f0771117613d80a488a733d40b281691859114623b8d5a87f7023c13d83b8878711e46ac42b5856a34021dcd1ef10ba05440d443b399f632ec0d58c52874f055477f8dd886b70d6c61381671a010e5e23d84771a950e56021803f17e50d6e0b5816318b10cd65938cfe862345e465f42e78d523092171cc05036e2d52163cb9f197a06b467f42c584f60f6a160c1b318450ae6160863d036e0abc61a42b598b206dc5d042a78bca1992146c28d035e06e460c428d994a06cc615428b983e2dca12ccbe719f60b94670424799ea31340db8b9684532ef40d58bda829304ec09c8ef3029104ae7d391ee81c7038c09540b581fa02d425f42218362316a10fca0f166625c2100c201058a26a2100c3d1079a259a0ccc0a70252157c5a6418399d632d40d68b9082f32e4c6248cee819302fc1dc8c64814b02746fa80c9013a0fb44388e61043e3df41f68871040205e472c8199045219e472c8e5b09b2162444a8891133207ec4ba8a190d4a18ec147830f0b7213b47ba87e30fc20e541cb87d30f7e1cf43eb82f10d8a060c24c847508a6029483941999426288c4da899d144225e435283d1114a06643f1867b078105e611081790453162450d41798cf208047be8589133225d43588178844308047be83ed10e2284c51189b5133a25e435c81798d4a05e20ccc30f0ca618ec35286b51eea19a43f187e103321aea10fc9bb0d4a287435a83ed10e2289428f8e61146208044d386531efa06544c1863b061e05e45178669043b3dd42dc87e10fbe1bb40ccc73d068e08da0bcc19902f2200a105c02b08d508061f68ddb082635c20ccc3ed044614ac32f833b0d7e1b2c0cc86c707260e241c5825d04c617ac0a781c18a162bd20ccc6bf1c0a389c81f819908ba09740c9814f0415066635f8e27207e1184496419593760f444c140c9813a032489581c082f31f1c45240c9813a3df41f6822303320a9c06483c300e20cd40bc8c4a8193088c1f68f7d040221ec1e48195143a284c23f8e230191065611183ed040221ec0ca4199813a066c0cc85f083f726c41e88974833306640cd8a25033638ba0e0c5f1032b06540ccc5890b0e2812064c9f51332277c0648974832b38f451240c78dea031a0c1c63b061e0a3c15a413d8b7208c2068d1b70e86378a064c4ff08a1027604e81fb13aa03244e3828b1451032604e81fb13aa03244e388590b120c444e540c993aa263406489cf137a270c4e386b913a218e4351855f133e351440187fb0f8e20342a040c993a2270c4de89c70c72088c14689a90252342c3d087c7096e28a204ec1fb013a03441fd409d83f602742838247044607ec04e85a5228635f418983f1032a0664346871b0a5600b412c850a813b088c0fd80c9043a0fc404e813d134e28745128a3114221ad41718351100626ec3e3852d114a0d6a09ec3e10e8102761f881fb0192091c10e81c3013a134c09e85a1038235ac71587f5218e188c066821f03f206a409081130d56103c110818318d20e1a10fc20514e623a20e0c4b109b245bc32185f71a9e2ebc6a98d0f1aa211dc075816b0f2a141209ecf47099a35ac715409d87e2091c10e809f043e1e0c04e8e2b0c9604f44d38a1d144a284435a818b06a2070429689ba827b396c6ee88130f7e04f40c58a131a8a282209ece5b1bba20443af87b1027a14b417385890eba26c209ec3c907b20ec4173409d889e04f44d38a1d145e1ad41718e8b013904f62278e591cb6377440987bf0279087e1048207029e44ba10ecad50cbe091c8818e2b04520872064c2230191060683484f2827b3c0450c8d45141503260fd81810b66160c15c86d315aa070c1f8813d1e3e0b1c10f82070d0a1a6c34686970a52149c08a80cd01924124016807104b2104c207807f0a020e2424485f70fb22e9c1ed413d83f606041f885b30b060ae4368813d076612844d38999131e26544d189a11cb218e46a285b910061ff478a87c70f3a0e9c33391cd0a611286368829307c2287451789eb1462284417185b90cae18e440187fd0f8e1f6c3ce8667096614c21d9c18509720f241d989a7133226544d18efd1a890ece14983b30ec21f543df881709420b8a280c50d13a60f844cc884f1096263c28089948a1b287446288c913d628c450885018abe359469e8d211a8214042864221844226648c18994897314b425c4221852606141e483b30ec21f543df881704420f6c60486af0cfa0b8e50e8d45142108861ec8fe318cd04f61f881c300ee01d403980dd0896032486382211e6e113c235813d20520b8c8ee841316310b8e79b8185013e2d7c78d82a90c820b8c4cc89950a8a157c1c987531a4234f403682ac85c70f8450e8a110abe0b8c69e46418c820f241ec81c1134e26644ca83af13091906296841f072635241e689ad0a8a26c20e0c29307920f641d987650faa) (q (ReplayFast.packedGroup 6 0x2cec7f982848013000400389db158212f4376800b161e2b2c5948a4915de2a5415884b503a202ba000c00114e62b0400380011f8a0024315861905a63fcc00b89db15962ab454a87a915ed005e315861905a63fec1218ff305521a5c34585570dda016434c8fc5078a1d0400584330c4217042e181af013a276c01f80b10166214c0989041092211b488183a5200a1b2416e871a80131a5c34585570d321a0c2fe862b078a17042e1878303b22424101846d151a246446a894912560f3c0c58aa08003001c34586970d3216fc2e28683002e14240d985fd0b0a12c40008ef906d6106453588e6800314243a0800b08661a64341800100de0d9c4ed8a3f001101be00085090e82002c1bb89db015600265968acb1502002455640178e7a001c3a0868b0c561a642df86190b82171402c806f00fa17dc77c90a306d60aa420c8a6b15e6005c04588e680fb1a5c345800700de155c04780590e7a1d04005803508661a6434885bf0b82171434189db02460d9c51f818f049a0d8c03e86c9085a1ba44f68a8115521c8410c81b90f6d063e00584330d320d9c3418a3f00b200d4345862b0d2217043948077085a2c3c5658a811fb606e45544123800e01bc047839b0d16188434b862b0d321a4430c86831f8e0b4c394878300ea077c201839081172b2c0dc8a8080df001c34586970d3217042e181b30246022c0ec85571212080c2368742800f001c269868b0c4218a434b862b0d3217042e285c30d06161443085810dee161c3f28909081e0ffc209830700de3e2c234807d1eed01be08c868b0d321a248ae86c6800f001c5398586807f1a5c34586990d061002003c4130d161a5c34c8683081e161c28485fd0b0a12c44ed80071b160da401f818f00de3f3c40d418f8f060aa41fe873d1e4a401426c82dd031e1cac56f8aee831f0004005843316de17c42598797062d00fe3c182a91b160ff434c836900021cf43a0800b006a1ba4390803f038601bc10c872a807f00041fe800b006a1ba43a48f25200a136416e870321ce0c5c581400787fe14243458699000e08bc13b8388800f0004315869906d20ff425082a909c200fc003871914b6292c52b818f149d138639e8741001600d403086e90f321c84270821b0e551386005843316de1c6427084b28e07002c01a86e521ce1c0c5618a77104a2a9a117c00b08661a2c34b86910b7e17143418a6f045d002629780088e571a641b4872b11c900060008ac301e22aca3a1ca8d11a9005e569801715b91c162c18ff083bf0dcc0ef43fd8e0a0ff41388ace8ddb2a443764741801611dc23c8b248e7b29ec806472b801610cc55f41af95d22a6c0d78ab28e37002c01a8fcd15c609d454e4719949e294c0d58a4a8e0b0ff457246f78c5217142e1819f10cd1bb6562816115091b260218041150d06ce49f8a67152e06cc53446c7901e0f6a35dc11911411ad600f80650269181e6dc88af070e1afc303447f976e06f4598425988fe1aac12c82e5177a06dc59b46af834a3cb46de43cf879e24ba354c39b115d172603480670b91161e34585868d1337cc1ec868b0d3216fc45c4669866636e433483868cfb28d42ff467b87de371233ccad719e519a635f914f06d104b6346812c8cbb0f44493465780f601e42ff46538d1e23e2328cc8516ae06b463b45dd86761b0409644bd946e28e455c81bd14d1099e1c38fa904cd079663384bd039e079218dc44b0bee02dc2ee8025222508a61148be6863322a462a41db81e20c6418d803103b50b0632882c1035e06e4608465199c630fc0d58cb28c97170436984a71dd9190608988a08c7b099c360838c8c470fbc80245f194da2acc0d58a9a8b0f1a64096431990920c622acc69b2129151632e8197005915063588f730d9112f625e8c8e82d715040b1816b18dd15066908167186111862308ce88a5b36647f18ef3027601ec272451f8d822fd225bcc57173e06dc67f4449896e1122287cb6d162d02d607e80b521f1111e2f584468a1b387c6a345019a7e32e40da8b9885cf0ffc5a442ad81da0ab20bcc17921ee0b9a272c5210aaa155c35e87f885cf0b9c67744cd89c2128a19ac275066912861ff8c9488ff2e1461d81b719c1118662281b7171d11463148c8887f730bc4d542ab814a01bc11183fb03220c4c7f184511636103c1ff82aa88a3088c052806f215211fc8248b8687f701bc2ac80a4874f0afc16786328443293459f42078aaa013442e41fd899a43bc3d2910282a32e8c1108cc080df088c0378207094202942d583a716922e2c6cc81491fb2081410185550d121af43c1904909ca07f417f8ed680df3f8c05284a1074e081c58d85ab00de0fb41fd406f982644bc037815108a10fee29583fa874f0294103840f0b560ffc1d344518b56141c287855508c211a2192cd0d035a2eb2162cbb3035a347a103c207014a12842d98ef3017e2c6c20783ff058a0f5422842c5814a16cc77982c51635081e05284a10b663bcc103832508262e2a192c5b30ace15a485184070a560c9226ec4dd1695081e05284a10b663bcc1038be11715081e1f88501014a12842d985690ace3bcc20f827b040e2abc1448b228a0302942078f43233d137626e84e117fd114603782ab82aa1b0444742098a56055436082aa840f08241038151225d0f0e22883c31ac912fe2f3844a8943) (ReplayFast.packedGroup 6 0x2b1c0eb847b04ea078c6518b5d003612d44ee885f0b32439a058c8b300da0d14058836f08922c445a18039158e11ec371882f0abe20b2058d049017602f40588025004201cc22590bb01a3055c33440b588060ffc5ca40138b0a1b4c00985750aee03440918179049a02d48fa84190d56075c0f581b3012a428417988b4836711fc5f340b5883e25a41338f1b036606e476280b518a9099e35581e903ae320c60181bd16a50936158841f050e099a0bcc01301a2048c201840702f106ce7978f1b0896302c3308a1482f316140c283e907de06cc60b89a3037205e415a87c10d86329c51841b3836631540dc81fb056906e682486bb17e106ce2c28577030a1b4c05a8201060502d60008abd222e02d458f82d10b320a0c190824d0c8a46847a086bf089641a40d9856507f502d600090491e5e228435d844b18162fc435f8f410ba60ee405a8a8f03722ac2091c95d12c2087c2c282c1061a0a1c8fa84190d56099c454831f15da13b409187e284cf067485e8fa721d2099c4a58156858325842c285770aea1b4c20f8289073e0ac413b82c107963c6c25b82e10cc62a0c42684f08583461414b85f7089627dc7978b1e8563359c0ce8fa7067600b421884b90906202c35f8e82843f0fa416740d18026103c20983ff079216142bb86d301a20b0c10f82c107b60ac44d187c1030e1d843cf8a0d143647cc4dc42c1842e161210fc0d105860f242c28577030a1b4c10f83db05620b04183831105921ff43ce8a11137647cc50e42c985920f7c4e28d4513910c461f283e30b2e261a183cbab03f60c0e2cb89c70a72266210fc0d1058616142bb857507aa0ef478d828d043e088416ac759130627ac0fd80a7169908861f285971331087e01b8d07098a2eac16a821f044204a45a384b50abe278216ac59713320c3c4ba42c38b0a15dc369895d12c2193c35882ad1bba0b0c1ed82b111510b0e4ae85770aea0f541de8f1b051a253c4a291ff0abe1182156c81302471e7c493894f23e62512068c5850aee1b4c09180d107b60b0415682c3140a165450e42c98592265a161c3e30b322702156c4c517560b0c0fd4221936626ba068c5770aea0e841ea83bd1e360a3411082ad1462269c4dd8983140a03444f542c99a8a266a156c3e50b32165c4c84221806e341c2628bab0f8202d4110428d833e0c2c22590df0972097c2188866844339f410f852f177e0754614412380da16142bb86d312c2088488b83db05520a34160812306de2b1c33c8a4504ea22a416e90bb055a41a468b8d15008a3f32160c0011e5e1aec1d384bf070d0a3688b895d04ee050c85d84c508963cba110c96107aa2574576864f0246199c07187e10f1225046f189368247050c4ae40e39232164c48b40138b0a08840389049002602c62538f1f09ee253429386270161004e03890490b0a22241468013045e0fe4201840707020e0c03682c1066a038c2c081af2241038e00082c100e2412411783f907060e0436986850246413c56c8073017a02dc15480810586315418883970452231483680e30dea40ec67042c38f4e02d62cb89df09fe27d2009c0010b0a222403886d3059e004c87882c901fa0b0c05a8c891f0a0bd403e85808027000444482cf00e2412420f839300260b54181830104ca112c64443038b021a6c03e824f0e460b84782895f21aa256a170c1430f4d0b5621d88a9127213fc4a14013859e0ecc13b82011d8a31541fd8013230a13fc127864912690b3e1f7827792c21ac449789231176249a110c585081e104c1ff889307b608842538276857f075c63942b18cc6285414b83031c2613c2142c2751f9908862c2889307b609dc256857310fe088411782ef01b64614225422f845e078c0eb81eb17b108be1178a55194108be0e581d517b908861ed82a900da08bc1b7844916222d0c01c8ac711d211ec13a82d5050a088422582ee844318943188307114e0b8411042858d7e10ac33b85fc84ef000436985810d0a1a6c346852900fa0e2c8ae904f00f61d142ff8eb90bce2c52117c3db0792412415f822f0c4a0c1c4b088a9125e249c4a783af128908be00082cb059e1b4c2c083a70d0a01f42f3831a83fb0e6c5ca41fb991628420efc4b907190766000904d02321ab42e691a0836700042fb844b0c8a3a1c8d0811917e106be00086d30b02187431884ab095a322419388871816174c34e418f8002468a0c0c5990b2e23da0a1c94109fe24da098c64f0cb223ea091c4831c5902ce47989130c7220543e38b890ccd02c63258180815f231c28f40ab8a0e07f2046c0470119003e0ae800e80171a34005408b8396317a03ec68d0cd501be1ec8c4e801f073c007405982c2050a01fc4830dad005e23a87788027185c39b400b8a5221ca004cbc31715001e0198012800300044ed8b2e800316943108001008e18a402684fb0d2e1a2c3d985c90092168454686ff10dd00062d285a10b52002453980090002134c00386290d2e17142e184bd0e7a16142c087e5023200b404089db15962ca42da8a6480130004269800b08661a2c34b85bf0b82170c3768557001200fc697890908da2a3400b88f111ee24145168e3f086a10e4530801114bd005e00480070002005c01f89db0b86170434b868b0aae34bc484846d151a16fc8828a270d322c3c1b281fa807f134c01f40179656))) (q (ReplayFast.packedGroup 6 0x5400d88a90992041c08ac3e30b2e271a083c94f124e2514497813d12b1006e00a85851efa036c00d859703ae26c450380c7825230c2059c96307a2261200dc91d129e249c4a28199126d00562c280c718ce412406d80150d7608bc00d4015a092161400d801523ea3c6c2cb808b1db202ca00dc01b04ee038e25390f281b71e4c05440c7843e0fa41f78597016726c44e383a3133102c62cc88fc81171664732401b9282164c4a74015831a23a2009c585002602c404589130b0a1b4c48a801501b600040028a730b0a1b4c19b80c71226193c35888fd016637742cc83dd040a236200acb6702723f8c00a85291e3e006c47e40b194e614842ab85550d7a120c2ff8dfd09c9026e64381cb03a231d2045c0130b0a1b4c05280b1013637d404580db8aea3cdc03c807b0cf9022e00080a50162001453986d3066e022c063c4a71e3e1a3408a835f00f601e42ff865f03be13c2045c0a501620cdc53986d3011625841fc80370806101c1ff8365018e04d401080da818f000408f408b800200140528a730da6031c071808b12b9038e00080a5018e001453986d301c6022e1fc808b0806101c1b281070d1a045408fc0730e8a035406c85d105fe0bf4182410787f2160425680db87de036a071c001018e001436981070d1a04543a28ebb01c5041e35880c714e61604083811f01c7038c1e78143058d047e318861d16420b6418f823d0832181a083c64f07ba101c6ee8b21102a2bb43e381430ccd031e5398361018d022e639808b0b2e16640eb88e313ad031e09686d30b02187438a8a350bed02c6539813b02723f8c55a807b00f201cc01380210a5217fc4038f1f05de0fe44ae89610c9e02a405889a504ed02c635883dd055a3772054c88907fe224a04dc8a31d76302c3a287048073022c63981d118ed00de63981d103ae1942009c585002642fc2c2887b013a244c2c289150c9e1ac45b38039002a377400d88fd227e262a00dc593225223c200ac01b0fc5004e00a8013015200042c28521016200dc24184b90da61b0420585570232091c35d81a10136031c0bc8f890bca10dc4678107173a236c47a88ef11c20f7c6a14107826223340598fc0818f113c1ee81d90bca24547808910816300042908581095a12ac3188d7b0da61b0419f8a3b11323e2c01682830ba6120c288846881531614009801507fe103c20981bb018e00042908037090612e488b806d081602c41c383db023e221c0a682a9158e020404d8095163a253416688cf11b222fc10d871f1c7602a40eb81d51671031e2908a3b016100de2a985550d7a195c748401580021614009840b0b0a004c09181c7002a060429086c11f16155c2418153029a06bc20f8b5f10ae10ec35540158b0a103c20980c707b60004154806d0a421b4c36080b11f16155c343837f1476047c241814d0cde025418081070876005401b8d07098a09a423b88bd03b5071e201840707fe01b42c28217182e0fbc0e386b117f5048e2c2801302460934143818118aa14843608f8b0aae12e42418153029a06bc20f80b116be24cc42b8a3b04b20ad449241af8002120c3698e831e6a430c2f285cd234206ba0c0c5211112359c0ce8fa70aee0602143c24d0246004c201840700da0fa462a81c78002161429085370da615b436083ef1f16155c25c848306fa413414382830b9a174c3138625054e13bc2f282d30b0213640e383950bfe3c6c134896f096e41ec3dd859a85071ab476885f6849b048c2c2801307fe103c20981bb07b6000429086d30d8202c47c585570d0e28ec08f8483029a19bc04d8095163a19144a689eb140a477c50841bb818e1612091c58500261484091824d050606ec15882b58d82155c0a986bb03421aac04a81b383ae07ac0d942b180e20a36824822e8377100c203800107ba161429086d30d823e2c2ab844f209a3c0435685d3050e18943a585e50b02080478d897f136e0ae40dd428780021b4c82686ad0b9a07640d7c071035e40f2141c585048f14844448d67033a15dc1f48246849b14dc2c2856d049a099e4978927128a24dc1e6812918ae13fc1ad8c270a061c92126c5850a4222246b3819d0aee087c123cfa7030300b4218848310ee05e67418d8f083d048e2c2801307fe103c209812307b605e40c0858500020f6c29086d30d8202c47c585570d0e0cac1bf8a3b023e120c0a6866f013602541808b1d0c8a22a426285992386455c4fe417987b6104c20783ff02f2060674991e30bee2d9434380b082f301b42908839124e20f44a281430d8202c40948c6b0aae0dfc6218c2b0ac220dc7d64123881e0ffc063c893077602c6360838909723e2a009c0130b0a244c48a86b111b202c405a84a70072220c6ef83e30b2e237c47582a10016388c8748413051902d60c0891481630f7448a86b11226377c01cc81300371efc4808d45120d004e00981fd002602d42c286d3081e104c1e983d900da006c2ba8577222e3c6c1b78ac7007200041a28333181228d4459844b20d217fc2b2807b08de39747488a93108a1b8c5e540399e36445c2c285770aea1b4c4ae896100022b1c1a28333181228d4459844b20d217fc2b2807b08de39747488669108a0b7407180390286291201cc06d0dc60c54123867908a6031c836401b800201b43698337016208bc7ab836f08922c445a1803911d2) (q (ReplayFast.packedGroup 6 0x60203dc0010d82160c0e181a51d9e1ac40c383ef00f61a0455281491eae3d541ed8070830f220c72c8615131106061048dfe82d7004c5088583144a01d4518818113aa1b040c5816b055626ec3ac8c55029225840d28351182a303c60d86c307fe103c0eb8cb682d728940938961034a116c093896106660e6c4ea8a111d9e01ec4d3816b0792260435481fd1306090c11e8a730c7905ae1ef86a3030e1ebc4c187c302d501ee0008333000a1b0433183ef00f5061e0c387631149060622e8583144a284428c8e6112c237d47be89bb032a116c0008f7d13060cec36a8a3114221a8c767849d145e05e44d38663106643a471586430bba1ab47d741798c9a1acc31d88a5061e08720b5cf7b0f7a28ac11990fc827b049c1554115822a216c393861f093e0db443a40d1822a1c9c22084a480f72a948498faf1c5501d600980a50b0601d403d8a130b2e254a03dc0a50b22033203ac0a5144a28742c589608027004c2c2905902d6004c03a8433120e034448040758b0a01d400990590b0a01ec219894501a205ac4a7413b800204ea06dc65d1239024e0f482e2811706cc355407b81b6004c82c858502d610cc0bc85850126022c82c84f31e3e41242948ea3222a01ec09a850e8127070c09e809281b7000400990590b0a02a40c0813b086605e42c280a90aee41641f480db0116070c27885650cc6197c225822118cd06062c2819f038629cc0638f3707a60ba4039871701a63c645bc417994222874068c0a70a61005600a80d082d71b047c54093a0b2070c2bb9117088a01dc03d84891e5e159472e809303ca04647488f8b02ad050e33682da827b445c79b807b088904ee90291a282630f4c3e8412d831244644e541238d5a3bd208acfa70a89034650e858b144903364a7858912a501b64f88597127900de35991e8802b16448e44013802a004c48a40158002004c00a858500da00dc53983f1224e424c1cd86bf070e093c480890712221a8c2af899e80db000400a80130b0a00dc03640c794e604ec09c8fe300e600842948f1f01aa0fe205ecbed03aa07445e940138b0a004c03ad0bf0149004e00080150b0a004c01bc40b0a59004e009801514e6161436980bd00ea00041fc8f57006e0ffc5458cab1a0a06d45dc407582263cdc7f1807300ea2de205ec125128a253c68580a78f4620146a24075812a135a00ac0151226005448a8001002a01d42c2801308161ac400281fd06660e6c1ff836900da23cc48089070abe3d2448785d7048a090430e859311fa44fc4a68669019a07e44034075802a244c00a89150b0a004c00a86b117aa193c366807510f642fc1f88901120e239c47685170abe029c48884c911be0f8430485410696318a053c5b90bc101d62c2801500ea01b429086c11f16113c46c88ed07c63f0c40a86db05e224447c480b080eb00042c28013002a2f5405483e9067615d40cf806d0d82155c7c591a3089e02f435681150712093c46c89011222267c78081d7018e14bc689406d91b2006e2cb8906802b004c2c2801500da000420581fd014a0ffc20983d9003603444ae406d802a004c155858500da01d4053806d01a328c43e083e318cd029e82480db027a08ba03ac2ab12b901b615583ff07d2087c60b8b1903720a2a00ac585002a21ec85f809c802b000400a8585002601b429086c10816155c7c5815301a2315405381230d7601d2091c0010a4235ec28785810956322408390da814f087c09180a681a3000420583e901b601d663389610eb2031a036c3c301a204b4098834503fa0e6c1ff841300da006c1b78c6712c2232456381d719da408467c401b86660e6c1b48075003504c662a813107b6029c0dc8b18825b04b41ec81fc825b1d644dd89d5143a07ec0968a10827b1aec5bc412387fe06e404940a78a1e029c8248122826324a44a88947126204a42af812d8da229e4118412387fe087c235811f83aa08a2068c5851bea3df406d82d4814f0a34287409387fe2c6200ac0010b0a004c00a85210d821fcc7c5840b0aae034404983ef014e048c1f189a9138604a4063c1d71861029e00083ef08161b04054833b01b60bdc874819f18ce103c1c4825f10ce117c2cc81d71356031c4f740938002161429086c10aae054c20580a71152048c1ff811f0402024c6828f1b16ed048e63390490d7608ba08fc0010da6101c1ff904d0d5a452c322823f0e0e160435d829a814f0fa47be80db18ce0f944c78963014e075c5be41159efa0fa4207839d1af23e9c124861f0bb5034600080150b0a14842058537078615b410f80d105ba045408f82a9063e249c133883d128a24dc41c840f025205ac6368c4718a2140c142411f87b6024c78d8b188127024c287411585ba0f0c1d080db21d20dbc633840f08260f9c0368ac70ed61da43ab871d043233b46188cf90dd20e64094882c81a3000420580d104ed041e31284ad10d617ba068c00108163df406d8927128a24dc48e8129014e2d4205ec33b02a61b04231886b10ee0e242078fa6802b029400a81fd1bea0ccc1cd83ff08260f641b480d1017a01d408a8c6681a30ccc1cd8369046607f41ec8aed079237d4052894f128a24dc497891d014e0a4415b91a50e7d02f60fe83d907fe0e6c188801b18cd01d682480bb04b63ef4564401b817602f4010807500e6034200ac0a50d9a) (ReplayFast.packedGroup 6 0x94439c85c6851f16e4366828f114a18ec3f187e11db615bc3eb40bd833e02f2126c1eb1205065e0cb88a084431b0410d41c1873646641c386c11be506e61e983e9049a0e6c0fe8df31f5100de23281c10442155200fc9150d6200dc0dc90a907ee23644898b670526200c3fd86db0f8e20342cc888311fa237c0e084a70cc6007c48842938d6224043518e9c8373242c01b859104f6236201bc1b9006e07042ae918511be245448988ed11fa1ac414983e11bbe0eac408890f0ebe3dec77988e70c120edc1e48185067e0c0c85485210b021a7c16343038b1a242a0dcc1b912290c061118dfe837300dc0e085690ace019446f891311da237447e83e11f86184c40a88e70e8e049c06088d880cb01942fc83ef195e3d4c2a384630d0e1a5415181b8806f244c488890111da1a8c2ae86b30c9a1b1440186db006e178c227824f122a0b041ee83e31baa236217fc5150899070623281c085e3189c30f80f9025102ae2d285a90b42091200ec8ad0155001600e800484c30074130424d803a0932122c01d048908a600e82288027007400940a9803a02a2171c01d09e90b8600e8a4685b3007470a42a5803a0a9216ac01d09150b4e00e86fa837f00740df41b9803a06e2107c01d041d0b3e00e84ce858f00743834259803a22020d4c01d0671002e00e800a817b007443340b7803a219203fc01d10c501a600e8e1a80cf007442d4065803a215a031c01d0951013600e885480930074403402d803a00b2023c01d00fd007e32691e91f1a199a00ec047009a0074279801f016e0b1c032806300ce01a405288311056164c420401f809a01242aa80b7003e02f4415801d009a011c2d084dc817b007456a401f827a0b1a00ec01d016e20fa00ec01d0b6214aa00ec0bd058e018c00f801d00d20b3c1f681a9013a096485485210b3e35f428942cf803e02f400e883a817b16c435a83ff058e01c45c584c71fe902de0268049016e155444b804d059e2b5405b8049017a169c64b8d610a86326205ec0b7009a011c02480bd190214ec29e81d517a10b3e0268049016e15540e182ce816f02dc034806505a642a42b542d38386007c00e80470092068c2d783f8816f16bc032801f026a0b1c00e8049008e018c05b85a116c10b3e1d488790b2a226a164c1d117d10b1e1638819105216442cb85991042207c40e825915aa167c6bf42c787e2088c29542c38b320c72160c6b11f023f0a0e0cedd1bee09f435e865f22aa3bbc00c85250ad20702110cedd1bee09f412c814d0a16088215fc8d104090016002886900e90ae633b8074856f078c0ee8c9084cb198c735423387f229cc1194261a18209942fc866104c20a8c231888b110e054c77242b588f6173a158c8c311a624342c788fe855b0d747d542a78a7a0512146c15d1e25082e24184470bd6082a145c2d1163e2c84638428786f6035a142c48d0db10a0e701918084ef3ccc0158f9e84cf0a244264201840230f212fc473096a1dc41ab424d800a21f412642598092397a126c3d31b05092674782f0848f18e48944245802616ca121c3df07ca23ba037c06f03fa29cc120c39b0c0d08f6457822b0c0d08ce1198bb703c2303a119c1d503962ed2118cfb109e6197c8fd4039857e00e2036c30900da0c241a985890b2224ea114c4a9241200b2110c65f1d4e3e2423285f30a4a12a2009c5a5002501b61a9806c8127024c355421f81f239720c5c591030d06260c4818b125d00060009168843b000473d421b8002302210bc001209d046e000811a8413000421341fb800241aa0f2c0011065077e000860083b700048de41d9800217ea0e3c0010d2506ee000840a81af000406b41b9800222620d9c00113f506be00087cc834300042734199800240ca0cbc0011e81064e0008fae831b00047ab417980023d6a0b5c001071d04a60008b62822b0004319407580021a72009c0130b0601d408a890a82470a4c1db411580ea004c2c18115122a164446c85890302241a08ac075122a164446c80d18b1201ee13d890680eb004c2c1807501a201ec09e895280f705ac009858301a201d403d859913f101ee2c181c314121a8c7678a21144604544e583e30d8201ec78086490e022044227824f07261d7c3fa8e2b1a360e246c487ad0c4e101c1ff864712f104565118a210d46045440a88130db61efc8a69145049e0e4c19d8178822b0004510849d0d62220c210899d05d220cc4da86430d8204a42fb8149186103460c6816b00ea004c2c180d1022a205440988110db61ec40918e611d9e1ac409e87bf0f3e251441e8839125e256428c86a303160d4476d85ed228a15c419783310d6e0e6424c849b082d045608a8123827a061a08ac13d0d622514497895d034a0d443608ddf124e0f74454839b0666424c39686630d02032c539814d07b238ac3c1850f0f920da2068c16b00ea004c2c18e610246205440988110db61efc08a8ecf01a225644a2895d22464534351832b049e45141c981798d82392a091c123022b04540c3412380023b3c24e80d112b225144ae8df90a320f741a0817912461a0441980cf0c86216c0914179928a1a8c6fa8f7d124e24741e88178831b16440b541878b1a2502095c153040d045615583ed1c0200141e9820f1b7a3ab40c9812b032e0452068c3ed05560f4c7008ead14860d0c068418187e2)))) (q (q (ReplayFast.packedGroup 6 0x1c2412a825704da0b741728b0d15ce297449980f7090636dc57f8a9f08aa3cc426c8fef147901160088adb005a2c142de85b915e209bc12a87330eea29cc538804515fa011e23c8032808b2bc40088adb04de16f42dc82550e662c345398a71172a003401f827715a100fe2de85b7069a08ea008c011161900ce2dd85b70a5e10fa008c37715e20e141bf8a330b7a16dc0088077070a0dfc519868500a601540238ae7002209f41bb8af1005a2c14028804508ea017458080f1007e2bf42148f33115e2b446cc803314e20d34371405d891a21b455b80ed007e2bf488a84c1160d014e0238ae7002209f41bb8af1005a2c1402885bb0b7214dc2a78aff008a11d422b87850efe1d6c6d483451b3229c401880df20da2adc580848d10d9011e029815302aa053403f8b0100ba153c2918aff008e03940758a5d011a28f202ec05300220ddc578838506fe28cc2de85b70442017403a405380220ddc578838506fe28cc2de85b700a601de03a821b00bb19dc6cc8ad114e20d340a1823a80a70e141bf8a330d0a0474029804700ab2bfc24186a680a70e145198053160203bc0728ab714ba07cc08d405381ba09f4246886d050a2adc0a580e701c228f452e82f32009011e0168b0508ea0114008837715e2014451985bd0b6e00fc57e8209115e2b446cc803314e21b941a68acc807f00b45828475008a01442dd85b90b6e00d403087870efa115c2af843e802309f41bb8af1070a0e041bf8a3300ae051c13982750d0a04745688ae70456082417a8afd002200fc0298aff10022e34125816f0ba201fc023807706520aec17682e303be04540df84ae80230474342802d160a014451985bb0326053457f807f160200442978b0714e23d3c009405383b60b1c21740478b7616dc03f8933008e2c0452e80fd09be28f425a84a2805b05d4016805315b60ddc57881470a920592029c02d146609bc135805315e22b4458686c10a920dc424781d880a709bc5789061161900b60298a71006205d402885bd0b7200b456d804304aa1cc402a8ab700ba024452e80e10dc211bc2b5409180ba015455b85bd0b7200b456d82550e621c74399804300a629c401885bb208e2a7c0d5810d0dbe021451e809103860852048ca33031901762de85b9005a2b6c12a873b0f0e28cc2dd85370d82054c0aa85490a9a086c57f908108b22c0426c84e314ba3c94736821f1f4a160415840558b7a16e40168adb04aa1cec3c385bb00aa14dc2a68aff210216b458040558b7a16e40168adb04aa1ccc021805314e200c451985bb02e22a7c08680550dbd00b6016805d156d00b61c08af900a60ddc5ca8af114e205d4016816301222bf40eb82110e421d5c16d815b15a102460ba802d07022be4583809102cb417c586416381de03b45808ae704f20b52048c05314e200c4028854d15fe075c02284711c3203bc2cf8b00805b014c1bb8b9507020dfc53882ab035606dc54f8b07147a046446b86bb011e13442a483bf1f4e42f4048802d0c62132c218415ba3ae2c320a3ca3304de09cc56d8b0d15a20dfc1c282b880bb168c583405b84da2b9c1698b0c80a7016c0298af1146609bc02e405b9b3228cc2de85b900b61cc412a805d95b60e1406b405b80a60d1457880511b61014e519828680a316f42dc805b00a22adc0b1816902ba29c45788a8906ee366456d8f2900a50156043808514ba066451e40538b7a16dc029405180b616f42dc85b700a22c140b3816102da29c45448af106ee2b6c12a8733001a3664029c34506ba0592028c05300a2016c51985bd0b7616e402e8a8902b6057c5388af100aa051c56d82550e6600340f68a9f021e1b7c043808514ba063451e41ed8b7a16dc8f587c503d9051e02e8a8902be2bc40ad8a711466051a02ac05d1512057c578815b14e228cc02a815995b6051e1bc80d680ab070c0af8af100a6014402d81590b7a16ec2dc85b704aa1ccc39a8739001a1be4389805514ba03d40f78a9f021e1b7c0a38081010a150c51e8aff20b61e341548281113a2b4202ac00d02be2bc40ad8a7100b616f42db8055010e020c54f8a3d23d6368c0f6c34502cb08ec56840558386015402980510b7a16ec81c86df15f2043c0f88a9e80bb015402d85bd0b7201740e181ed03ea07cc54f8af914ba021c0b28adb04aa1bf481c416594660ddc1c28af102ca035c538405d80a6014402d85bd0b7616e41298a5d00ba042408c8111153e29c404381650dbe2bc4399837704aa2b6a02ec05d00b6056451985bd0b7616e47c884d11b7614dc2a48aff0436115c3c2873904aa099a129c05d00b6056451985bb0b7203d41298f9109a236ec29b854915fe086c22b87850e720cbc133cadb06ee2bc46cc816514e1094e02e805b02b216f42dd85b9005200840a989bf0222035416e8a7109b20594578837706f62b6c129873b0f0e115457f848104ce2142197c5bd0b720952193cc0703ce2efa190cc9103ce2ff218ec31d03a207545ab818d179d0c766428b7503ce06345f4421d8d1e0d5410e41dd863a07840ee8bce863b2f740f38c76863729cc06b855683730ba41e983e90372158c0fe88a7038108de11b87eb11490c5647e83150606245218ac8fd122a164c2cc890711b20c4600f90be84f709ec43886ce8613093c79f43078a5200b2182c6370f010a4e2d3801284a3) (q (ReplayFast.packedGroup 6 0xb407a81f707de380c0694011805a29cc0088415039200fc0878033058a05842078cf7008620d45bd870b0e3a08642098c00806700cc0088415005a103c67b80450066004420a802d124200fc19284131802060c32980d70cfe071c0bd810f039233dc41a81a70e260d143a682ab026e011c16e82f9062e0aa42504047804214d433a40438022104c0198011082a00b4490803f008233dc0af810f039220d4388870d1c76011404281ad0e160ad43f68047008600bc0c18c012056016425881ff1a31011e07c83610dde3eac60082a9057a0b3459e80ad03423444258889e808b09cc13a80430dde060a01ac47b0e221c2c70b82b501de2dea008c02d169229cc7f28345006a00cc00882f3047900d620d8b48806700d420d802d008a00d40238386802314040088032808f07cc0e04011802206d45d28d46806b00b40228b4906b233dc1b0804304e60d1453981c9006a00fa022c02d008a2d246cc840f070d01167f2802c808733740d68b82807f2d640d68c8c806700cc5ac403b891e1b6201ac10f02be407a019c1b5192500c60c48952805b02fc016841502a229040da8b4e805b30745b581bd02a2105405f401196b22e445b58bad034e2e62006c035007e00cc57e8a330b72010c5828487001a00c445b8a7102f6035c35e856a801b2c040168ab701de010c582803315fa004454480510b76011451e8047009e29c408581b704261c7438f877f0e1600344f38fdd15fe14dc01d404f80a6013a023c011151200b40e88ab6808b013c0198afd008a03cc2ea8b068077109474c905909b212c4723805f161a3ccc830803a808b013c0168ab7160200445448a5d039a014c538810b008a020c51e8b07160200cc57e80111512132c82c8aff0a86011a029c043202e2c12027c02d156e2c040088a89153e043c0e2804f14ba021c022404f953e014c0408085147a03cc019804f15f9014e0168ab700222a240e2810f008216f42dd86df0e1a0a32027d063160d011e2dd85b90111010e021802d156d0116072803315fa0044544804100a216f42dd86df008a1c3426c84df02822bfc29b8e98808b16f42dd80c4808715741068042806716ec2db8033006a2c1423c8047087a29c42588b07008a2c0425a8a3d1682004a022c035007f0a4c583403b95e200fc56840358b422c1a019c03308ee2c0423c8b050b3e2c1a019c033156e1dcc385877b0e5e1df401a80111512015402280dd0076015a022c05b14e200d43be8053160a0044544804100a228cc030804515ce09d4136815915e101160088a89008201443be803500c209a40298b0500b629c40bd87730efe0b54580804514ba03dc3c6804e80af0a3454f404580a62c1402d8a7102f600cc55b87770de61dcc3bf803500ae2bfc02280fd147a0acc80b8a9e80af16ec2dc805680b700d43be8033156e01543b9870b0022402c544405789be115202ac0111512010402881c5039a073c54f8a5d15f21bc457380ed00c209d41368af106e62b6a029c0330aba010e0098b06807716f42db805701da039c5738a3d0c7e19c4154823915a100ce3bd8739006a010c0198053160a14bc53881771e6e00ec54f40538ef61ce402187770de61df43b9803500222a2402080510b7a16ec2d68b0100a6037408080f501f601845738a5d147a016c13a8271205e020c56d8af115a20aa436e82ad021629c2029c5ad160205fc3bd873900861dcc3bf803500222a24022804fa10e2bfa022c77d0ef60044544804100a216e4240878d04d201840788ae7009609fc56d804f15a1010e2dc847908ee11c45828b01161a2bfc0bf8103050a1f2456d8ba915a100ce3be87090eea1e443b9877f006a004454480410b7a16ec2dc803314e2042c79e812f0dba0d1404082ab00862a7c0228a3d0106028c0508a5d02fa136422a8aff09761414580404580661df43848011151229c479e85bb006a1dcc02085bd02161b74097834505561dd43d58043153e41742588a3303f629742dd85b7008a2c142d68b0101ca1332022c01115120144833404394e2004451981850362021c51e8ae114b900ce3b9870b006a0044544804100a228cc2de85bb1e9e042408986dd00662a7a01dc7730e160044544804100a228cc2de85bb021e1b74019c087010a297451e818d038604fa016c5a9160d0046028801115b601140b9837515f200cc57e805314e200b4134826d161a2b9c034810101ee03f455b8a5d147a06dc0e982e5018500b60298a71006200cc57e804502e6004456d8043005a2c1402885bd0b7616e412a873b0e621ce43c3805505020174573803b160211ec2e786e7147a037407780e508fa2adc52e8aff03e63c9426c845480771214082803a80bb011402a82810b7a16e40088adb04aa1cc438e805314e200c40198afd06ea2be4021802d160a01448368b01090a21b401d8ab701fe03e451e8a5d03a6103202ac5bd0b72004456d82550e6600340198afd008a05cc0168b050b6e2b4444e82a900aa11ec5808b0d00fe0a2457380b9055e28f202ac5bd0b72004456d8255008a014c39c8a71006200cc57e81730086014437380dd05b22c32029c04500222b6c2de85b90b6e04446cc8f11068a2b441358f2a806700cc5398a70806700b45828479008a0dd457c817300222b6c02885bd0b7616e429780330ef61dcc3be87390efe) (ReplayFast.packedGroup 6 0xf8c5ef8ddf1e021c047af82c104ea2054409881108ea03c40b6875f115601847b7832d0f0e3f3476d83c123aa108c26d9054818b1ac432786cd0c0a18dc6198b67121e3dec473832d018a23641f18ddf102620441e0875f120e0edc8549118818b30cc31b890f1ef6239c1968b670c6a03141e4864f0d9a0fc406388df23520f8440987010c920f041c9824f09f2241a063d1cb07e608fc47e81a9060503161d086b1018a18dc619890f1ef6239c19686090c06237c1ee83e311b2088c1f988fd0b26241c0aa8311003e008415f40c5904e208c35880c311b20f8c5ef8ddf1e021c047af82c1102211d413a80f10f1e1d7c45587491ede1f9c18b40c38c9e0fc411180c30fc6204c8a9866723520c3427e88df233a091447e801f0b26241a061c6b10c9e1f4c3df914d22761b14127844f1baa14ec48340bd8a4202e62538098815b04f405240a38156450a04cc0ab0af101f60f382c880db0a84757405d834a1abc0898130800b1b4c183800480a72e2c0cb8b1a809300e4539805303fa0122029c05303ae078c64f405399f6072c65d40499dce31541008aa5045e070c0c6803914e601c403688e700a6187c3138631053a0a5c14c81290366012417d8073083e0b441bb837100fa23b4116832d1e7e240448591751221014e62a8201154a08bc0e1818d007229cc038806d182e014c07b831f01a626fc02e8099014613ac122801f21b9028e186820113ee3d8448740538402305c62a88e7083e014c1c9805d0d4a1c0203ec61f0c4e18c414b802f036613c420f819306f6085a036c0ad014608bc17981c3045e03dc1778f25007229cc038806d1ad20ac2036c07d0b0201b2056c1c3007208bc792841f06ee02ac5a482b1032201f42bd40a3845e070c79280391b8a1f3c05582451692007a050c22f1142022a04ec9990b2e248a028c051069102461ff8b8a80671b5479280d91cfa3abc5a480bf00e600cc1e3408da14e068c08c82068017002c17b857881133dd411b8347051d021e04382c313f2062c502408792a6061c4b0408587360ccc35f83ef225901161f78d7f1af61b047498029222e038c016809501960112041c1e9022d020619686a50fe101fe5f581eb03ae2f8a03bc16b182501d62a4822080d73f94063406987e20c0202fc41503f9017646c88df1b06090a02dd0a9094e1b4c2c186431f2e370470e86110a0e1354189808f0242110c0bc82cf1b660a7c8024059867a464a02bc1dd03d207ac0f18bc480ab1b0477f838a80a70a5c16b861b051501464be8d2b069e34fa027cfa71579005600a80cd12c1013608986410535008601080270d8204aa023c047009a16442cb8972809b25ec2c58976808f247c48d8589123101161708b808087165c46c40418ab215e201fc195122900ee0648b1a806b0aac06d40338d0e0872018c04d017900be31782f0805b07e472440298b3e0a4a012c6d10bc1008e1908327037a2ce40f38b56802f0adc65d81e918e9003e0f481eb1799000e0118003031a003c00b8025081e298a012c003004606343c1801707b210546cc8a7e8047000c3c1801707b20aaa00bc00f00061e0c011820d1616063400b82aa8047000c0118aab1952088c0c6402380061e0c0078ef100460aac093809c804706343698010802f1aa41cd8bf6802304b4018400f80060fc431140038022003c654802d00060aac5a48359197205a41b08cad04e62dac0738345038637aa007c2230007000c2048011005a000c0078177002e00840e08136802f004400b8cb5005a000c0078cb1199229cc63c826d16d603a48c08025199e3d3c5398c790046057c20d8cb8804704240148aab004611ec2398cd319a233342f480d6804b13642d684e900863342011c0410b961c440f4813e802f1074001400f81ea05dc539800f0822101417980d3004600841208136801f2dac1758a7318f203d40bb8cb501d216c46678cd30db231a42418ccb199a14fc12f84d90505000e008802d14e631e45b58ca9169200cc1a2836106b232b465c8017000600940c182af001e332417e8dc5199e09cc073815d008200bc555902108f6334401a80d6804b0bcc6c34003802e00440168b4900660d6465c8361195a09cc1a28ca9155629cc63c8b6b004a333c0018cd101ae00d465a80f704f20bcc35f9014806b09cc073815d008200bc1579021001e11cc6648ccd19a60bf42a5820a804b005c008802d169200cc1ac8cb906c232b41398a7301f2000c668817b0076334a00bc011005a2d24019835919720d84656834516d632a45558a7318f205740208cb1002e334406b8025006a333c2748bc1199a150c0a2906f0e2500d601a847308ee3334665854b007d00d613980e7005e4082012c22718f209cc65480e702ba01042d58ccf006a11cc23b8ccd1996152c74c401798f232c41398b6b1952039c0ae8041005e000c0228ccf01f2371416e88090e621b84237856101aa37140128099012e005a022c22704e611ec01ac2510d420b746c38cb480072dac65480e718f20574020802f09b2000c66684e9199e2f0401a82a6802f01045558017199a41d42348537237e1794375811508f2130c665404380063332019c02d027200b4084801116d632a40738a7300663bcc0164033978231e4654815d19a214f4387806a8023004401982e6807f05ec83240338022))) (q (ReplayFast.packedGroup 6 0xd4021818d023d018601a801700c2008400b8d99008a001c061809a802f10540228021000e005c0f081eb081232ea00bc04500ca2f6c0108aa3031a00d40038409002e02ac6cc815080cb011401a8021000e078c204801717fa2bec6cc81991735011601a8065008a019c01080070b223152032c225083a08041e4806900d61144032406b96420192034cc55006a0084003859100cf26d41e689ca80cb02ac2be40458042001c03586d3006a01140c68061815602fa022c021000e01ac01a822f01560242021c0350042001c04d8c7b1b3206340384035801a00d429088ed11ce0cb40108007122a0c541f180371e3e0114488818511be1d9c6d040358042001c015c90b0b222452010c2ab001a088c188801f030100560dd800c8023237c18788dc800f004436a80150d823df40dc891d124e001c0438521215202a478d831b11b224dc4a280ab08cd001e00a80bd000e248c0088f7d0372005446c803512c20184358803712b2249c352891d12a6031431d91ff0111001e00880150d82258403086b1000e13641d08ddd07ba14dc16e8e2300ca0f9c3b6876f0b3a15b41a08ded0042033c0128067011a156c057856914b1008633190e9082639aa008c01512c2018435880071bba22a40218021015600ac0438e0911b20694008800319a6096c8f885fe805714844218190800f0314003892f0676204c3df88150db60054360802b07ea0c2c4ac914d049e0e241c981b9228a1a94493402b800e24bc40a87c712463df4452891c800f20443af88150f8e258435883a100560314003892311523104653812306560f24493830512ae22947bd891c800f0314003802b10261efc40a87c70db6204403080150d82258435886cd00d20f7403789590b7245341279199124e1a9417f808080df018400a918504c218ec48e40698ebe254c46c875d124e1ec400a86c107620f241f78b08800f2364408875f12c200ac00a81bb124e0cb462089230d621a9440986cd079a0ed43078291052a1fc448e918512b225141e6832d10261d4440a86db0a66147428d8007229a0312015c0c5005625143518185102620543e38811002a258435880690c1e0eb428c8953037635ec053806e805706141d08813002a18340158015092a125c4a08d7b12a501a60c288150f8e00544b080cd0b722564042806912a600dc0c34069802a35ec0344085830a005449b8f7f0109033640a89610d9a01840c283a1102600543ed8639005724dc01580a7928a258435886cd124e0cb404085d90a2a15fc4a9402b837600aa042c3a10055018600a89610cb6196432a8923128238244ac401592c2399c00a8061030a028a030c06101a6204a030c061125e253c4a288d90372249c05391f280c3018406a894500c22584358918912460e844a780cd010a46141e54085810a0332030c94f002a25842c98941094e25142af832d124e19cc35891891246198c04289591a8a0184401868d0db635f4014824881ab034c4b086b12312248c4a78761076a0a4448e9185019a2512069c94f234a2512066c9610d9a25642dc8f14817342dc20f409d813a269c0668923133a166429080b9132503362c88922813b02744d3407d83d201f2005c3f70015032e155831880b702941fb800c803b160c02d801c819302ac12c406b838601aa062c0c512ba032409e8912818b031451185911461031606480c512ba28c42cc80bd140503265188a1b0b12165c511895d018b006c4894059818a33ec0f58be680a31064055840700b200347d380c90fa2239c85e90b100a1032620383431bde04d486483d7129501662038058818f04640908a63070e30dc33a40c583ae366a061c3ff007102c60558b1a804b07e4012407b812a04640fc8fa704523b8c03990e91b6d019619180cb04c900ae00888d8800b0a7c1518004804f18c4013802b0a22174c08340618d621b143fd880d00f637e2021c55d12ba251435186c10086248c0328927066601844ac82c100f7267c1ee8a1e80cb010c49189450d4624bc4ae86b10ad2159c2ae832d00ca256436285b910061ff486987c712a642a4022806f926e01a6123894080c3157465783dd0581010e16e89610aba25744a288a90d460b02012c0951c0d006e15581bb014900364838915004a003400d83d900de0fc4021401b8d7223b401288df11ce182400d8912804b00348c2803d1225003648a86b911da244c4808517007a157c03088df010a239c10083db001a0092030c55f0d46245447683e10581006e0308345040224440348b9d07ba23b41968fc307e2461440888d911be1d7c3fb890b062a478c00d406991da0cb40308911068a080448a918511be46a4408875f188201ec18a818523c601a488c88d880f723b41a2820100c22444196918511be24548d4881307c21ac436889070f7e1a941a289010a2e439458987f106963bcc53a40618bbe00f45ce405982aa007c02a403d92221ac4061806111da01ec46c805911be00f40584059910620543e380c4807b0184476807b018e129c46c83eb0542198c0f28635007a200c8a283930b2e379c0058907033e0674360802900b208a201ec6db0f8e45348a9824f061a00f2063c8d90b22242a062c8a51efa237203dc06111da01ec03088ed07da21c42c4890a81871a8c48040618b72209c41186b10c9e1b3406280c311b2) (q (ReplayFast.packedGroup 6 0x4003800b023206e4009800d0345006e22e800480130f7400d80c500120014155820f0149002600383dd00363e9c0048011083610647be8049001a007401a896902320ddc6e7888a803b001c1ee8049001639f45d881d703d2027432f803700f631fc18780468037103c004c00907a6004e008800505560004003800b07ba10540558013006a2fe46cc8060802700141558001200a0062004c00b07ba0024111800106760efc79681191f5100261ee800900250056010800680270cec8b1400987ba3df4008841f1182252c055825d00963b9c06381051bea16cc8718008802343a420a80ab001600147118f7d002a001c17483dd002200640308a73002500660028007004a0062006c08f012a0032004c009000900667f18082802b0ba4155800480270ba4155800707ba00d2008c2e9000a0aac00383dd0f062fe401a400d800a00d4539808a800b03140088013001a00141e983ed1c0201441cd80b91729004e00281270023001400881b911d900461d080130001001600b8f7d002a005c473891511ba00f4002890f046a182c18684930021001600b8915007a00642fa801b05420fac00284131ea5006e47386a5002e2454358864f1866237c0088f7517be0e4c1ee83e506761afc1c58389000e1b2c0a785e70972098c36c827b00c613ec07c84f08033005c48a86b1007a237400c88df003a220c00d8006803b237c48a88150e8e007400383e501821f7418488fc803b005c48a801b87ee03444854019922a132401e4015802e3df401f803d003200544834019806e0c5200ac0171efa00fc2c4800b1215001600b8e7f0d360c540028019121616244834013802e00540d2400b8036005c005801300b6000485b805e8037004c02d8001033a0cec1f4800b0156105405b83be8027002c0dd85210d8242a400b818f06763df435683e90b5e106c09d838920b23eac25c85db0c3a0262005c01b0376005c1fb8001033a063c3608521000a1ab400582450276004c1898dbf04b2009c4aa400b803606ec00b83e907ee00040cf90a91efa02ec00386c102920014055801f001600cc1f48061003d006e02d801b000a000472e821f16fe091200dc01b000e02ac00e8a988037007400d8202803b016c0008ee3003a01cc08c8029184218fa014c0011dc601cc1be83751be60fa400b800d00ca0d9a00ecdf3000e001436980010232235c7718245002601cc10f8313003a002c15280311af200a40308005016a001a014c0770c7e0b2c2888664803b0004003800d1142019a002c02b014602ac1898d7d0d3600a400290b70836105402783670062005a002c0290056007406280ab0626028c6be868d000a02f4369802f007209141188b7f1d0d00e6294800718262ec40308035001a055c7be894b002201fa017c00701ae29cc1228bb1006900a601580ab014635f43468005000e1b4c204802901ae29cc1228bb115310016331802b014602ac1898d7d00160fbc3468529002e47e40028ec9161100ae051801b8036066c00a80168043428401a4003834a0082000c021000e16bc015802f0002005c1cd8055001a015c0558002805f00ac0178017004210546b6402f94e607f420a802080571024010c007004202ac5288aa50c3600ac3168623221e19ec26a402b8da616145e44021800e00841198125045e00a61ff83e903fa005a010c007004229cc0264021831a01040148017000e00ac03a801f00860082015c0170376004c05f802a805301040c68039005202fc0178021003e0fac2aa84e91b8900be01c804106763df4017854f0aa212ec0d7809709420f1201cc041008a091419d854d005f00e401783ff07890116020818d0042091400f804387fe01c2020c04100860112026c0ab1781011600080168087010c0208017048a0fa46f28fb7005d010e020801718c200bc6f340418156063405f81b90019000636a80071bce0fa4711861f0c4e0084000805680730cec1e3802f8c4e18c403682a1005e13c201ac043005b01f45e781d51909008601c8205000d005e0168409005a1054016841d0042005c42380410402011401a87b503f60a2a01ac02d083a01041008035009a0fec76c801723d600840d28007003a032c82e8022809b010401080070b323152020c02d002e0084003804102fa0114007c00f0641011600b802d00422af40d28171023214840644041805a005c01081a5094e01040b880ab1b7d0106010802d0836005c05581a5094e0102016c021006a005c022804d005a08040d28059083e369c02980ab0af214346be861d0c4a1d3c0654059804200d400b8045009a00b4100831f2142032c7f18847000e02840458119013e0c72016c847000e01648fc802d031a044c049404d8042005c4238007009a1aec0c680ab1531013602680450042005c01a806923f101362038045006a02c40228021002e2af40038d9902662fc403c8201230e0132034c1130161014e0d288470d0a1a342ba805280cb069400383ff015601848fc8e5d024235f2022c021006a005c0228065000e0ffc055806798ca01840f4802d022d01967f1801680c3093463240458042005c423818d0d76027c1ff8007063a010e03e81d703d62f1a00bc021000e005c030804307fe2a940c6822e8087005c0228021000e010c55181cb1575010e00b8021000e011404d8d9900c2) (ReplayFast.packedGroup 3 0x280070006088c00381b90002002c0d24003815a06e40058002800f005c15580070386000400681c303720fa4004800f015600b400286d5031a3f8c01d400f800a070c0dc91eb1efa422c00683e90012003c84687b4801f1054011400d801a10540e181191b06002c796400d838600340058bf8801b29cc00283e9001202ac63240098022002400d80010f6a0014003800b07ba105420d8f7d00ba0cec1df8f2d0232003c01f83e5016500261ee801b0002001c00580110156003400a8035200a002420f83d30031002600d800707ba004400080150012103c7d38fb503ae07a404e8c7d05be2baa006c3dd0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23170 : (runProg 6 (evenMask 217) (s23170,get4 s23170 0) p23170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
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
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h47 h52 h60 h62 h64 h78 h91 h96 h106 h112 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s23170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z5746 u127 127),Z752,Z752⟩,⟨(R u96 Z1637 96),(R Z7023 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2718 u120 120) u124 124)⟩,⟨⟨Z175,(R (R (R Z4582 u62 62) u106 106) u126 126),Z175,Z175⟩,⟨(R u68 Z1010 68),(R Z6162 u52 52),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z7191,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1176,Z6545,Z1176,Z1176⟩,⟨Z2042,Z7448,Z2042,Z2042⟩,Z3412⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1384 91),Z6796,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2347 u111 111),Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4020 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z792 96),(R (R Z5830 u62 62) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u1 Z1663 1),Z7068,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2742 117)⟩,⟨⟨Z230,Z4630,Z230,Z230⟩,⟨(R u117 Z1064 117),Z6254,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z7298,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u65 Z431 65),(R Z4933 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1213 96),(R Z6638 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),(R Z7481 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3471⟩,⟨⟨(R Z646 u78 78),(R (R Z5305 u62 62) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,Z6843,Z1447,Z1447⟩,(R u128 (R u112 Z2492 112) 128),Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4118 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,Z6002,Z899,Z899⟩,⟨Z1744,Z7109,Z1744,Z1744⟩,(R u53 Z2763 53)⟩,⟨⟨Z301,(R (R Z4718 u120 120) u127 127),Z301,Z301⟩,⟨Z1113,Z6322,Z1113,Z1113⟩,⟨Z1961,(R Z7358 u46 46),Z1961,Z1961⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z515,(R (R Z5010 u62 62) u126 126),Z515,Z515⟩,⟨(R u121 Z1279 121),Z6736,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2200 47),(R Z7725 u52 52),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3531⟩,⟨⟨(R Z677 u46 46),(R (R Z5540 u62 62) u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1496,Z6895,Z1496,Z1496⟩,(R u121 (R u117 Z2544 117) 121),Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4478,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z956,Z6082,Z956,Z956⟩,⟨Z1803,Z7139,Z1803,Z1803⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z339 4),(R (R Z4783 u78 78) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1135,(R Z6434 u46 46),Z1135,Z1135⟩,⟨(R u47 Z1986 47),Z7413,(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3325⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5056 u62 62) u126 126) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,Z6768,Z1331,Z1331⟩,⟨(R u60 Z2256 60),(R Z7823 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3593⟩,⟨⟨(R u47 Z720 47),(R Z5679 u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1568,Z6933,Z1568,Z1568⟩,(R Z2634 u52 52),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z756 u111 111),(R (R (R Z5766 u62 62) u106 106) u126 126),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7047,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u1 Z192 1),Z4590,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1016 68),Z6193,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z7196,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2935 121)⟩,⟨⟨Z387,(R (R Z4875 u78 78) u127 127),Z387,Z387⟩,⟨Z1180,(R Z6554 u46 46),Z1180,Z1180⟩,⟨Z2060,Z7455,Z2060,Z2060⟩,Z3420⟩,⟨⟨Z603,Z5227,Z603,Z603⟩,⟨(R u91 Z1389 91),Z6819,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2413 47),Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4048 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z7073,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2747 117)⟩,⟨⟨Z249,(R (R Z4644 u62 62) u126 126),Z249,Z249⟩,⟨Z1076,(R Z6278 u46 46),Z1076,Z1076⟩,⟨(R u117 Z1913 117),(R Z7303 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2956 57)⟩,⟨⟨Z459,(R Z4951 u127 127),Z459,Z459⟩,⟨(R Z1231 u120 120),(R Z6666 u52 52),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2128 121),(R Z7510 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨(R Z650 u78 78),(R (R Z5338 u62 62) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1459,Z6850,Z1459,Z1459⟩,(R u128 (R u112 Z2496 112) 128),Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4237 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z911,(R Z6022 u52 52),Z911,Z911⟩,⟨(R Z1762 u106 106),Z7118,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z316,(R (R (R Z4731 u62 62) u126 126) u127 127),Z316,Z316⟩,⟨Z1118,(R Z6336 u46 46),Z1118,Z1118⟩,⟨Z1966,(R Z7366 u46 46),Z1966,Z1966⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z523,Z5021,Z523,Z523⟩,⟨Z1299,Z6740,Z1299,Z1299⟩,⟨Z2219,(R Z7739 u52 52),Z2219,Z2219⟩,Z3547⟩,⟨⟨Z708,(R Z5558 u127 127),Z708,Z708⟩,⟨Z1500,Z6905,Z1500,Z1500⟩,(R Z2581 u52 52),Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4512 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z970,Z6110,Z970,Z970⟩,⟨Z1814,Z7152,Z1814,Z1814⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z4798 u78 78) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,Z6454,Z1153,Z1153⟩,⟨Z2010,Z7429,Z2010,Z2010⟩,Z3353⟩,⟨⟨(R u4 Z563 4),(R Z5114 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,Z6774,Z1338,Z1338⟩,(R u112 Z2275 112),Z3606⟩,⟨⟨(R u47 Z724 47),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6937,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2647,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u32 32),(R (R (R (R Z5788 u62 62) u106 106) u126 126) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1646 96),Z7056,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u53 Z2734 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z4613 u62 62) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z6214,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1865,Z7248,Z1865,Z1865⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1189,Z6578,Z1189,Z1189⟩,⟨(R u112 Z2071 112),(R Z7464 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3427⟩,⟨⟨Z623,Z5259,Z623,Z623⟩,⟨(R u91 Z1393 91),(R Z6825 u46 46),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2417 47),Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4088,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R (R (R Z5871 u62 62) u120 120) u126 126) u127 127),Z859,Z859⟩,⟨Z1706,(R Z7080 u52 52),Z1706,Z1706⟩,(R u117 Z2751 117)⟩,⟨⟨Z264,(R (R Z4688 u62 62) u126 126),Z264,Z264⟩,⟨Z1090,Z6298,Z1090,Z1090⟩,⟨Z1924,(R Z7328 u46 46),Z1924,Z1924⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z469,(R Z4978 u127 127),Z469,Z469⟩,⟨(R u57 Z1254 57),Z6716,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),(R Z7576 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3498⟩,⟨⟨Z657,(R (R Z5388 u62 62) u126 126),Z657,Z657⟩,⟨Z1470,(R Z6870 u46 46),Z1470,Z1470⟩,(R u128 (R u112 Z2500 112) 128),Z3735⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4274 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z938 u27 27),Z6040,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1782,(R Z7126 u52 52),Z1782,Z1782⟩,(R u53 Z2809 53)⟩,⟨⟨Z327,(R Z4737 u78 78),Z327,Z327⟩,⟨Z1123,Z6361,Z1123,Z1123⟩,⟨Z1972,(R Z7388 u46 46),Z1972,Z1972⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z532,(R Z5028 u127 127),Z532,Z532⟩,⟨Z1311,(R Z6746 u52 52),Z1311,Z1311⟩,⟨Z2235,(R Z7785 u52 52),Z2235,Z2235⟩,Z3566⟩,⟨⟨(R u47 Z712 47),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1517,Z6910,Z1517,Z1517⟩,Z2599,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4524,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),Z6129,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R (R Z7168 u46 46) u52 52),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z353 4),(R Z4840 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1160,Z6493,Z1160,Z1160⟩,⟨(R Z2024 u111 111),Z7435,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3373⟩,⟨⟨(R u68 Z577 68),(R (R Z5156 u106 106) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),Z6782,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2320 u46 46),Z3620⟩,⟨⟨Z734,Z5717,Z734,Z734⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z6944 u52 52),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,Z2663,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z5809 u62 62) u126 126),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7062,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z214 65),(R Z4618 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),Z6236,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z7283 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),Z4912,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),Z6602,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2089 57),(R Z7470 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3456⟩,⟨⟨Z640,(R (R Z5283 u62 62) u126 126),Z640,Z640⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6835 u46 46),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u47 Z2421 47),Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4113 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,Z5970,Z887,Z887⟩,⟨Z1729,Z7096,Z1729,Z1729⟩,(R u53 Z2756 53)⟩,⟨⟨Z277,(R Z4706 u127 127),Z277,Z277⟩,⟨Z1103,Z6310,Z1103,Z1103⟩,⟨(R Z1948 u46 46),(R Z7349 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5001 u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z6722,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,(R Z7641 u52 52),Z2191,Z2191⟩,Z3505⟩,⟨⟨Z664,(R (R (R Z5413 u62 62) u120 120) u126 126),Z664,Z664⟩,⟨Z1476,Z6888,Z1476,Z1476⟩,(R u57 (R u53 Z2518 53) 57),Z3741⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4416 u62 62) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z945 91),Z6054,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1791,Z7132,Z1791,Z1791⟩,(R u53 Z2820 53)⟩,⟨⟨Z332,(R (R (R Z4749 u62 62) u78 78) u126 126),Z332,Z332⟩,⟨Z1127,(R Z6394 u52 52),Z1127,Z1127⟩,⟨Z1977,Z7401,Z1977,Z1977⟩,(R u47 Z3231 47)⟩,⟨⟨Z546,(R (R Z5049 u62 62) u126 126),Z546,Z546⟩,⟨Z1326,(R Z6760 u46 46),Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z7806 u52 52),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3585⟩,⟨⟨Z716,(R (R Z5661 u62 62) u126 126),Z716,Z716⟩,⟨(R u96 Z1537 96),Z6917,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2608,Z3805⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4552 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),Z6149,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z7184 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z367 68),(R Z4851 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1167,Z6533,Z1167,Z1167⟩,⟨(R Z2028 u111 111),(R Z7442 u52 52),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3385⟩,⟨⟨(R u68 Z586 68),(R (R Z5170 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1376 91),Z6788,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R Z2342 u111 111),Z3637⟩,⟨⟨Z742,(R (R Z5730 u62 62) u126 126),Z742,Z742⟩,⟨Z1593,Z6973,Z1593,Z1593⟩,(R (R Z2714 u120 120) u124 124),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z753 u111 111),(R (R (R Z5748 u62 62) u120 120) u126 126),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7038,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),Z6170,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z7192,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z378 68),(R Z4868 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1177,Z6546,Z1177,Z1177⟩,⟨Z2046,(R Z7449 u46 46),Z2046,Z2046⟩,Z3413⟩,⟨⟨Z595,(R (R (R Z5192 u62 62) u126 126) u127 127),Z595,Z595⟩,⟨(R u91 Z1386 91),(R Z6802 u46 46),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u112 Z2376 112),Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4041 u62 62) u78 78) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R (R Z5833 u62 62) u120 120) u126 126),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u1 Z1674 1),Z7070,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2743 117)⟩,⟨⟨Z237,(R Z4634 u120 120),Z237,Z237⟩,⟨(R u117 Z1065 117),Z6256,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),Z7299,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z436,(R (R Z4935 u62 62) u126 126),Z436,Z436⟩,⟨(R u96 Z1216 96),(R Z6646 u52 52),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),(R (R Z7484 u46 46) u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3472⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5308 u62 62) u120 120) u126 126),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1448,(R Z6844 u46 46),Z1448,Z1448⟩,(R u112 Z2493 112),Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4120 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,Z6006,Z901,Z901⟩,⟨Z1750,Z7112,Z1750,Z1750⟩,(R u117 Z2785 117)⟩,⟨⟨Z302,(R (R Z4720 u120 120) u127 127),Z302,Z302⟩,⟨Z1114,Z6326,Z1114,Z1114⟩,⟨Z1962,(R Z7360 u52 52),Z1962,Z1962⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z517 u27 27),(R Z5011 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1280 121),Z6737,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2207 47),Z7733,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3533⟩,⟨⟨Z705,(R (R (R Z5549 u62 62) u106 106) u126 126),Z705,Z705⟩,⟨Z1497,(R Z6897 u46 46),Z1497,Z1497⟩,(R u121 (R u117 Z2550 117) 121),Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4482,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z958 91),(R Z6086 u46 46),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1805,Z7140,Z1805,Z1805⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z340 4),(R Z4788 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,(R Z6442 u52 52),Z1137,Z1137⟩,⟨(R u47 Z1995 47),Z7424,(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3337⟩,⟨⟨(R u4 Z557 4),(R (R Z5071 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,Z6769,Z1335,Z1335⟩,⟨(R u60 Z2258 60),(R (R Z7828 u46 46) u52 52),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3594⟩,⟨⟨(R u47 Z721 47),(R (R Z5685 u62 62) u126 126),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1569,Z6934,Z1569,Z1569⟩,(R Z2635 u52 52),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z757 u111 111),(R (R (R Z5781 u62 62) u106 106) u126 126),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1643 96),(R Z7049 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u1 Z193 1),Z4592,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1018,Z6194,Z1018,Z1018⟩,⟨(R u68 Z1862 68),Z7197,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,(R Z6556 u46 46),Z1181,Z1181⟩,⟨(R u112 Z2061 112),Z7456,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3422⟩,⟨⟨Z609,(R Z5231 u120 120),Z609,Z609⟩,⟨(R u91 Z1390 91),Z6820,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2414 47),Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5862 u62 62) u126 126) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z7076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2748 117)⟩,⟨⟨Z250,(R Z4646 u127 127),Z250,Z250⟩,⟨Z1077,(R Z6280 u46 46),Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z7305 u52 52),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2981 121)⟩,⟨⟨Z461,Z4970,Z461,Z461⟩,⟨Z1235,(R Z6674 u46 46),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z7518 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3491⟩,⟨⟨Z653,(R (R Z5371 u62 62) u126 126),Z653,Z653⟩,⟨Z1461,Z6851,Z1461,Z1461⟩,(R u128 (R u112 Z2497 112) 128),Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4245 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z913,Z6030,Z913,Z913⟩,⟨(R Z1763 u106 106),Z7122,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2806⟩,⟨⟨Z317,(R (R (R Z4732 u62 62) u126 126) u127 127),Z317,Z317⟩,⟨Z1119,(R Z6342 u52 52),Z1119,Z1119⟩,⟨Z1968,(R Z7373 u46 46),Z1968,Z1968⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R u91 Z525 91),Z5023,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1300,Z6742,Z1300,Z1300⟩,⟨Z2223,Z7743,Z2223,Z2223⟩,Z3548⟩,⟨⟨(R u47 Z709 47),(R (R Z5564 u62 62) u126 126),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1505,Z6906,Z1505,Z1505⟩,(R Z2582 u52 52),Z3782⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4514 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z6114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z7158,Z1815,Z1815⟩,(R Z2882 u52 52)⟩,⟨⟨(R u4 Z347 4),(R Z4817 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1155,Z6470,Z1155,Z1155⟩,⟨Z2013,(R Z7430 u46 46),Z2013,Z2013⟩,Z3355⟩,⟨⟨(R u4 Z564 4),(R (R Z5136 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,(R Z6775 u46 46),Z1339,Z1339⟩,(R (R Z2292 u106 106) u124 124),Z3609⟩,⟨⟨(R u47 Z725 47),(R (R (R Z5707 u62 62) u126 126) u127 127),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1581 96),Z6940,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2649,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),(R (R Z5794 u62 62) u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7057,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z4614 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),(R Z6218 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z7253 u46 46),Z1871,Z1871⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4899 u62 62) u78 78) u120 120) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1192,Z6581,Z1192,Z1192⟩,⟨(R Z2079 u120 120),(R Z7466 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3428⟩,⟨⟨Z637,(R (R Z5266 u62 62) u126 126),Z637,Z637⟩,⟨Z1394,Z6829,Z1394,Z1394⟩,(R u47 Z2418 47),Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4092,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,Z5914,Z864,Z864⟩,⟨Z1712,Z7083,Z1712,Z1712⟩,(R u117 Z2752 117)⟩,⟨⟨Z270,(R Z4690 u127 127),Z270,Z270⟩,⟨Z1098,Z6302,Z1098,Z1098⟩,⟨Z1925,Z7333,Z1925,Z1925⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z487 u78 78),Z4993,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6718,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2159 u46 46),Z7582,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3500⟩,⟨⟨Z658,(R Z5389 u127 127),Z658,Z658⟩,⟨Z1471,(R Z6874 u46 46),Z1471,Z1471⟩,(R u112 (R Z2502 u111 111) 112),Z3737⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4306 u62 62) u126 126),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z940,Z6042,Z940,Z940⟩,⟨Z1787,Z7128,Z1787,Z1787⟩,(R u53 Z2810 53)⟩,⟨⟨Z328,(R Z4740 u78 78),Z328,Z328⟩,⟨Z1124,Z6362,Z1124,Z1124⟩,⟨Z1973,(R (R Z7393 u46 46) u52 52),Z1973,Z1973⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u91 Z535 91),(R (R Z5034 u62 62) u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1313,Z6749,Z1313,Z1313⟩,⟨(R Z2236 u111 111),(R Z7789 u52 52),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3581⟩,⟨⟨Z713,(R (R Z5583 u120 120) u127 127),Z713,Z713⟩,⟨(R u96 Z1527 96),Z6912,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2601,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),Z6130,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z7173,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,Z6494,Z1161,Z1161⟩,⟨(R Z2025 u111 111),Z7438,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3375⟩,⟨⟨(R u68 Z580 68),Z5157,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),Z6783,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2326,Z3632⟩,⟨⟨Z736,(R Z5721 u120 120),Z736,Z736⟩,⟨(R u96 Z1587 96),Z6961,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2665,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3987 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R (R Z5812 u62 62) u120 120) u126 126),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7063,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z218 65),(R Z4620 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),Z6246,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z7295,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z427 65),Z4913,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u32 32),(R Z6622 u52 52),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2091 57),Z7474,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3458⟩,⟨⟨Z641,(R Z5284 u127 127),Z641,Z641⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6839,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R (R u47 Z2422 47) u48 48),Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4114 u62 62) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,Z5982,Z888,Z888⟩,⟨Z1734,Z7097,Z1734,Z1734⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4714 u62 62) u120 120) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,Z6312,Z1105,Z1105⟩,⟨(R Z1950 u46 46),Z7353,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5003,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6727 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u47 Z2194 47),(R Z7648 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3506⟩,⟨⟨Z666,(R (R (R Z5417 u62 62) u126 126) u127 127),Z666,Z666⟩,⟨Z1479,Z6890,Z1479,Z1479⟩,(R u57 (R u53 Z2524 53) 57),Z3754⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4420 u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z948 91),Z6058,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R Z7133 u46 46),Z1796,Z1796⟩,(R u53 Z2821 53)⟩,⟨⟨Z333,(R (R Z4750 u78 78) u127 127),Z333,Z333⟩,⟨Z1128,Z6409,Z1128,Z1128⟩,⟨Z1978,Z7402,Z1978,Z1978⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5050 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1327,(R Z6762 u52 52),Z1327,Z1327⟩,⟨(R Z2241 u111 111),(R Z7810 u52 52),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3586⟩,⟨⟨Z717,(R (R (R Z5670 u62 62) u106 106) u126 126),Z717,Z717⟩,⟨(R (R Z1551 u78 78) u126 126),Z6922,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,Z2609,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4554 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),Z6150,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z7186 u52 52),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z4855 u78 78) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1169,Z6536,Z1169,Z1169⟩,⟨(R Z2029 u111 111),Z7444,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3386⟩,⟨⟨(R u68 Z587 68),(R Z5171 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1377 91),(R Z6789 u46 46),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2344 u111 111),Z3639⟩,⟨⟨Z743,(R Z5731 u127 127),Z743,Z743⟩,⟨(R u91 Z1596 91),Z6976,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2715 u120 120),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z754 u111 111),(R (R (R Z5752 u62 62) u126 126) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u96 Z1640 96),Z7043,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u1 Z180 1),(R (R Z4586 u106 106) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),Z6174,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),Z7193,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z379 68),(R Z4870 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1178,Z6549,Z1178,Z1178⟩,⟨(R Z2052 u48 48),(R Z7451 u52 52),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3417⟩,⟨⟨Z599,(R (R Z5206 u62 62) u126 126),Z599,Z599⟩,⟨(R u91 Z1387 91),Z6808,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2399 u78 78) u106 106) u126 126),Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4042 u62 62) u78 78) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R (R Z5837 u62 62) u126 126) u127 127),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u65 Z1689 65),Z7071,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2744 117)⟩,⟨⟨Z242,(R Z4636 u120 120),Z242,Z242⟩,⟨(R u117 Z1067 117),Z6260,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z7301,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z440,(R Z4936 u127 127),Z440,Z440⟩,⟨(R u96 Z1219 96),Z6654,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z7502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3475⟩,⟨⟨(R Z648 u78 78),(R (R Z5309 u120 120) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1450,(R Z6846 u52 52),Z1450,Z1450⟩,(R u128 (R u112 Z2494 112) 128),Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z905,(R Z6014 u46 46),Z905,Z905⟩,⟨(R Z1760 u106 106),Z7113,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2786 117)⟩,⟨⟨Z303,(R (R (R Z4729 u62 62) u126 126) u127 127),Z303,Z303⟩,⟨Z1115,Z6330,Z1115,Z1115⟩,⟨Z1963,Z7362,Z1963,Z1963⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5019 u62 62) u106 106) u126 126),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1288,Z6738,Z1288,Z1288⟩,⟨Z2213,Z7735,Z2213,Z2213⟩,Z3534⟩,⟨⟨Z706,(R (R Z5550 u106 106) u127 127),Z706,Z706⟩,⟨Z1498,Z6901,Z1498,Z1498⟩,(R u121 (R u117 Z2551 117) 121),Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4506 u62 62) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u91 Z961 91),(R Z6094 u52 52),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z7141 u46 46),Z1808,Z1808⟩,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u4 Z341 4),(R (R Z4789 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,Z6450,Z1146,Z1146⟩,⟨Z2004,Z7425,Z2004,Z2004⟩,Z3351⟩,⟨⟨(R u4 Z560 4),(R (R Z5086 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,Z6770,Z1336,Z1336⟩,⟨(R Z2264 u48 48),(R Z7835 u52 52),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3595⟩,⟨⟨Z722,(R (R Z5696 u62 62) u126 126),Z722,Z722⟩,⟨Z1573,Z6935,Z1573,Z1573⟩,Z2645,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R (R (R Z5784 u62 62) u106 106) u120 120) u126 126),Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z7051 u52 52),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z202 65),Z4598,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1023,Z6206,Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R Z7198 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4882 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z6561 u52 52),Z1182,Z1182⟩,⟨(R u112 Z2065 112),(R Z7457 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3424⟩,⟨⟨Z615,(R (R Z5233 u62 62) u126 126),Z615,Z615⟩,⟨(R u91 Z1391 91),Z6823,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u47 Z2415 47),Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4083 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5864 u62 62) u120 120) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z7077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2749 117)⟩,⟨⟨Z251,(R Z4648 u127 127),Z251,Z251⟩,⟨Z1087,(R Z6286 u52 52),Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z7316 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z462,(R Z4975 u120 120),Z462,Z462⟩,⟨(R u57 Z1242 57),(R Z6682 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,(R Z7520 u52 52),Z2138,Z2138⟩,Z3493⟩,⟨⟨Z654,(R (R (R Z5380 u62 62) u106 106) u126 126),Z654,Z654⟩,⟨Z1464,(R Z6852 u46 46),Z1464,Z1464⟩,(R u112 Z2498 112),Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4246 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,Z6034,Z914,Z914⟩,⟨(R Z1764 u106 106),Z7123,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2807 53)⟩,⟨⟨Z322,(R Z4734 u78 78),Z322,Z322⟩,⟨Z1120,Z6354,Z1120,Z1120⟩,⟨Z1970,(R Z7379 u46 46),Z1970,Z1970⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z529 91),(R Z5025 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1302,Z6743,Z1302,Z1302⟩,⟨Z2224,(R (R Z7764 u46 46) u52 52),Z2224,Z2224⟩,Z3550⟩,⟨⟨Z710,(R (R Z5575 u62 62) u126 126),Z710,Z710⟩,⟨Z1506,Z6907,Z1506,Z1506⟩,Z2597,Z3783⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4518,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z6122,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z7161 u52 52),Z1817,Z1817⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1156,(R Z6478 u46 46),Z1156,Z1156⟩,⟨Z2016,(R Z7432 u52 52),Z2016,Z2016⟩,Z3357⟩,⟨⟨(R u4 Z566 4),(R (R Z5146 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,(R Z6777 u52 52),Z1340,Z1340⟩,Z2295,Z3612⟩,⟨⟨Z732,(R Z5708 u106 106),Z732,Z732⟩,⟨(R u96 Z1582 96),Z6941,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2660,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z781 u32 32) u48 48),(R Z5795 u127 127),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7058,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4615 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R Z6226 u52 52),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z7261 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4903 u62 62) u78 78) u126 126) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,(R Z6586 u46 46),Z1195,Z1195⟩,⟨Z2083,Z7468,Z2083,Z2083⟩,Z3430⟩,⟨⟨Z638,(R (R (R Z5275 u62 62) u106 106) u126 126),Z638,Z638⟩,⟨(R u60 Z1409 60),Z6833,(R u60 Z1409 60),(R u60 Z1409 60)⟩,(R u47 Z2419 47),Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4100,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,(R Z5947 u52 52),Z882,Z882⟩,⟨Z1718,Z7085,Z1718,Z1718⟩,Z2753⟩,⟨⟨(R Z275 u78 78),(R Z4692 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1100,Z6306,Z1100,Z1100⟩,⟨Z1937,(R Z7339 u46 46),Z1937,Z1937⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4997,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1268 121),Z6720,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),(R Z7586 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3501⟩,⟨⟨Z660,(R (R Z5395 u62 62) u126 126),Z660,Z660⟩,⟨Z1472,Z6885,Z1472,Z1472⟩,Z2507,Z3738⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4382 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z941 u27 27),Z6044,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1788,Z7129,Z1788,Z1788⟩,(R u53 Z2817 53)⟩,⟨⟨Z329,(R Z4742 u78 78),Z329,Z329⟩,⟨Z1125,Z6378,Z1125,Z1125⟩,⟨Z1974,Z7399,Z1974,Z1974⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z538 91),(R Z5035 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1320,Z6754,Z1320,Z1320⟩,⟨(R Z2237 u111 111),Z7797,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3582⟩,⟨⟨(R u47 Z714 47),(R (R (R Z5586 u62 62) u126 126) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u96 Z1528 96),(R Z6913 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2602,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4546 u62 62) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),Z6133,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z7178,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4848 u78 78) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1162,Z6514,Z1162,Z1162⟩,⟨Z2026,Z7439,Z2026,Z2026⟩,Z3382⟩,⟨⟨(R u68 Z581 68),(R (R Z5163 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1373 91),Z6784,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2328,Z3633⟩,⟨⟨Z737,(R (R Z5723 u62 62) u126 126),Z737,Z737⟩,⟨(R u91 Z1590 91),Z6964,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2695,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z790 96),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7064 u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z219 65),Z4626,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),Z6250,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z7296,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4919 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z6630,Z1209,Z1209⟩,⟨(R u57 Z2093 57),(R Z7475 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3469⟩,⟨⟨Z644,(R (R Z5290 u62 62) u126 126),Z644,Z644⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6840,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R (R u47 Z2423 47) u48 48),Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4115 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,Z5989,Z895,Z895⟩,⟨Z1735,Z7098,Z1735,Z1735⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4715 u62 62) u120 120) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,Z6316,Z1107,Z1107⟩,⟨Z1954,Z7356,Z1954,Z1954⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,Z5004,Z493,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6732,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2196 47),(R Z7680 u52 52),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3528⟩,⟨⟨Z669,(R (R Z5530 u62 62) u126 126),Z669,Z669⟩,⟨Z1481,Z6891,Z1481,Z1481⟩,(R u57 (R u53 Z2525 53) 57),Z3756⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4470,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z952 91),Z6061,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1797,(R Z7135 u52 52),Z1797,Z1797⟩,(R u53 Z2822 53)⟩,⟨⟨Z334,(R (R (R Z4766 u62 62) u78 78) u126 126),Z334,Z334⟩,⟨Z1129,Z6410,Z1129,Z1129⟩,⟨(R u47 Z1982 47),(R Z7407 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z3317⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z6764,Z1328,Z1328⟩,⟨Z2242,Z7818,Z2242,Z2242⟩,Z3589⟩,⟨⟨(R u47 Z718 47),(R (R Z5671 u106 106) u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,Z2611,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4558 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R Z6154 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z7189,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1172,Z6537,Z1172,Z1172⟩,⟨Z2030,Z7445,Z2030,Z2030⟩,Z3388⟩,⟨⟨(R u68 Z589 68),(R (R Z5181 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1379 91),(R Z6791 u52 52),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2345 u111 111),Z3641⟩,⟨⟨Z745,(R (R Z5741 u62 62) u126 126),Z745,Z745⟩,⟨(R u96 Z1634 96),Z6992,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2716 u124 124),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z755 u111 111),(R (R (R Z5759 u62 62) u106 106) u126 126),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7044,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u1 Z186 1),(R (R Z4588 u106 106) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),Z6182,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z7195,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2934 121)⟩,⟨⟨Z384,(R (R (R Z4874 u62 62) u78 78) u126 126),Z384,Z384⟩,⟨Z1179,(R Z6553 u46 46),Z1179,Z1179⟩,⟨(R u112 Z2058 112),Z7453,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3418⟩,⟨⟨Z602,Z5226,Z602,Z602⟩,⟨(R u91 Z1388 91),Z6809,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2412 47),Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4043 u62 62) u78 78) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5855 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z7072,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117)⟩,⟨⟨Z248,(R (R Z4642 u62 62) u126 126),Z248,Z248⟩,⟨(R u117 Z1069 117),Z6270,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z7302,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2954 57)⟩,⟨⟨Z453,(R (R Z4950 u62 62) u126 126),Z453,Z453⟩,⟨(R u96 Z1222 96),(R Z6658 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2126 121),Z7506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3488⟩,⟨⟨(R Z649 u78 78),(R (R (R Z5312 u62 62) u126 126) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1458,Z6848,Z1458,Z1458⟩,(R u112 Z2495 112),Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4182 u62 62) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z908,(R Z6016 u46 46),Z908,Z908⟩,⟨Z1761,(R Z7116 u52 52),Z1761,Z1761⟩,(R u117 Z2789 117)⟩,⟨⟨Z306,(R (R (R Z4730 u62 62) u126 126) u127 127),Z306,Z306⟩,⟨Z1116,(R Z6334 u46 46),Z1116,Z1116⟩,⟨Z1965,Z7364,Z1965,Z1965⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R Z519 u27 27),(R (R Z5020 u106 106) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1290,Z6739,Z1290,Z1290⟩,⟨Z2217,(R Z7737 u46 46),Z2217,Z2217⟩,Z3540⟩,⟨⟨Z707,(R (R Z5557 u62 62) u126 126),Z707,Z707⟩,⟨Z1499,Z6902,Z1499,Z1499⟩,Z2580,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4510 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z966,Z6106,Z966,Z966⟩,⟨Z1813,(R Z7143 u52 52),Z1813,Z1813⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,Z6453,Z1151,Z1151⟩,⟨Z2007,Z7428,Z2007,Z2007⟩,Z3352⟩,⟨⟨(R u4 Z561 4),(R (R Z5113 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,Z6773,Z1337,Z1337⟩,(R u112 Z2273 112),Z3596⟩,⟨⟨(R u47 Z723 47),(R (R Z5700 u62 62) u126 126),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6936,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2646,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z759,(R (R (R Z5785 u106 106) u120 120) u127 127),Z759,Z759⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7053,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z206 65),(R Z4606 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1027 53),Z6210,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z7200 u52 52),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R Z6562 u52 52),Z1186,Z1186⟩,⟨(R u112 Z2067 112),(R Z7459 u52 52),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3425⟩,⟨⟨Z622,(R (R Z5256 u62 62) u126 126),Z622,Z622⟩,⟨(R u91 Z1392 91),Z6824,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2416 47),Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4087,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R (R (R Z5868 u62 62) u126 126) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z7078 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2750 117)⟩,⟨⟨Z254,(R (R Z4686 u62 62) u126 126),Z254,Z254⟩,⟨Z1088,Z6294,Z1088,Z1088⟩,⟨Z1919,Z7321,Z1919,Z1919⟩,Z2999⟩,⟨⟨Z464,(R (R Z4977 u62 62) u126 126),Z464,Z464⟩,⟨(R u57 Z1253 57),(R (R Z6694 u46 46) u52 52),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,(R Z7527 u46 46),Z2151,Z2151⟩,Z3495⟩,⟨⟨Z655,(R (R Z5381 u106 106) u127 127),Z655,Z655⟩,⟨Z1469,(R Z6854 u52 52),Z1469,Z1469⟩,(R u128 (R u112 Z2499 112) 128),Z3733⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4247 u62 62) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z917,Z6038,Z917,Z917⟩,⟨Z1765,(R Z7124 u46 46),Z1765,Z1765⟩,(R u53 Z2808 53)⟩,⟨⟨Z323,(R Z4735 u78 78),Z323,Z323⟩,⟨Z1122,Z6358,Z1122,Z1122⟩,⟨Z1971,(R Z7384 u46 46),Z1971,Z1971⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u91 Z531 91),(R (R Z5027 u62 62) u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1305,(R Z6744 u46 46),Z1305,Z1305⟩,⟨Z2230,(R Z7774 u52 52),Z2230,Z2230⟩,Z3563⟩,⟨⟨Z711,(R (R Z5579 u62 62) u126 126),Z711,Z711⟩,⟨Z1508,Z6908,Z1508,Z1508⟩,Z2598,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4520,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z978 4),Z6126,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z7165 u52 52),Z1818,Z1818⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z4825 u78 78) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1157,(R Z6486 u52 52),Z1157,Z1157⟩,⟨Z2022,Z7434,Z2022,Z2022⟩,Z3359⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5155 u62 62) u106 106) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),Z6781,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u47 Z2306 47),Z3613⟩,⟨⟨Z733,(R (R (R Z5715 u62 62) u106 106) u126 126),Z733,Z733⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z6942 u46 46),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2661,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z5805 u62 62) u126 126),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u96 Z1649 96),Z7059,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4616 u62 62) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),Z6234,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z7274 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z422 65),Z4910,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),(R Z6594 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z7469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨Z639,(R (R Z5276 u106 106) u127 127),Z639,Z639⟩,⟨(R u60 Z1410 60),Z6834,(R u60 Z1410 60),(R u60 Z1410 60)⟩,(R u47 Z2420 47),Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4108 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,Z5958,Z885,Z885⟩,⟨Z1726,(R Z7091 u46 46),Z1726,Z1726⟩,(R u53 Z2754 53)⟩,⟨⟨(R Z276 u78 78),(R (R Z4701 u62 62) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1101,Z6309,Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z7344,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z5000 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),Z6721,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z7637,Z2189,Z2189⟩,Z3503⟩,⟨⟨Z663,(R (R Z5410 u62 62) u126 126),Z663,Z663⟩,⟨Z1473,Z6886,Z1473,Z1473⟩,(R u57 (R u53 Z2512 53) 57),Z3739⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4414 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z943 u27 27),Z6046,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1789,Z7131,Z1789,Z1789⟩,(R u53 Z2819 53)⟩,⟨⟨Z330,(R Z4743 u78 78),Z330,Z330⟩,⟨Z1126,(R Z6386 u46 46),Z1126,Z1126⟩,⟨Z1976,Z7400,Z1976,Z1976⟩,(R u47 Z3230 47)⟩,⟨⟨Z541,(R (R Z5045 u62 62) u126 126),Z541,Z541⟩,⟨Z1325,Z6755,Z1325,Z1325⟩,⟨(R Z2238 u111 111),(R Z7801 u52 52),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3583⟩,⟨⟨(R u47 Z715 47),Z5654,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1531,(R Z6915 u52 52),Z1531,Z1531⟩,Z2607,Z3803⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4550 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),Z6146,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z7179,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z366 68),(R Z4850 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,(R Z6526 u52 52),Z1163,Z1163⟩,⟨(R Z2027 u111 111),(R Z7440 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3384⟩,⟨⟨(R u68 Z583 68),(R Z5164 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1375 91),Z6787,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2330,Z3635⟩,⟨⟨Z739,(R Z5724 u127 127),Z739,Z739⟩,⟨(R u91 Z1591 91),Z6966,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2713 u120 120) u124 124),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z791 112),(R (R Z5826 u62 62) u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u96 Z1653 96),(R Z7066 u52 52),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u117 Z2741 117)⟩,⟨⟨Z228,Z4628,Z228,Z228⟩,⟨(R u117 Z1062 117),Z6253,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z7297,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2946⟩,⟨⟨(R u65 Z430 65),(R Z4920 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),Z6634,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),(R Z7479 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3470⟩,⟨⟨Z645,(R (R Z5301 u62 62) u126 126),Z645,Z645⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6842,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,(R u112 Z2491 112),Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4116 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,Z5990,Z897,Z897⟩,⟨Z1736,Z7108,Z1736,Z1736⟩,(R u53 Z2760 53)⟩,⟨⟨Z281,(R (R (R Z4716 u62 62) u120 120) u126 126),Z281,Z281⟩,⟨Z1110,Z6318,Z1110,Z1110⟩,⟨Z1959,Z7357,Z1959,Z1959⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z514 u27 27),(R Z5008 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6733,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z7693 u46 46),Z2198,Z2198⟩,Z3530⟩,⟨⟨(R Z674 u46 46),Z5533,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1495,Z6892,Z1495,Z1495⟩,(R u121 (R u117 Z2538 117) 121),Z3757⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4475 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z954 91),Z6078,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,Z7137,Z1802,Z1802⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4782 u62 62) u78 78) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1134,Z6426,Z1134,Z1134⟩,⟨Z1984,Z7412,Z1984,Z1984⟩,Z3319⟩,⟨⟨(R u4 Z554 4),(R (R Z5053 u120 120) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1330,Z6767,Z1330,Z1330⟩,⟨(R u60 Z2245 60),(R Z7819 u46 46),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3591⟩,⟨⟨Z719,(R (R Z5678 u62 62) u126 126),Z719,Z719⟩,⟨Z1567,Z6932,Z1567,Z1567⟩,Z2613,Z3826⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4574 u106 106) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R Z6156 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z7190,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4858 u78 78) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1175,Z6541,Z1175,Z1175⟩,⟨Z2033,Z7447,Z2033,Z2033⟩,Z3390⟩,⟨⟨(R u68 Z590 68),(R (R Z5185 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),Z6794,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2346,Z3642⟩,⟨⟨Z748,(R (R Z5745 u62 62) u126 126),Z748,Z748⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z7018 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R (R Z2717 u120 120) u124 124),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23170 ok23170)
